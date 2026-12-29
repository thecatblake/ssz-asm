/* Differential test: runs the verified assembly on the vectors computed by EthLib
 * (scripts/Vectors.lean) and compares every output byte and return value.
 *
 * Values of the by-value types are passed through a 64-bit register whose unused upper bits
 * are filled with garbage, since the ABI leaves them unspecified (for bool, bits 8 and up).
 */
#include <cpuid.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ssz.h"

typedef size_t (*ser_val_fn)(uint8_t *, uint64_t);
typedef size_t (*ser_ptr_fn)(uint8_t *, const void *);
typedef int (*de_fn)(void *, const uint8_t *, size_t);
typedef void (*root_val_fn)(uint8_t *, uint64_t);
typedef void (*root_ptr_fn)(uint8_t *, const void *);

struct type {
  const char *name;
  size_t size;      /* size of the value and of its encoding */
  int by_value;
  int value_bits;   /* bits of the register that carry the value */
  void *ser, *de, *root;
};

static const struct type types[] = {
  {"u8", 1, 1, 8, ssz_serialize_uint8, ssz_deserialize_uint8, ssz_hash_tree_root_uint8},
  {"u16", 2, 1, 16, ssz_serialize_uint16, ssz_deserialize_uint16, ssz_hash_tree_root_uint16},
  {"u32", 4, 1, 32, ssz_serialize_uint32, ssz_deserialize_uint32, ssz_hash_tree_root_uint32},
  {"u64", 8, 1, 64, ssz_serialize_uint64, ssz_deserialize_uint64, ssz_hash_tree_root_uint64},
  {"bool", 1, 1, 8, ssz_serialize_bool, ssz_deserialize_bool, ssz_hash_tree_root_bool},
  {"b32", 32, 0, 0, ssz_serialize_bytes32, ssz_deserialize_bytes32, ssz_hash_tree_root_bytes32},
  {"cp", 40, 0, 0, ssz_serialize_checkpoint, ssz_deserialize_checkpoint,
   ssz_hash_tree_root_checkpoint},
};

#define GUARD 16
#define MAXLEN 192

static int failures, cases;

static size_t unhex(const char *s, uint8_t *out) {
  if (strcmp(s, "-") == 0) return 0;
  size_t n = strlen(s) / 2;
  if (n > MAXLEN) { fprintf(stderr, "vector too long\n"); exit(2); }
  for (size_t i = 0; i < n; i++) {
    unsigned v;
    sscanf(s + 2 * i, "%2x", &v);
    out[i] = (uint8_t)v;
  }
  return n;
}

static const struct type *find(const char *name) {
  for (size_t i = 0; i < sizeof types / sizeof types[0]; i++)
    if (strcmp(types[i].name, name) == 0) return &types[i];
  fprintf(stderr, "unknown type %s\n", name);
  exit(2);
}

static uint64_t reg_of(const struct type *t, const uint8_t *repr) {
  uint64_t v = 0;
  memcpy(&v, repr, t->size);
  if (t->value_bits < 64) v |= 0xa5c3f00dbeef1234ull << t->value_bits;
  return v;
}

/* The root of a type of any size, from the bytes of its nodes: one call packs them into
 * whole nodes (at least one) and merkleizes to the depth of the capacity; a second call
 * mixes in the length of a list. */
static void root_of_nodes(uint8_t out[32], const uint8_t *data, size_t n, size_t capacity,
                          int mix, uint64_t length) {
  static uint8_t work[64 + MAXLEN + 64 + 32];
  uint8_t pair[64];
  size_t count = (n + 31) / 32, depth = 0;
  if (count == 0) count = 1;
  while (((size_t)1 << depth) < capacity) depth++;
  memset(work, 0xcc, sizeof work);
  memset(pair, 0xcc, sizeof pair);
  if (!mix) {
    ssz_hash_tree_root_bytes(out, data, n, work, count, depth);
    return;
  }
  ssz_hash_tree_root_bytes(pair, data, n, work, count, depth);
  ssz_mix_in_length(out, pair, length);
}

/* The same root from the building blocks, each step a verified procedure. */
static void root_of_nodes_steps(uint8_t out[32], const uint8_t *data, size_t n,
                                size_t capacity, int mix, uint64_t length) {
  static uint8_t work[64 + MAXLEN + 64 + 32];
  uint8_t pair[64];
  size_t count = (n + 31) / 32, depth = 0;
  if (count == 0) count = 1;
  while (((size_t)1 << depth) < capacity) depth++;
  memset(work, 0xcc, sizeof work);
  ssz_zero(work + 64, 32 * count);
  ssz_serialize_bytes(work + 64, data, n);
  ssz_merkleize(work, count, depth);
  if (!mix) {
    ssz_serialize_bytes(out, work + 64, 32);
    return;
  }
  ssz_serialize_bytes(pair, work + 64, 32);
  ssz_zero(pair + 32, 32);
  ssz_serialize_bytes(pair + 32, (const uint8_t *)&length, 8);
  ssz_hash_pair(out, pair);
}

static void fail(const char *line, const char *why) {
  failures++;
  printf("FAIL (%s): %s", why, line);
}

/* An output buffer between two guard zones, to catch writes outside it. */
struct buf { uint8_t b[GUARD + MAXLEN + GUARD]; };
static uint8_t *buf_init(struct buf *x) { memset(x->b, 0xcc, sizeof x->b); return x->b + GUARD; }
static int buf_ok(const struct buf *x, const uint8_t *expect, size_t n) {
  for (size_t i = 0; i < sizeof x->b; i++) {
    uint8_t want = (i >= GUARD && i < GUARD + n) ? expect[i - GUARD] : 0xcc;
    if (x->b[i] != want) return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s vectors.txt\n", argv[0]); return 2; }
  unsigned a, b, c, d;
  if (!__get_cpuid_count(7, 0, &a, &b, &c, &d) || !(b & (1u << 29))) {
    fprintf(stderr, "this CPU has no SHA extensions (SHA-NI)\n");
    return 77;
  }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }
  char line[1024], op[8], w1[400], w2[400], w3[400], w4[400], w5[400];
  uint8_t in[MAXLEN], want[MAXLEN];
  struct buf out;
  while (fgets(line, sizeof line, f)) {
    int n = sscanf(line, "%7s %399s %399s %399s", op, w1, w2, w3);
    if (n < 3) continue;
    cases++;
    uint8_t *o = buf_init(&out);
    if (strcmp(op, "pair") == 0) {
      unhex(w1, in);
      unhex(w2, want);
      ssz_hash_pair(o, in);
      if (!buf_ok(&out, want, 32)) fail(line, "digest");
    } else if (strcmp(op, "copy") == 0) {
      size_t m = unhex(w2, in);
      size_t len = unhex(w3, want);
      size_t got = ssz_serialize_bytes(o, in, m);
      if (got != len) fail(line, "length");
      else if (!buf_ok(&out, want, len)) fail(line, "bytes");
    } else if (strcmp(op, "mroot") == 0) {
      if (sscanf(line, "%*s %*s %399s %399s %399s %399s", w2, w3, w4, w5) != 4) {
        fprintf(stderr, "bad mroot line\n");
        return 2;
      }
      size_t m = unhex(w2, in);
      int mix = strcmp(w4, "-") != 0;
      unhex(w5, want);
      root_of_nodes(o, in, m, strtoull(w3, NULL, 10), mix, mix ? strtoull(w4, NULL, 10) : 0);
      if (!buf_ok(&out, want, 32)) fail(line, "root");
      o = buf_init(&out);
      root_of_nodes_steps(o, in, m, strtoull(w3, NULL, 10), mix,
                          mix ? strtoull(w4, NULL, 10) : 0);
      if (!buf_ok(&out, want, 32)) fail(line, "root from the building blocks");
    } else if (strcmp(op, "dfix") == 0) {
      int k = sscanf(line, "%*s %*s %399s %399s %399s %399s", w2, w3, w4, w5);
      if (k < 3) { fprintf(stderr, "bad dfix line\n"); return 2; }
      size_t len = unhex(w2, in);
      size_t size = strtoull(w3, NULL, 10);
      int got = ssz_deserialize_bytes(o, in, len, size);
      if (strcmp(w4, "ok") == 0) {
        size_t m = k == 4 ? unhex(w5, want) : 0;
        if (got != 0) fail(line, "rejected a valid encoding");
        else if (m != size || !buf_ok(&out, want, m)) fail(line, "value");
      } else {
        if (got != 1) fail(line, "accepted an invalid encoding");
        else if (!buf_ok(&out, want, 0)) fail(line, "wrote on failure");
      }
    } else if (strcmp(op, "dlist") == 0) {
      int k = sscanf(line, "%*s %*s %399s %399s %399s %399s", w2, w3, w4, w5);
      if (k < 3) { fprintf(stderr, "bad dlist line\n"); return 2; }
      size_t len = unhex(w2, in);
      size_t limit = strtoull(w3, NULL, 10);
      int got = ssz_deserialize_bytelist(o, in, len, limit);
      if (strcmp(w4, "ok") == 0) {
        size_t m = k == 4 ? unhex(w5, want) : 0;
        if (got != 0) fail(line, "rejected a valid encoding");
        else if (m != len || !buf_ok(&out, want, m)) fail(line, "value");
      } else {
        if (got != 1) fail(line, "accepted an invalid encoding");
        else if (!buf_ok(&out, want, 0)) fail(line, "wrote on failure");
      }
    } else if (strcmp(op, "ser") == 0) {
      const struct type *t = find(w1);
      unhex(w2, in);
      size_t len = unhex(w3, want);
      size_t got = t->by_value ? ((ser_val_fn)t->ser)(o, reg_of(t, in))
                               : ((ser_ptr_fn)t->ser)(o, in);
      if (got != len) fail(line, "length");
      else if (!buf_ok(&out, want, len)) fail(line, "bytes");
    } else if (strcmp(op, "root") == 0) {
      const struct type *t = find(w1);
      unhex(w2, in);
      unhex(w3, want);
      if (t->by_value) ((root_val_fn)t->root)(o, reg_of(t, in));
      else ((root_ptr_fn)t->root)(o, in);
      if (!buf_ok(&out, want, 32)) fail(line, "root");
    } else if (strcmp(op, "de") == 0) {
      const struct type *t = find(w1);
      size_t len = unhex(w2, in);
      int ok = strcmp(w3, "ok") == 0;
      int got = ((de_fn)t->de)(o, in, len);
      if (ok) {
        char *last = strrchr(line, ' ');
        char w4[400];
        sscanf(last, "%399s", w4);
        size_t m = unhex(w4, want);
        if (got != 0) fail(line, "rejected a valid encoding");
        else if (m != t->size || !buf_ok(&out, want, m)) fail(line, "value");
      } else {
        if (got != 1) fail(line, "accepted an invalid encoding");
        else if (!buf_ok(&out, want, 0)) fail(line, "wrote on failure");
      }
    } else {
      fprintf(stderr, "unknown op %s\n", op);
      return 2;
    }
  }
  fclose(f);
  printf("%d cases, %d failures\n", cases, failures);
  return failures || cases == 0 ? 1 : 0;
}
