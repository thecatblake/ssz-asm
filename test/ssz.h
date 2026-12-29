/* C prototypes of the verified procedures in asm/ssz.s (System V AMD64 ABI).
 *
 * In memory a value is the bytes of its SSZ encoding: uintN is little-endian, bool is one
 * byte 0 or 1, Bytes32 is 32 bytes, and a Checkpoint is 40 packed bytes.
 * Output buffers must not overlap the input.
 */
#ifndef SSZ_ASM_H
#define SSZ_ASM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct ssz_checkpoint {
  uint64_t epoch;
  uint8_t root[32];
} __attribute__((packed));

/* serialize: writes the encoding to out and returns its length. */
size_t ssz_serialize_uint8(uint8_t out[1], uint8_t value);
size_t ssz_serialize_uint16(uint8_t out[2], uint16_t value);
size_t ssz_serialize_uint32(uint8_t out[4], uint32_t value);
size_t ssz_serialize_uint64(uint8_t out[8], uint64_t value);
size_t ssz_serialize_bool(uint8_t out[1], bool value);
size_t ssz_serialize_bytes32(uint8_t out[32], const uint8_t in[32]);
size_t ssz_serialize_checkpoint(uint8_t out[40], const struct ssz_checkpoint *in);

/* deserialize: returns 0 and writes *out if the len input bytes are a valid encoding;
 * returns 1 and leaves *out untouched otherwise. */
int ssz_deserialize_uint8(uint8_t *out, const uint8_t *in, size_t len);
int ssz_deserialize_uint16(uint16_t *out, const uint8_t *in, size_t len);
int ssz_deserialize_uint32(uint32_t *out, const uint8_t *in, size_t len);
int ssz_deserialize_uint64(uint64_t *out, const uint8_t *in, size_t len);
int ssz_deserialize_bool(bool *out, const uint8_t *in, size_t len);
int ssz_deserialize_bytes32(uint8_t out[32], const uint8_t *in, size_t len);
int ssz_deserialize_checkpoint(struct ssz_checkpoint *out, const uint8_t *in, size_t len);

/* hash_tree_root.  The Checkpoint root and ssz_hash_pair need SHA-NI, SSSE3 and SSE4.1. */
void ssz_hash_tree_root_uint8(uint8_t out[32], uint8_t value);
void ssz_hash_tree_root_uint16(uint8_t out[32], uint16_t value);
void ssz_hash_tree_root_uint32(uint8_t out[32], uint32_t value);
void ssz_hash_tree_root_uint64(uint8_t out[32], uint64_t value);
void ssz_hash_tree_root_bool(uint8_t out[32], bool value);
void ssz_hash_tree_root_bytes32(uint8_t out[32], const uint8_t in[32]);
void ssz_hash_tree_root_checkpoint(uint8_t out[32], const struct ssz_checkpoint *in);

/* SHA-256 of two 32-byte nodes: the hash of SSZ merkleization. */
void ssz_hash_pair(uint8_t out[32], const uint8_t in[64]);

/* Types of any size.
 *
 * ssz_serialize_bytes copies an encoding: a value held in memory as its encoding (a byte
 * vector or list, uint128/uint256 in little-endian order, the packed bytes of a bitvector, a
 * vector or list of fixed-size elements, a container of fixed-size fields) is serialized,
 * and a valid encoding of one is deserialized, by copying it.  Returns n.
 *
 * ssz_zero writes n zero bytes.
 *
 * ssz_merkleize computes the root of the tree of the given depth over count >= 1 nodes.
 * work holds 64 scratch bytes, the count nodes of 32 bytes, and 32 more bytes; the root is
 * left at work + 64 and the rest of work is overwritten.  Needs SHA-NI, SSSE3 and SSE4.1. */
size_t ssz_serialize_bytes(uint8_t *out, const uint8_t *in, size_t n);
/* Deserialization of a fixed-size value held as its encoding (a byte vector, uint128/uint256,
 * a vector or container of such parts): returns 0 and copies the len input bytes to out if
 * len == size; returns 1 and leaves out untouched otherwise. */
int ssz_deserialize_bytes(uint8_t *out, const uint8_t *in, size_t len, size_t size);
/* Deserialization of a byte list: returns 0 and copies the len input bytes to the front of
 * out (which has room for limit bytes; the value's length is len) if len <= limit; returns 1
 * and leaves out untouched otherwise. */
int ssz_deserialize_bytelist(uint8_t *out, const uint8_t *in, size_t len, size_t limit);
void ssz_zero(uint8_t *out, size_t n);
void ssz_merkleize(uint8_t *work, size_t count, size_t depth);

/* The root of a value held as bytes: packs the len input bytes into count >= 1 nodes of 32
 * bytes (len <= 32 * count), padding with zeros, and writes to out the root of the tree of
 * the given depth over them.  work holds 64 + 32 * count + 32 bytes and is overwritten.
 *   ByteVector[N], uint128, uint256:  count = ceil(N / 32), depth = that of count
 *   ByteList[N]: count = max(1, ceil(len / 32)), depth = that of ceil(N / 32);
 *                then ssz_mix_in_length with len
 * Needs 112 bytes of stack. */
void ssz_hash_tree_root_bytes(uint8_t *out, const uint8_t *in, size_t len, uint8_t *work,
                              size_t count, size_t depth);

/* mix_in_length: pair is 64 bytes whose first 32 are a root.  Writes the length after the
 * root as a 256-bit little-endian integer and writes to out the hash of the 64 bytes. */
void ssz_mix_in_length(uint8_t *out, uint8_t *pair, size_t length);

#endif
