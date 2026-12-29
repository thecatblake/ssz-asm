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
void ssz_zero(uint8_t *out, size_t n);
void ssz_merkleize(uint8_t *work, size_t count, size_t depth);

#endif
