# uint64_t ssz_merkle_depth(uint64_t limit)
#
# Number of levels above the leaves of a binary Merkle tree with room for
# `limit` leaves: 0 if limit <= 1, otherwise the bit length of limit - 1.
# System V AMD64: limit in %rdi, result in %rax. Leaf, no stack use.
ssz_merkle_depth:
  movl $0, %eax
  cmpq $1, %rdi
  jbe Lssz_merkle_depth_done
  subq $1, %rdi
  bsrq %rdi, %rax
  addq $1, %rax
Lssz_merkle_depth_done:
  ret
