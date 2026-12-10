# uint64_t ssz_chunk_count(uint64_t n)
#
# Number of 32-byte chunks needed to hold n bytes: ceil(n / 32).
# System V AMD64: n in %rdi, result in %rax. Leaf, no stack use.
ssz_chunk_count:
  movq %rdi, %rax
  shrq $5, %rax
  andq $31, %rdi
  negq %rdi
  adcq $0, %rax
  ret
