# void ssz_length_chunk(uint8_t out[32], uint64_t value)
#
# Writes `value` as a 32-byte little-endian chunk (the right-hand input of
# SSZ mix_in_length): 8 little-endian bytes followed by 24 zero bytes.
# System V AMD64: out in %rdi, value in %rsi. Leaf, no stack use.
ssz_length_chunk:
  movq %rsi, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  ret
