# void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])
#
# SHA-256 of a 64-byte message (two 32-byte SSZ chunks): the data block
# followed by the fixed padding block, using the SHA extensions.
# Requires SHA, SSSE3 and SSE4.1. System V AMD64: out in %rdi, in in %rsi.
# Leaf, no stack use; clobbers %rax, %rcx, %rsi, %xmm0-%xmm10 and flags.
#
# %xmm1 holds the working words A, B, E, F and %xmm2 holds C, D, G, H (from
# the top dword down), as sha256rnds2 expects. %xmm3-%xmm6 hold the sixteen
# most recent message-schedule words, %xmm8 the byte-swap mask, and
# %xmm9/%xmm10 the chaining value of the block being compressed.
ssz_hash_pair:
  leaq Lssz_sha256_k(%rip), %rax
  movdqu 256(%rax), %xmm8
  movdqu 272(%rax), %xmm1
  movdqu 288(%rax), %xmm2
  movl $2, %ecx
Lssz_hash_pair_block:
  movdqa %xmm1, %xmm9
  movdqa %xmm2, %xmm10
  # the sixteen message words, big-endian
  movdqu 0(%rsi), %xmm3
  pshufb %xmm8, %xmm3
  movdqu 16(%rsi), %xmm4
  pshufb %xmm8, %xmm4
  movdqu 32(%rsi), %xmm5
  pshufb %xmm8, %xmm5
  movdqu 48(%rsi), %xmm6
  pshufb %xmm8, %xmm6
  # rounds 0-3
  movdqu 0(%rax), %xmm0
  paddd %xmm3, %xmm0
  sha256rnds2 %xmm1, %xmm2
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  # rounds 4-7
  movdqu 16(%rax), %xmm0
  paddd %xmm4, %xmm0
  sha256rnds2 %xmm1, %xmm2
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm3
  # rounds 8-11
  movdqu 32(%rax), %xmm0
  paddd %xmm5, %xmm0
  sha256rnds2 %xmm1, %xmm2
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm5, %xmm4
  # rounds 12-15
  movdqu 48(%rax), %xmm0
  paddd %xmm6, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm6, %xmm7
  palignr $4, %xmm5, %xmm7
  paddd %xmm7, %xmm3
  sha256msg2 %xmm6, %xmm3
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm6, %xmm5
  # rounds 16-19
  movdqu 64(%rax), %xmm0
  paddd %xmm3, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm3, %xmm7
  palignr $4, %xmm6, %xmm7
  paddd %xmm7, %xmm4
  sha256msg2 %xmm3, %xmm4
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm3, %xmm6
  # rounds 20-23
  movdqu 80(%rax), %xmm0
  paddd %xmm4, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm4, %xmm7
  palignr $4, %xmm3, %xmm7
  paddd %xmm7, %xmm5
  sha256msg2 %xmm4, %xmm5
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm3
  # rounds 24-27
  movdqu 96(%rax), %xmm0
  paddd %xmm5, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm5, %xmm7
  palignr $4, %xmm4, %xmm7
  paddd %xmm7, %xmm6
  sha256msg2 %xmm5, %xmm6
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm5, %xmm4
  # rounds 28-31
  movdqu 112(%rax), %xmm0
  paddd %xmm6, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm6, %xmm7
  palignr $4, %xmm5, %xmm7
  paddd %xmm7, %xmm3
  sha256msg2 %xmm6, %xmm3
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm6, %xmm5
  # rounds 32-35
  movdqu 128(%rax), %xmm0
  paddd %xmm3, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm3, %xmm7
  palignr $4, %xmm6, %xmm7
  paddd %xmm7, %xmm4
  sha256msg2 %xmm3, %xmm4
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm3, %xmm6
  # rounds 36-39
  movdqu 144(%rax), %xmm0
  paddd %xmm4, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm4, %xmm7
  palignr $4, %xmm3, %xmm7
  paddd %xmm7, %xmm5
  sha256msg2 %xmm4, %xmm5
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm3
  # rounds 40-43
  movdqu 160(%rax), %xmm0
  paddd %xmm5, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm5, %xmm7
  palignr $4, %xmm4, %xmm7
  paddd %xmm7, %xmm6
  sha256msg2 %xmm5, %xmm6
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm5, %xmm4
  # rounds 44-47
  movdqu 176(%rax), %xmm0
  paddd %xmm6, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm6, %xmm7
  palignr $4, %xmm5, %xmm7
  paddd %xmm7, %xmm3
  sha256msg2 %xmm6, %xmm3
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm6, %xmm5
  # rounds 48-51
  movdqu 192(%rax), %xmm0
  paddd %xmm3, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm3, %xmm7
  palignr $4, %xmm6, %xmm7
  paddd %xmm7, %xmm4
  sha256msg2 %xmm3, %xmm4
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  sha256msg1 %xmm3, %xmm6
  # rounds 52-55
  movdqu 208(%rax), %xmm0
  paddd %xmm4, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm4, %xmm7
  palignr $4, %xmm3, %xmm7
  paddd %xmm7, %xmm5
  sha256msg2 %xmm4, %xmm5
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  # rounds 56-59
  movdqu 224(%rax), %xmm0
  paddd %xmm5, %xmm0
  sha256rnds2 %xmm1, %xmm2
  movdqa %xmm5, %xmm7
  palignr $4, %xmm4, %xmm7
  paddd %xmm7, %xmm6
  sha256msg2 %xmm5, %xmm6
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  # rounds 60-63
  movdqu 240(%rax), %xmm0
  paddd %xmm6, %xmm0
  sha256rnds2 %xmm1, %xmm2
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm2, %xmm1
  paddd %xmm9, %xmm1
  paddd %xmm10, %xmm2
  # the second block is the padding block
  leaq 304(%rax), %rsi
  subq $1, %rcx
  jnz Lssz_hash_pair_block
  # A..D and E..H in order, each word big-endian
  pshufd $0x1B, %xmm1, %xmm1
  pshufd $0xB1, %xmm2, %xmm2
  movdqa %xmm1, %xmm3
  pblendw $0xF0, %xmm2, %xmm1
  palignr $8, %xmm3, %xmm2
  pshufb %xmm8, %xmm1
  pshufb %xmm8, %xmm2
  movdqu %xmm1, (%rdi)
  movdqu %xmm2, 16(%rdi)
  ret
# Read-only data, addressed relative to Lssz_sha256_k.
# +0: the 64 round constants (FIPS 180-4, section 4.2.2)
Lssz_sha256_k:
  .long 0x428a2f98
  .long 0x71374491
  .long 0xb5c0fbcf
  .long 0xe9b5dba5
  .long 0x3956c25b
  .long 0x59f111f1
  .long 0x923f82a4
  .long 0xab1c5ed5
  .long 0xd807aa98
  .long 0x12835b01
  .long 0x243185be
  .long 0x550c7dc3
  .long 0x72be5d74
  .long 0x80deb1fe
  .long 0x9bdc06a7
  .long 0xc19bf174
  .long 0xe49b69c1
  .long 0xefbe4786
  .long 0x0fc19dc6
  .long 0x240ca1cc
  .long 0x2de92c6f
  .long 0x4a7484aa
  .long 0x5cb0a9dc
  .long 0x76f988da
  .long 0x983e5152
  .long 0xa831c66d
  .long 0xb00327c8
  .long 0xbf597fc7
  .long 0xc6e00bf3
  .long 0xd5a79147
  .long 0x06ca6351
  .long 0x14292967
  .long 0x27b70a85
  .long 0x2e1b2138
  .long 0x4d2c6dfc
  .long 0x53380d13
  .long 0x650a7354
  .long 0x766a0abb
  .long 0x81c2c92e
  .long 0x92722c85
  .long 0xa2bfe8a1
  .long 0xa81a664b
  .long 0xc24b8b70
  .long 0xc76c51a3
  .long 0xd192e819
  .long 0xd6990624
  .long 0xf40e3585
  .long 0x106aa070
  .long 0x19a4c116
  .long 0x1e376c08
  .long 0x2748774c
  .long 0x34b0bcb5
  .long 0x391c0cb3
  .long 0x4ed8aa4a
  .long 0x5b9cca4f
  .long 0x682e6ff3
  .long 0x748f82ee
  .long 0x78a5636f
  .long 0x84c87814
  .long 0x8cc70208
  .long 0x90befffa
  .long 0xa4506ceb
  .long 0xbef9a3f7
  .long 0xc67178f2
# +256: pshufb mask that reverses the bytes of each dword
  .long 0x00010203
  .long 0x04050607
  .long 0x08090a0b
  .long 0x0c0d0e0f
# +272: initial hash value words F, E, B, A (FIPS 180-4, section 5.3.3)
  .long 0x9b05688c
  .long 0x510e527f
  .long 0xbb67ae85
  .long 0x6a09e667
# +288: initial hash value words H, G, D, C
  .long 0x5be0cd19
  .long 0x1f83d9ab
  .long 0xa54ff53a
  .long 0x3c6ef372
# +304: the padding block of a 64-byte message: 0x80, zeros, bit length 512
  .long 0x00000080
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00000000
  .long 0x00020000
