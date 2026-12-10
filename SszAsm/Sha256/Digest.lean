module

public import SszAsm.Sha256.Algebra
public import SszAsm.Sha256.Bytes

/-!
# SHA-256 of a 64-byte message, as `ssz_hash_pair` computes it

A 64-byte message pads to exactly two blocks, and the second is a constant. This file states that,
and relates the bytes of the message and of the digest to the vectors the routine loads and
stores.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

namespace SszAsm.Sha256

open BitVec SszAsm.Lanes

/-- The padding of a 64-byte message: a whole block of its own (§5.1.1 with `l = 512`). -/
def padBlock : List UInt8 := 0x80 :: List.replicate 61 0 ++ [2, 0]

theorem sha256_64 (msg : List UInt8) (hl : msg.length = 64) :
    sha256 msg = (compress (compress H0 (blockWords msg)) (blockWords padBlock)).toBytes := by
  have hp : pad msg = msg ++ padBlock := by
    simp only [pad, hl, List.append_assoc]
    congr 1
  have hb : blocks (msg ++ padBlock) = [msg, padBlock] := by
    have h2 : (msg ++ padBlock).length / 64 = 2 := by
      rw [List.length_append, hl]; rfl
    rw [blocks, h2, show List.range 2 = [0, 1] from rfl]
    simp only [List.map, Nat.mul_zero, List.drop_zero, Nat.mul_one]
    rw [List.take_left' hl, List.drop_left' hl]
    rfl
  rw [sha256, hp, hb]
  rfl

/-- Sixteen message bytes as the routine loads them. -/
def load16 (msg : List UInt8) (off : Nat) : BitVec 128 :=
  BitVec.ofInt 128 (Int.ofBytes ((msg.drop off).take 16))

private theorem bswap32_lane (d : BitVec 128) (j : Nat) :
    bswap32 (d.lane 32 j) =
      d.lane 8 (4 * j) ++ d.lane 8 (4 * j + 1) ++ d.lane 8 (4 * j + 2) ++ d.lane 8 (4 * j + 3) := by
  rw [bswap32, lane8_lane32 _ _ _ (by omega), lane8_lane32 _ _ _ (by omega),
    lane8_lane32 _ _ _ (by omega), lane8_lane32 _ _ _ (by omega)]
  rfl

private theorem lane8_load16 (msg : List UInt8) (off j : Nat) (hl : off + 16 ≤ msg.length)
    (hj : j < 16) : (load16 msg off).lane 8 j = (msg.getD (off + j) 0).toBitVec := by
  rw [load16, lane8_ofBytes _ (by simp; omega) j hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

/-- The four vectors loaded from a block hold its sixteen big-endian words. -/
theorem msgWords_load16 (msg : List UInt8) (hl : msg.length = 64) :
    msgWords (load16 msg 0) (load16 msg 16) (load16 msg 32) (load16 msg 48) = blockWords msg := by
  rw [blockWords, show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [msgWords, bswap32_lane, List.map, be32]
  have L := fun off j (h1 : off + 16 ≤ 64) (h2 : j < 16) => lane8_load16 msg off j (hl ▸ h1) h2
  simp (disch := omega) only [L, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]

/-- The end of the routine: reorder the state words and byte-swap them for the stores. -/
def epilogueFn (x1 x2 x8 : BitVec 128) : BitVec 128 × BitVec 128 :=
  let y1 := x1.shuffleDwords 0x1B#8
  let y2 := x2.shuffleDwords 0xB1#8
  ((y1.blendWords y2 0xF0#8).shuffleBytes x8, (y2.alignBytes y1 8#8).shuffleBytes x8)

theorem epilogueFn_spec (h : Hash) :
    epilogueFn (packABEF h) (packCDGH h) bswapMask =
      (pack4 (bswap32 h.a) (bswap32 h.b) (bswap32 h.c) (bswap32 h.d),
       pack4 (bswap32 h.e) (bswap32 h.f) (bswap32 h.g) (bswap32 h.h)) := by
  simp [epilogueFn, shuffleDwords_1B, shuffleDwords_B1, blendWords_F0, alignBytes_8,
    shuffleBytes_bswapMask, packABEF, packCDGH]

private theorem lane8_split (x : BitVec 128) (i : Nat) (_hi : i < 16) :
    x.lane 8 i = (x.lane 32 (i / 4)).lane 8 (i % 4) := by
  rw [lane8_lane32 _ _ _ (by omega)]
  congr 1; omega

theorem toBytes16_pack4_bswap (a b c d : Word) :
    Int.toBytes 16 (pack4 (bswap32 a) (bswap32 b) (bswap32 c) (bswap32 d)).toInt =
      a.toBytes ++ b.toBytes ++ c.toBytes ++ d.toBytes := by
  rw [toBytes16, show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.map, Word.toBytes, List.cons_append, List.nil_append]
  rw [lane8_split _ 0 (by omega), lane8_split _ 1 (by omega), lane8_split _ 2 (by omega),
    lane8_split _ 3 (by omega), lane8_split _ 4 (by omega), lane8_split _ 5 (by omega),
    lane8_split _ 6 (by omega), lane8_split _ 7 (by omega), lane8_split _ 8 (by omega),
    lane8_split _ 9 (by omega), lane8_split _ 10 (by omega), lane8_split _ 11 (by omega),
    lane8_split _ 12 (by omega), lane8_split _ 13 (by omega), lane8_split _ 14 (by omega),
    lane8_split _ 15 (by omega)]
  simp only [Nat.reduceDiv, Nat.reduceMod, lane32_pack4_0, lane32_pack4_1, lane32_pack4_2,
    lane32_pack4_3, bswap32, lane8_bytes4_0, lane8_bytes4_1, lane8_bytes4_2, lane8_bytes4_3]
  rfl

/-- The 32 bytes the routine stores are the digest. -/
theorem digest_bytes (h : Hash) :
    Int.toBytes 16 (epilogueFn (packABEF h) (packCDGH h) bswapMask).1.toInt ++
      Int.toBytes 16 (epilogueFn (packABEF h) (packCDGH h) bswapMask).2.toInt = h.toBytes := by
  rw [epilogueFn_spec, toBytes16_pack4_bswap, toBytes16_pack4_bswap]
  simp [Hash.toBytes]

end SszAsm.Sha256
