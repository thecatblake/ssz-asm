import Kraken.X64.Sha256
import Std.Tactic.BVDecide

/-!
# Vector registers as four 32-bit words

Kraken states the SSE and SHA-NI instructions over lanes of a 128-bit value.  The lemmas here
rewrite each instruction the SHA-256 code uses into a statement about four explicit dwords.
-/

open Kraken.X64

set_option linter.unusedSimpArgs false

namespace SszAsm.Sha

/-! ## Lanes as concatenation -/

theorem flatten2 (a b : BitVec 64) :
    (BitVec.flattenList [a, b]).cast (by rfl) = (a ++ b : BitVec 128) := by
  simp only [BitVec.flattenList]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_append]

theorem flatten4 (a b c d : BitVec 32) :
    (BitVec.flattenList [a, b, c, d]).cast (by rfl) = (a ++ (b ++ (c ++ d)) : BitVec 128) := by
  simp only [BitVec.flattenList]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_append]

theorem flatten16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (BitVec.flattenList [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]).cast
        (by rfl) =
      (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++ (b11 ++
        (b12 ++ (b13 ++ (b14 ++ b15)))))))))))))) : BitVec 128) := by
  simp only [BitVec.flattenList]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_append]

theorem ofLanes64 (f : Fin 2 → BitVec 64) :
    BitVec.ofLanes .W128 .W64 f (by decide) = (f 1 ++ f 0 : BitVec 128) := by
  unfold BitVec.ofLanes
  exact flatten2 (f 1) (f 0)

theorem ofLanes32 (f : Fin 4 → BitVec 32) :
    BitVec.ofLanes .W128 .W32 f (by decide) = (f 3 ++ (f 2 ++ (f 1 ++ f 0)) : BitVec 128) := by
  unfold BitVec.ofLanes
  exact flatten4 (f 3) (f 2) (f 1) (f 0)

theorem ofLanes8 (f : Fin 16 → BitVec 8) :
    BitVec.ofLanes .W128 .W8 f (by decide) =
      (f 15 ++ (f 14 ++ (f 13 ++ (f 12 ++ (f 11 ++ (f 10 ++ (f 9 ++ (f 8 ++ (f 7 ++ (f 6 ++
        (f 5 ++ (f 4 ++ (f 3 ++ (f 2 ++ (f 1 ++ f 0)))))))))))))) : BitVec 128) := by
  unfold BitVec.ofLanes
  exact flatten16 (f 15) (f 14) (f 13) (f 12) (f 11) (f 10) (f 9) (f 8) (f 7) (f 6) (f 5) (f 4)
    (f 3) (f 2) (f 1) (f 0)

/-- Four dwords as one xmm value, the first in the low lane. -/
def pack4 (a b c d : BitVec 32) : BitVec 128 := d ++ (c ++ (b ++ a))

theorem ofBitVec32x4_eq (a b c d : BitVec 32) :
    BitVec.ofBitVec32x4 (a, b, c, d) = pack4 a b c d := by
  simp only [BitVec.ofBitVec32x4, Lanes.toBitVec, ofLanes32, Lanes.get, Tuple.get, pack4]

theorem toBitVec32x4_pack4 (a b c d : BitVec 32) :
    (pack4 a b c d).toBitVec32x4 = (a, b, c, d) := by
  simp only [BitVec.toBitVec32x4, BitVec.toLanes, Lanes.ofFn, Tuple.ofFn, pack4]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (simp only [LaneWidth.bits, Fin.val_zero, Fin.val_succ, Fin.isValue]; bv_decide)

theorem toLanes_pack4 (a b c d : BitVec 32) (h) :
    BitVec.toLanes .W32 (simdW := .W128) (pack4 a b c d) h = (a, b, c, d) :=
  toBitVec32x4_pack4 a b c d

/-! ## Byte-wise reasoning -/

/-- Two 128-bit values with the same sixteen bytes are equal. -/
theorem eq_of_bytes (a b : BitVec 128)
    (h : ∀ k, k < 16 → a.extractLsb' (8 * k) 8 = b.extractLsb' (8 * k) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk := congrArg (fun v => v.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at hk
  have e : 8 * (i / 8) + i % 8 = i := by omega
  have l : i % 8 < 8 := by omega
  simpa [e, l] using hk

theorem extract_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem fin16_val_0 : (((0 : Fin 16) : Fin 16).val) = 0 := rfl
theorem fin16_val_1 : (((1 : Fin 16) : Fin 16).val) = 1 := rfl
theorem fin16_val_2 : (((2 : Fin 16) : Fin 16).val) = 2 := rfl
theorem fin16_val_3 : (((3 : Fin 16) : Fin 16).val) = 3 := rfl
theorem fin16_val_4 : (((4 : Fin 16) : Fin 16).val) = 4 := rfl
theorem fin16_val_5 : (((5 : Fin 16) : Fin 16).val) = 5 := rfl
theorem fin16_val_6 : (((6 : Fin 16) : Fin 16).val) = 6 := rfl
theorem fin16_val_7 : (((7 : Fin 16) : Fin 16).val) = 7 := rfl
theorem fin16_val_8 : (((8 : Fin 16) : Fin 16).val) = 8 := rfl
theorem fin16_val_9 : (((9 : Fin 16) : Fin 16).val) = 9 := rfl
theorem fin16_val_10 : (((10 : Fin 16) : Fin 16).val) = 10 := rfl
theorem fin16_val_11 : (((11 : Fin 16) : Fin 16).val) = 11 := rfl
theorem fin16_val_12 : (((12 : Fin 16) : Fin 16).val) = 12 := rfl
theorem fin16_val_13 : (((13 : Fin 16) : Fin 16).val) = 13 := rfl
theorem fin16_val_14 : (((14 : Fin 16) : Fin 16).val) = 14 := rfl
theorem fin16_val_15 : (((15 : Fin 16) : Fin 16).val) = 15 := rfl

theorem extract_extract {n : Nat} (x : BitVec n) (s l s' l' : Nat) (h : s' + l' ≤ l) :
    (x.extractLsb' s l).extractLsb' s' l' = x.extractLsb' (s + s') l' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.add_assoc]
  simp [show s' + i < l by omega]

set_option hygiene false in
/-- Proves an equation between 128-bit values built from appends and aligned extracts,
byte by byte, without bit-blasting.

The append lemmas are listed at each pair of widths the SHA-256 code uses: `simp` normalizes
the sum of widths in the type of an append, after which the general lemmas no longer match. -/
macro "bytes16" : tactic => `(tactic|
  (apply eq_of_bytes
   intro k hk
   have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
   rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     simp (disch := decide) only [
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 16),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 16),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 24),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 24),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 32),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 32),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 40),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 40),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 48),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 48),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 56),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 56),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 64),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 64),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 72),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 72),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 80),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 80),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 88),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 88),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 96),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 96),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 104),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 104),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 112),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 112),
       BitVec.extractLsb'_append_eq_of_add_le (v := 8) (w := 120),
       BitVec.extractLsb'_append_eq_of_le (v := 8) (w := 120),
       BitVec.extractLsb'_append_eq_of_add_le (v := 16) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 16) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 24) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 24) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 32) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 32) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 40) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 40) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 48) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 48) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 56) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 56) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 64) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 64) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 72) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 72) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 80) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 80) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 88) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 88) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 96) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 96) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 104) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 104) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 112) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 112) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 120) (w := 8),
       BitVec.extractLsb'_append_eq_of_le (v := 120) (w := 8),
       BitVec.extractLsb'_append_eq_of_add_le (v := 32) (w := 96),
       BitVec.extractLsb'_append_eq_of_le (v := 32) (w := 96),
       BitVec.extractLsb'_append_eq_of_add_le (v := 32) (w := 64),
       BitVec.extractLsb'_append_eq_of_le (v := 32) (w := 64),
       BitVec.extractLsb'_append_eq_of_add_le (v := 32) (w := 32),
       BitVec.extractLsb'_append_eq_of_le (v := 32) (w := 32),
       BitVec.extractLsb'_append_eq_of_add_le (v := 64) (w := 64),
       BitVec.extractLsb'_append_eq_of_le (v := 64) (w := 64),
       extract_extract, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
       extract_self]))

/-! ## The instructions, on dwords -/

theorem padd_pack4 (a b c d e f g h : BitVec 32) (hw) :
    BitVec.packedBinOp (simdW := .W128) .W32 (fun x y => x + y) (pack4 a b c d) (pack4 e f g h) hw =
      pack4 (a + e) (b + f) (c + g) (d + h) := by
  simp only [BitVec.packedBinOp, Lanes.zipWith, Lanes.toBitVec, ofLanes32, Lanes.get, Lanes.ofFn,
    toLanes_pack4]
  rfl

open Sha256 in
theorem rounds2_pack4 (a b c d e f g h w0 w1 x y : BitVec 32) :
    Sha256.rounds2 (pack4 h g d c) (pack4 f e b a) (pack4 w0 w1 x y) =
      (let v := (WorkingVars.iteration 0 w1 (WorkingVars.iteration 0 w0 ⟨a, b, c, d, e, f, g, h⟩))
       pack4 v.f v.e v.b v.a) := by
  simp only [Sha256.rounds2, toBitVec32x4_pack4]
  exact ofBitVec32x4_eq _ _ _ _

open Sha256 in
theorem msg1_pack4 (w0 w1 w2 w3 w4 x y z : BitVec 32) :
    Sha256.msg1 (pack4 w0 w1 w2 w3) (pack4 w4 x y z) =
      pack4 (w0 + sigma0 w1) (w1 + sigma0 w2) (w2 + sigma0 w3) (w3 + sigma0 w4) := by
  simp only [Sha256.msg1, toBitVec32x4_pack4]
  exact ofBitVec32x4_eq _ _ _ _

open Sha256 in
theorem msg2_pack4 (s0 s1 s2 s3 x y w14 w15 : BitVec 32) :
    Sha256.msg2 (pack4 s0 s1 s2 s3) (pack4 x y w14 w15) =
      pack4 (s0 + sigma1 w14) (s1 + sigma1 w15) (s2 + sigma1 (s0 + sigma1 w14))
        (s3 + sigma1 (s1 + sigma1 w15)) := by
  simp only [Sha256.msg2, toBitVec32x4_pack4]
  exact ofBitVec32x4_eq _ _ _ _

/-- `pshufd $0x0E`: the two high dwords move to the two low lanes. -/
theorem shuffle0E_pack4 (a b c d : BitVec 32) :
    (pack4 a b c d).shuffleDwords (w := .W128) 0x0E#8 = pack4 c d a a := by
  simp only [BitVec.shuffleDwords, ofLanes32, BitVec.lane, pack4]
  simp
  bv_decide

/-- `palignr $4`: the three high dwords of the low operand, then the low dword of the high one. -/
theorem align4_pack4 (a b c d e f g h : BitVec 32) :
    (pack4 e f g h).alignBytes (w := .W128) (pack4 a b c d) 4#8 = pack4 b c d e := by
  simp only [BitVec.alignBytes, ofLanes8, BitVec.lane, pack4]
  simp (config := { decide := true }) [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15]
  bytes16

/-- `punpcklqdq`: the low quadwords of the two operands, the first one low. -/
theorem unpackLow64 (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 false a b (by decide) =
      (b.extractLsb' 0 64 ++ a.extractLsb' 0 64 : BitVec 128) := by
  simp only [BitVec.unpack, ofLanes64, BitVec.lane]
  simp

/-- `punpckhqdq`: the high quadwords of the two operands, the first one low. -/
theorem unpackHigh64 (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 true a b (by decide) =
      (b.extractLsb' 64 64 ++ a.extractLsb' 64 64 : BitVec 128) := by
  simp only [BitVec.unpack, ofLanes64, BitVec.lane]
  simp

end SszAsm.Sha
