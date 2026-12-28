import SszAsm.Sha.Rounds
import Kraken.ToBytes

/-!
# Bytes in memory and words in registers

SHA-256 reads its block and writes its digest big-endian (FIPS 180-4 §3.1); x86-64 loads and
stores little-endian.  The code bridges the two with `pshufb`.
-/

open Kraken.X64
open EthLib.Cryptography.Hash

set_option linter.unusedSimpArgs false

namespace SszAsm.Sha

/-- One more low byte under a little-endian number. -/
theorem ofInt_cons (w : Nat) (acc : Int) (b : UInt8) :
    BitVec.ofInt (w + 8) (acc * 256 + (b.toNat : Int)) = BitVec.ofInt w acc ++ b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  have hM : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have hr0 := Int.emod_nonneg acc (Int.ne_of_gt hM)
  have hr1 := Int.emod_lt_of_pos acc hM
  have hsplit := Int.emod_add_mul_ediv acc (2 ^ w)
  have key : (acc * 256 + (b.toNat : Int)) % (2 ^ w * 256) = acc % 2 ^ w * 256 + (b.toNat : Int) := by
    have e : acc * 256 + (b.toNat : Int) =
        acc % 2 ^ w * 256 + (b.toNat : Int) + (acc / 2 ^ w) * (2 ^ w * 256) := by
      have : (acc / 2 ^ w) * (2 ^ w * 256) = (2 ^ w * (acc / 2 ^ w)) * 256 := by
        rw [← Int.mul_assoc, Int.mul_comm (acc / 2 ^ w)]
      rw [this]
      omega
    rw [e, Int.add_mul_emod_self_right]
    apply Int.emod_eq_of_lt <;> omega
  rw [BitVec.toNat_ofInt, BitVec.toNat_append, BitVec.toNat_ofInt, UInt8.toNat_toBitVec,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  have hp : ((2 ^ (w + 8) : Nat) : Int) = 2 ^ w * 256 := by
    rw [Nat.pow_add, Int.natCast_mul, Int.natCast_pow]; rfl
  have hq : ((2 ^ w : Nat) : Int) = 2 ^ w := by rw [Int.natCast_pow]; rfl
  rw [hp, key, hq]
  omega

theorem ofInt_byte (b : UInt8) : BitVec.ofInt 8 (0 * 256 + (b.toNat : Int)) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  rw [BitVec.toNat_ofInt, UInt8.toNat_toBitVec]
  omega

/-- Sixteen bytes, the first one least significant. -/
def cat16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) : BitVec 128 :=
  x15.toBitVec ++ x14.toBitVec ++ x13.toBitVec ++ x12.toBitVec ++ x11.toBitVec ++ x10.toBitVec ++
    x9.toBitVec ++ x8.toBitVec ++ x7.toBitVec ++ x6.toBitVec ++ x5.toBitVec ++ x4.toBitVec ++
    x3.toBitVec ++ x2.toBitVec ++ x1.toBitVec ++ x0.toBitVec

/-- A 16-byte little-endian load, as a concatenation of its bytes. -/
theorem ofInt_ofBytes16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) :
    BitVec.ofInt 128
        (Int.ofBytes [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]) =
      cat16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := by
  simp only [Int.ofBytes, List.foldr, cat16]
  rw [← ofInt_byte x15, ← ofInt_cons 8, ← ofInt_cons 16, ← ofInt_cons 24, ← ofInt_cons 32,
    ← ofInt_cons 40, ← ofInt_cons 48, ← ofInt_cons 56, ← ofInt_cons 64, ← ofInt_cons 72,
    ← ofInt_cons 80, ← ofInt_cons 88, ← ofInt_cons 96, ← ofInt_cons 104, ← ofInt_cons 112,
    ← ofInt_cons 120]


/-! ## The two shuffle masks -/

/-- `pshufb` mask reversing the bytes of each dword: low quadword. -/
def maskC0 : Int64 := 0x0405060700010203
/-- `pshufb` mask reversing the bytes of each dword: high quadword. -/
def maskC1 : Int64 := 0x0c0d0e0f08090a0b
/-- `pshufb` mask reversing all sixteen bytes: low quadword. -/
def revC0 : Int64 := 0x08090a0b0c0d0e0f
/-- `pshufb` mask reversing all sixteen bytes: high quadword. -/
def revC1 : Int64 := 0x0001020304050607

/-- A big-endian word is the concatenation of its four bytes, FIPS 180-4 §3.1. -/
theorem big32_cat (b0 b1 b2 b3 : UInt8) :
    (Sha256.big32 b0 b1 b2 b3).toBitVec =
      b0.toBitVec ++ (b1.toBitVec ++ (b2.toBitVec ++ b3.toBitVec)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sha256.big32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_append]
  have g0 := fun (h : 8 ≤ i) => BitVec.getLsbD_of_ge b3.toBitVec i h
  have g1 := fun (h : 8 ≤ i - 8) => BitVec.getLsbD_of_ge b2.toBitVec (i - 8) h
  have g2 := fun (h : 8 ≤ i - 16) => BitVec.getLsbD_of_ge b1.toBitVec (i - 16) h
  by_cases h1 : i < 8
  · simp [h1, hi, show i < 16 by omega, show i < 24 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, hi, show i < 24 by omega, g0 (by omega), show i - 8 < 8 by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, hi, g0 (by omega), g1 (by omega), show i - 8 - 8 = i - 16 by omega,
          show i - 16 < 8 by omega]
      · simp [h1, h2, h3, hi, g0 (by omega), g1 (by omega), g2 (by omega),
          show i - 8 - 8 - 8 = i - 24 by omega]

theorem byteAt24 (w : UInt32) : (Sha256.byteAt w 24).toBitVec = w.toBitVec.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sha256.byteAt, hi]
theorem byteAt16 (w : UInt32) : (Sha256.byteAt w 16).toBitVec = w.toBitVec.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sha256.byteAt, hi]
theorem byteAt8 (w : UInt32) : (Sha256.byteAt w 8).toBitVec = w.toBitVec.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sha256.byteAt, hi]
theorem byteAt0 (w : UInt32) : (Sha256.byteAt w 0).toBitVec = w.toBitVec.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sha256.byteAt, hi]

/-- Sixteen loaded bytes, each dword byte-swapped, are four big-endian words (§3.1). -/
theorem load_shuffle (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) :
    (cat16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).shuffleBytes (w := .W128)
        (kvec maskC0 maskC1) =
      words (Sha256.big32 x0 x1 x2 x3) (Sha256.big32 x4 x5 x6 x7) (Sha256.big32 x8 x9 x10 x11)
        (Sha256.big32 x12 x13 x14 x15) := by
  simp only [BitVec.shuffleBytes, ofLanes8, BitVec.lane, kvec, maskC0, maskC1, cat16, words,
    pack4, big32_cat]
  simp (config := { decide := true }) [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15]
  bytes16

/-- A 16-byte little-endian store writes the bytes of the concatenation in order. -/
theorem toBytes_cat16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) :
    Int.toBytes 16 (cat16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).toInt =
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] := by
  rw [← ofInt_ofBytes16]
  have e (x : Int) : (BitVec.ofInt 128 x).toInt = x.bmod (256 ^ 16) := BitVec.toInt_ofInt _
  rw [e]
  exact Int.toBytes_bmod_ofBytes 16 _ rfl

/-- The first half of the digest: `a`, `b`, `c`, `d`, each most significant byte first. -/
theorem store_abcd (H : Sha256.State) (h) :
    (BitVec.unpack (w := .W128) .W64 true (stC H) (stA H) h).shuffleBytes (w := .W128)
        (kvec revC0 revC1) =
      cat16 (Sha256.byteAt H.a 24) (Sha256.byteAt H.a 16) (Sha256.byteAt H.a 8)
        (Sha256.byteAt H.a 0) (Sha256.byteAt H.b 24) (Sha256.byteAt H.b 16)
        (Sha256.byteAt H.b 8) (Sha256.byteAt H.b 0) (Sha256.byteAt H.c 24)
        (Sha256.byteAt H.c 16) (Sha256.byteAt H.c 8) (Sha256.byteAt H.c 0)
        (Sha256.byteAt H.d 24) (Sha256.byteAt H.d 16) (Sha256.byteAt H.d 8)
        (Sha256.byteAt H.d 0) := by
  rw [unpackHigh64]
  simp only [BitVec.shuffleBytes, ofLanes8, BitVec.lane, kvec, revC0, revC1, cat16, stA, stC,
    words, pack4, byteAt24, byteAt16, byteAt8, byteAt0]
  simp (config := { decide := true }) [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15]
  bytes16

/-- The second half of the digest: `e`, `f`, `g`, `h`, each most significant byte first. -/
theorem store_efgh (H : Sha256.State) (h) :
    (BitVec.unpack (w := .W128) .W64 false (stC H) (stA H) h).shuffleBytes (w := .W128)
        (kvec revC0 revC1) =
      cat16 (Sha256.byteAt H.e 24) (Sha256.byteAt H.e 16) (Sha256.byteAt H.e 8)
        (Sha256.byteAt H.e 0) (Sha256.byteAt H.f 24) (Sha256.byteAt H.f 16)
        (Sha256.byteAt H.f 8) (Sha256.byteAt H.f 0) (Sha256.byteAt H.g 24)
        (Sha256.byteAt H.g 16) (Sha256.byteAt H.g 8) (Sha256.byteAt H.g 0)
        (Sha256.byteAt H.h 24) (Sha256.byteAt H.h 16) (Sha256.byteAt H.h 8)
        (Sha256.byteAt H.h 0) := by
  rw [unpackLow64]
  simp only [BitVec.shuffleBytes, ofLanes8, BitVec.lane, kvec, revC0, revC1, cat16, stA, stC,
    words, pack4, byteAt24, byteAt16, byteAt8, byteAt0]
  simp (config := { decide := true }) [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15]
  bytes16

end SszAsm.Sha
