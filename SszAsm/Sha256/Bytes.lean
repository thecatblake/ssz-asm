module

public import Kraken.ToBytes
public import SszAsm.Sha256.Lanes

/-!
# Bytes in memory and bytes of a vector

Kraken loads and stores a 128-bit value through `Int.ofBytes` and `Int.toBytes`. These lemmas say
which byte ends up in which byte lane.
-/

set_option linter.unusedSimpArgs false

public section

namespace SszAsm.Lanes

open BitVec

private theorem toBytes_eq_map (n : Nat) (x : Int) :
    Int.toBytes n x = (List.range n).map fun i => ((x / 256 ^ i).take 8).toNat.toUInt8 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Int.toBytes, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, Int.pow_succ]
      rw [Int.mul_comm, Int.ediv_ediv, if_neg (fun h => absurd h.1 (by decide)), Int.sub_zero]

private theorem two128 : (2 : Int) ^ (8 * 16) = ((2 ^ 128 : Nat) : Int) := by decide

private theorem byte_eq (v : BitVec 128) (i : Nat) :
    ((((v.toNat : Int) / 256 ^ i).take 8).toNat.toUInt8) = UInt8.ofBitVec (v.lane 8 i) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have e : ((v.toNat : Int) / 256 ^ i).take 8 = ((v.toNat / 256 ^ i % 256 : Nat) : Int) := by
    simp [Int.take]
  rw [e, Int.toNat_natCast]
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The sixteen bytes a vector is stored as, lowest lane first. -/
theorem toBytes16 (v : BitVec 128) :
    Int.toBytes 16 v.toInt = (List.range 16).map fun i => UInt8.ofBitVec (v.lane 8 i) := by
  have e : Int.toBytes 16 v.toInt = Int.toBytes 16 (v.toNat : Int) := by
    rw [← Int.toBytes_emod 16 v.toInt, ← Int.toBytes_emod 16 (v.toNat : Int)]
    congr 1
    rw [Int.take, Int.take, two128, BitVec.toInt_eq_toNat_bmod, Int.bmod_emod]
  rw [e, toBytes_eq_map]
  apply List.map_congr_left
  intro i _
  exact byte_eq v i

/-- The vector sixteen bytes are loaded as: byte `j` is byte lane `j`. -/
theorem lane8_ofBytes (l : List UInt8) (hl : l.length = 16) (j : Nat) (hj : j < 16) :
    (BitVec.ofInt 128 (Int.ofBytes l)).lane 8 j = (l.getD j 0).toBitVec := by
  have h1 : Int.toBytes 16 (BitVec.ofInt 128 (Int.ofBytes l)).toInt = l := by
    rw [← Int.toBytes_emod, Int.take, two128, BitVec.toInt_ofInt, Int.bmod_emod, ← two128,
      ← Int.take, Int.toBytes_emod, ← hl, Int.toBytes_ofBytes_all]
  rw [toBytes16] at h1
  conv => rhs; rw [← h1]
  simp [List.getD_eq_getElem?_getD, hj]

end SszAsm.Lanes
