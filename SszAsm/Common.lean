import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import EthLib.Serialization.Ssz.Codec.Serialize

/-!
# Bridge lemmas between Kraken's byte-level memory model and EthLib's byte encodings
-/

open EthLib.Serialization

namespace SszAsm

/-- Kraken's little-endian bytes of a natural number are EthLib's `toLE`. -/
theorem toBytes_natCast_eq_toLE (k n : Nat) :
    Int.toBytes k (n : Int) = (EthLib.Base.ByteOrder.toLE k n).toList := by
  induction k generalizing n with
  | zero => simp [Int.toBytes, EthLib.Base.ByteOrder.toLE]
  | succ k ih =>
    have ih' := ih (n / 256)
    simp only [EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn] at ih' ⊢
    rw [Int.toBytes, List.ofFn_succ]
    congr 1
    · simp only [Int.take, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · rw [show ((n : Int) / 256) = ((n / 256 : Nat) : Int) by omega, ih']
      congr 1
      funext i
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The bytes Kraken stores for a `k`-byte value are EthLib's `uintBytes k` of that value. -/
theorem toBytes_toInt_eq_uintBytes {k : Nat} (v : BitVec (8 * k)) :
    Int.toBytes k v.toInt = (Ssz.uintBytes k v.toNat).data.toList := by
  have h : v.toInt.take (8 * k) = (v.toNat : Int) := by
    have hlt := v.isLt
    rw [Int.take, BitVec.toInt_eq_toNat_bmod,
      show ((2 : Int) ^ (8 * k)) = ((2 ^ (8 * k) : Nat) : Int) by push_cast; rfl, Int.bmod_emod]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
  rw [← Int.toBytes_emod, h, toBytes_natCast_eq_toLE]
  simp [Ssz.uintBytes, Vector.toList]

/-- The effective address `0(%r)` that Kraken's semantics computes is the register itself. -/
theorem addr_base_disp (r : UInt64) (d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 d.toInt) = r.toBitVec + d.toBitVec := by
  simp

end SszAsm
