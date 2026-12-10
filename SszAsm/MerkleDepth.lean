module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV
import SszAsm.Include

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open SszAsm

public section

namespace SszAsm.MerkleDepth

def prog : Program := include_asm "asm/ssz_merkle_depth.S"

variable [WellFormedLayout prog]

abbrev lbl (l : String) : Int64 := @Labels.label! prog.toExecutable.labels l

private theorem lbl_entry : lbl "ssz_merkle_depth" = prog.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

theorem spec (n : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    prog.toExecutable.ProcSpec (lbl "ssz_merkle_depth") ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t n)
      (fun t s => SysV.Ret 0 R ra t s ∧
        RetU64 s (if n ≤ 1#64 then 0#64 else 64#64 - (n - 1#64).clz)) := by
  rw [lbl_entry]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep 3; tactic =>
  rename_i v status
  by_cases h : n ≤ 1#64
  · have hc : (v.unsigned != t.regs.rdi.toBitVec.unsigned - (1#64).unsigned
        || v == BitVec.zero 64) = true := by
      simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, v, BitVec.zero_eq, harg,
        Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp [h]
  · have hc : (v.unsigned != t.regs.rdi.toBitVec.unsigned - (1#64).unsigned
        || v == BitVec.zero 64) = false := by
      simp only [BitVec.unsigned, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne, v,
        BitVec.zero_eq, harg, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i v2 status2 fl zf s
    have hz : zf = false := by
      simp only [zf, v2, beq_eq_false_iff_ne, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, harg]
      bv_omega
    simp only [s, hz, Bool.false_eq_true, ↓reduceIte]
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, h, harg, ↓reduceIte]
      bv_omega

end SszAsm.MerkleDepth
