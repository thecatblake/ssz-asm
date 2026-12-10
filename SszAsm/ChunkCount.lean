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
open SszAsm
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

public section

namespace SszAsm.ChunkCount

def prog : Program := include_asm "asm/ssz_chunk_count.S"

variable [WellFormedLayout prog]

abbrev lbl (l : String) : Int64 := @Labels.label! prog.toExecutable.labels l

private theorem lbl_entry : lbl "ssz_chunk_count" = prog.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

theorem spec (n : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    prog.toExecutable.ProcSpec (lbl "ssz_chunk_count") ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t n)
      (fun t s => SysV.Ret 0 R ra t s ∧
        RetU64 s ((n >>> 5) + (if n &&& 31#64 = 0#64 then 0#64 else 1#64))) := by
  rw [lbl_entry]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true,
    ↓reduceIte, Nat.reduceSub]
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · subst harg
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ushiftRight_eq]
    by_cases h : t.regs.rdi.toBitVec &&& 31#64 = 0#64
    · simp [h]
    · have hb : (t.regs.rdi.toBitVec &&& 31#64 != 0#64) = true := by simpa using h
      simp [h, hb]

end SszAsm.ChunkCount
