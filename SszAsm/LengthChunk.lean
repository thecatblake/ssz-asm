module

import Kraken.SeparationTactics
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

namespace SszAsm.LengthChunk

def prog : Program := include_asm "asm/ssz_length_chunk.S"

/-- The 32-byte chunk SSZ mixes in for a length: 8 little-endian bytes, then 24 zero bytes. -/
def lengthChunk (v : BitVec 64) : List UInt8 :=
  Int.toBytes 8 v.toInt ++ List.replicate 24 0

/-- The low byte comes first. -/
example : lengthChunk 0x0102030405060708#64 =
    [8, 7, 6, 5, 4, 3, 2, 1] ++ List.replicate 24 0 := by decide

variable [WellFormedLayout prog]

abbrev lbl (l : String) : Int64 := @Labels.label! prog.toExecutable.labels l

private theorem lbl_entry : lbl "ssz_length_chunk" = prog.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

omit [WellFormedLayout prog] in
private theorem owned32_eq (a : BitVec 64) :
    Owned 32 a = Owned 8 a ⋆ Owned 8 (a + 8) ⋆ Owned 8 (a + 16) ⋆ Owned 8 (a + 24) := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega)]
  simp only [sep_assoc]
  congr 2 <;> first | rfl | (congr 2 <;> first | rfl | bv_omega) | bv_omega

omit [WellFormedLayout prog] in
private theorem lengthChunk_At (v out : BitVec 64) :
    Eq ((lengthChunk v).At out) = Eq ((Int.toBytes 8 v.toInt).At out) ⋆
      (Eq ((Int.toBytes 8 0).At (out + 8)) ⋆ (Eq ((Int.toBytes 8 0).At (out + 16)) ⋆
      Eq ((Int.toBytes 8 0).At (out + 24)))) := by
  have hz : List.replicate 24 (0 : UInt8) = Int.toBytes 8 0 ++ (Int.toBytes 8 0 ++ Int.toBytes 8 0) := by
    decide
  rw [lengthChunk, hz, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length])]
  simp only [Int.toBytes_length]
  congr 3 <;> first | rfl | (congr 2; bv_omega) | bv_omega

theorem spec (out v : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    prog.toExecutable.ProcSpec (lbl "ssz_length_chunk") ra
      (fun t => SysV.Call 0 (Owned 32 out ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = v)
      (fun t s => SysV.Ret 0 (Eq ((lengthChunk v).At out) ⋆ R) ra t s) := by
  rw [lbl_entry]
  rintro t ⟨⟨-, hdf, hmem⟩, hout, hv⟩
  simp only [Owned.zero, emp_sep, owned32_eq] at hmem
  generalize hF : RetCell ra t.regs.rsp.toBitVec = F at hmem
  have h : t.dmem =⋆ Owned 8 out ⋆ (Owned 8 (out + 8) ⋆ (Owned 8 (out + 16) ⋆
      (Owned 8 (out + 24) ⋆ (F ⋆ R)))) := by ecancel
  obtain ⟨b0, hb0, h⟩ := Owned.elim h
  have h : t.dmem =⋆ Owned 8 (out + 8) ⋆ (Eq (b0.At out) ⋆ (Owned 8 (out + 16) ⋆
      (Owned 8 (out + 24) ⋆ (F ⋆ R)))) := by ecancel
  obtain ⟨b1, hb1, h⟩ := Owned.elim h
  have h : t.dmem =⋆ Owned 8 (out + 16) ⋆ (Eq (b0.At out) ⋆ (Eq (b1.At (out + 8)) ⋆
      (Owned 8 (out + 24) ⋆ (F ⋆ R)))) := by ecancel
  obtain ⟨b2, hb2, h⟩ := Owned.elim h
  have h : t.dmem =⋆ Owned 8 (out + 24) ⋆ (Eq (b0.At out) ⋆ (Eq (b1.At (out + 8)) ⋆
      (Eq (b2.At (out + 16)) ⋆ (F ⋆ R)))) := by ecancel
  obtain ⟨b3, hb3, h⟩ := Owned.elim h
  have h0 : t.dmem =⋆ Eq (b0.At out) ⋆ (Eq (b1.At (out + 8)) ⋆ (Eq (b2.At (out + 16)) ⋆
      (Eq (b3.At (out + 24)) ⋆ (F ⋆ R)))) := by ecancel
  have h1 := Mem.storeInt_sep out 8 b0 _ _ ⟨h0, hb0⟩ v.toInt
  have h1' : Mem.storeInt t.dmem out 8 v.toInt =⋆ Eq (b1.At (out + 8)) ⋆
      (Eq ((Int.toBytes 8 v.toInt).At out) ⋆ (Eq (b2.At (out + 16)) ⋆
      (Eq (b3.At (out + 24)) ⋆ (F ⋆ R)))) := by ecancel
  have h2 := Mem.storeInt_sep (out + 8) 8 b1 _ _ ⟨h1', hb1⟩ 0
  have h2' : (Mem.storeInt t.dmem out 8 v.toInt).storeInt (out + 8) 8 0 =⋆
      Eq (b2.At (out + 16)) ⋆ (Eq ((Int.toBytes 8 v.toInt).At out) ⋆
      (Eq ((Int.toBytes 8 0).At (out + 8)) ⋆ (Eq (b3.At (out + 24)) ⋆ (F ⋆ R)))) := by ecancel
  have h3 := Mem.storeInt_sep (out + 16) 8 b2 _ _ ⟨h2', hb2⟩ 0
  have h3' : ((Mem.storeInt t.dmem out 8 v.toInt).storeInt (out + 8) 8 0).storeInt (out + 16) 8 0 =⋆
      Eq (b3.At (out + 24)) ⋆ (Eq ((Int.toBytes 8 v.toInt).At out) ⋆
      (Eq ((Int.toBytes 8 0).At (out + 8)) ⋆ (Eq ((Int.toBytes 8 0).At (out + 16)) ⋆ (F ⋆ R)))) := by
    ecancel
  have h4 := Mem.storeInt_sep (out + 24) 8 b3 _ _ ⟨h3', hb3⟩ 0
  subst hF
  have h5 : ((((Mem.storeInt t.dmem out 8 v.toInt).storeInt (out + 8) 8 0).storeInt (out + 16) 8
      0).storeInt (out + 24) 8 0) =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Eq ((Int.toBytes 8 v.toInt).At out) ⋆ (Eq ((Int.toBytes 8 0).At (out + 8)) ⋆
      (Eq ((Int.toBytes 8 0).At (out + 16)) ⋆ (Eq ((Int.toBytes 8 0).At (out + 24)) ⋆ R)))) := by
    ecancel
  subst hout hv
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h0
  case h_len => exact hb0
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h1'
  case h_len => exact hb1
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h2'
  case h_len => exact hb2
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h3'
  case h_len => exact hb3
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h5
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) only [Owned.zero, emp_sep, lengthChunk_At]
    simp (config := { zetaDelta := true })
    refine Owned.intro ?_ (Int.toBytes_length 8 ra.toBitVec.toInt)
    simp only [sep_assoc] at h5 ⊢
    exact h5

end SszAsm.LengthChunk
