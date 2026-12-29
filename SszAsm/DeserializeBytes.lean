import SszAsm.Merkle.Proc

/-!
# Deserialization of a fixed-size value held as its encoding

    int ssz_deserialize_bytes(uint8_t *out /* rdi */, const uint8_t *in /* rsi */,
                              size_t len /* rdx */, size_t size /* rcx */);

Returns 0 and copies the `len` input bytes to `out` when `len = size`; returns 1 and writes
nothing otherwise.  For a type of fixed size all of whose inputs of that size are valid — a
byte vector, an unsigned integer of any width — this is `Ssz.deserialize`: the theorems that
say so are in `SszAsm.Lib`.

The copy is a call to `ssz_serialize_bytes`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm.DeserializeBytes

def deser : Program := ⸨prog|
ssz_deserialize_bytes:
  cmpq %rcx, %rdx
  jne ssz_deserialize_bytes_bad
  subq $8, %rsp
  call ssz_serialize_bytes
  addq $8, %rsp
  movq $0, %rax
  ret
ssz_deserialize_bytes_bad:
  movq $1, %rax
  ret
⸩

/-- The procedure with the procedures that follow it in the library, among them the copy. -/
abbrev prog : Program := deser ++ Merkle.prog

variable [WellFormedLayout prog]

theorem copyIn (out inp : BitVec 64) (dst src : List UInt8) (n : Nat) (F : Mem 64 → Prop)
    (ra : Int64) :
    CallSpec prog (some "ssz_serialize_bytes") ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ F)) ra t ∧
        (t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧ t.regs.rdx.toNat = n ∧
          dst.length = n ∧ src.length = n))
      (fun t s => SysV.Ret 0 (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ F)) ra t s) := by
  refine callSpec_conseq (CallSpec.of_slice (Bytes.copy_spec out inp dst src n F ra)) ?_ ?_
  · rintro t ⟨hcall, h⟩
    refine ⟨?_, h⟩
    rw [sep_assoc]; exact hcall
  · rintro t s - ⟨hret, -⟩
    rw [sep_assoc] at hret; exact hret

theorem deser_spec (out inp : BitVec 64) (dst src : List UInt8) (size : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog (some "ssz_deserialize_bytes") ra
      (fun t =>
        SysV.Call 16 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toNat = size ∧ dst.length = size)
      (fun t s =>
        if src.length = size then
          SysV.Ret 16 (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧ s.regs.rax.toNat = 0
        else
          SysV.Ret 16 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hdst⟩
  have hrdx' : t.regs.rdx.toBitVec.toNat = src.length := hrdx
  have hrcx' : t.regs.rcx.toBitVec.toNat = size := hrcx
  by_cases heq : src.length = size
  · simp only [heq, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vcmp _
    have hvcmp : vcmp = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec := by kval
    have hc : (!vcmp == BitVec.zero 64) = false := by
      have : vcmp = 0#64 := by rw [hvcmp]; bv_omega
      rw [this]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have e16 : Owned 16 (t.regs.rsp.toBitVec - 16) =
        Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ Owned 8 (t.regs.rsp.toBitVec - 8) := by
      rw [show Owned 16 = Owned (8 + 8) from rfl, Owned.split 8 8 _ (by decide),
        show t.regs.rsp.toBitVec - 16 + BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 8 by
          bv_omega]
    have hm0 : t.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        ((Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ Owned 8 (t.regs.rsp.toBitVec - 8)) ⋆
          (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
      rw [← e16]; exact hmem
    have hm1 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8 - 8) ⋆
        (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆ R)))) := by
      rw [show t.regs.rsp.toBitVec - 8 - 8 = t.regs.rsp.toBitVec - 16 by bv_omega]
      refine cast (congrFun ?_ t.dmem) hm0
      ac_rfl
    sym =>
    kstep 0
    kstep 1
    tactic =>
    rename_i vsub _
    have hvsub : vsub = t.regs.rsp.toBitVec - 8#64 := by kval
    refine SszAsm.sysv_call_at (k := 4) (lbl := "ssz_serialize_bytes") (by decide +kernel)
      (by decide +kernel)
      (copyIn out inp dst src size _ _) _ (by rw [hvsub]; exact hm1)
      (by show vsub.toNat % 16 = 0; rw [hvsub]; bv_omega) hdf
      ⟨hrdi, hrsi, heq ▸ hrdx, hdst, heq⟩ ?_
    intro s' hrsp' hdf' hsaved hm'
    have hsp : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8 := by rw [hrsp']; exact hvsub
    have hm2 : s'.dmem =⋆ Owned 8 (vsub - 8) ⋆
        (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆ R)))) := hm'
    rw [hvsub, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16 by bv_omega] at hm2
    have g0 : s'.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        ((Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ Owned 8 (t.regs.rsp.toBitVec - 8)) ⋆
          (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
      refine cast (congrFun ?_ s'.dmem) hm2
      ac_rfl
    have g : s'.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At
          (8#64 + s'.regs.rsp.toBitVec)) ⋆
        ((Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ Owned 8 (t.regs.rsp.toBitVec - 8)) ⋆
          (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
      rw [show 8#64 + s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec by rw [hsp]; bv_omega]
      exact g0
    sym =>
    kstep 2
    kstep
    case h_mem => tactic => kval; exact g
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, rfl⟩
    · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · kval
      rw [hsp]; bv_omega
    · have k := Owned.intro g0 (Int.toBytes_length 8 _)
      rw [← e16] at k
      exact k
  · simp only [heq, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vcmp _
    have hvcmp : vcmp = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec := by kval
    have hc : (!vcmp == BitVec.zero 64) = true := by
      have : (vcmp == BitVec.zero 64) = false := by
        rw [beq_eq_false_iff_ne, hvcmp]; intro h; apply heq
        have : t.regs.rdx.toBitVec - t.regs.rcx.toBitVec = 0#64 := h
        bv_omega
      rw [this]; rfl
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)

end SszAsm.DeserializeBytes
