import SszAsm.Merkle.Proc

/-!
# Deserialization of a fixed-size value held as its encoding

    int ssz_deserialize_bytes(uint8_t *out /* rdi */, const uint8_t *in /* rsi */,
                              size_t len /* rdx */, size_t size /* rcx */);

Returns 0 and copies the `len` input bytes to `out` when `len = size`; returns 1 and writes
nothing otherwise.  For a type of fixed size all of whose inputs of that size are valid — a
byte vector, an unsigned integer of any width — this is `Ssz.deserialize`: the theorems that
say so are in `SszAsm.Lib`.

    int ssz_deserialize_bytelist(uint8_t *out, const uint8_t *in, size_t len, size_t limit);

The same with `len ≤ limit` (unsigned) in place of `len = size`: deserialization of a byte list.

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
ssz_deserialize_bytes_copy:
  subq $8, %rsp
  call ssz_serialize_bytes
  addq $8, %rsp
  movq $0, %rax
  ret
ssz_deserialize_bytes_bad:
  movq $1, %rax
  ret
ssz_deserialize_bytelist:
  cmpq %rcx, %rdx
  ja ssz_deserialize_bytes_bad
  jmp ssz_deserialize_bytes_copy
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

/-- The state at entry, as the two tails see it. -/
def Entry (F : Mem 64 → Prop) (ra : Int64) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.df = false ∧
  s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
    (Owned 16 (s.regs.rsp.toBitVec - 16) ⋆ F)

/-- Refuse: return 1, write nothing. -/
theorem reject (F : Mem 64 → Prop) (ra : Int64) (s : MachineData) (h : Entry F ra s) :
    Eventually (step1 prog.toExecutable)
      (fun s' => s'.pc = ra ∧ SysV.Ret 16 F ra s s'.data ∧ s'.data.regs.rax.toNat = 1)
      ⟨s, prog.toExecutable.addrOf 9⟩ := by
  obtain ⟨hal, hdf, hmem⟩ := h
  sym =>
  kstep 1
  kstep
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)

/-- Accept: copy `n` bytes, return 0. -/
theorem accept (out inp : BitVec 64) (dst src : List UInt8) (n : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (s : MachineData)
    (h : Entry (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra s)
    (hrdi : s.regs.rdi.toBitVec = out) (hrsi : s.regs.rsi.toBitVec = inp)
    (hrdx : s.regs.rdx.toNat = n) (hdst : dst.length = n) (hsrc : src.length = n) :
    Eventually (step1 prog.toExecutable)
      (fun s' => s'.pc = ra ∧
        SysV.Ret 16 (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra s s'.data ∧
        s'.data.regs.rax.toNat = 0)
      ⟨s, prog.toExecutable.addrOf 3⟩ := by
  obtain ⟨hal, hdf, hmem⟩ := h
  have e16 : Owned 16 (s.regs.rsp.toBitVec - 16) =
      Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ Owned 8 (s.regs.rsp.toBitVec - 8) := by
    rw [show Owned 16 = Owned (8 + 8) from rfl, Owned.split 8 8 _ (by decide),
      show s.regs.rsp.toBitVec - 16 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8 by
        bv_omega]
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      ((Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ Owned 8 (s.regs.rsp.toBitVec - 8)) ⋆
        (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
    rw [← e16]; exact hmem
  have hm1 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8 - 8) ⋆
      (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆ R)))) := by
    rw [show s.regs.rsp.toBitVec - 8 - 8 = s.regs.rsp.toBitVec - 16 by bv_omega]
    refine cast (congrFun ?_ s.dmem) hm0
    ac_rfl
  sym =>
  kstep 1
  tactic =>
  rename_i vsub _
  have hvsub : vsub = s.regs.rsp.toBitVec - 8#64 := by kval
  refine SszAsm.sysv_call_at (k := 5) (lbl := "ssz_serialize_bytes") (by decide +kernel)
    (by decide +kernel)
    (copyIn out inp dst src n _ _) _ (by rw [hvsub]; exact hm1)
    (by show vsub.toNat % 16 = 0; rw [hvsub]; bv_omega) hdf
    ⟨hrdi, hrsi, hrdx, hdst, hsrc⟩ ?_
  intro s' hrsp' hdf' hsaved hm'
  have hsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 := by rw [hrsp']; exact hvsub
  have hm2 : s'.dmem =⋆ Owned 8 (vsub - 8) ⋆
      (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆ R)))) := hm'
  rw [hvsub, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16 by bv_omega] at hm2
  have g0 : s'.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      ((Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ Owned 8 (s.regs.rsp.toBitVec - 8)) ⋆
        (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
    refine cast (congrFun ?_ s'.dmem) hm2
    ac_rfl
  have g : s'.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At
        (8#64 + s'.regs.rsp.toBitVec)) ⋆
      ((Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ Owned 8 (s.regs.rsp.toBitVec - 8)) ⋆
        (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R))) := by
    rw [show 8#64 + s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec by rw [hsp]; bv_omega]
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
    rename_i vcmp st
    have hvcmp : vcmp = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec := by kval
    have hc : (!vcmp == BitVec.zero 64) = false := by
      have : vcmp = 0#64 := by rw [hvcmp]; bv_omega
      rw [this]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine accept out inp dst src size R ra { t with status := st } ?_ ?_ ?_ ?_ hdst heq
    · exact ⟨hal, hdf, hmem⟩
    · exact hrdi
    · exact hrsi
    · exact heq ▸ hrdx
  · simp only [heq, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vcmp st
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
    tactic =>
    refine reject _ ra { t with status := st } ?_
    exact ⟨hal, hdf, hmem⟩

/-- `ssz_deserialize_bytelist`: the output buffer has room for `limit` bytes; on success its
first `src.length` bytes are the input and the rest is unchanged. -/
theorem bytelist_spec (out inp : BitVec 64) (old src : List UInt8) (limit : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog (some "ssz_deserialize_bytelist") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toNat = limit ∧ old.length = limit)
      (fun t s =>
        if src.length ≤ limit then
          SysV.Ret 16 (Eq ((src ++ old.drop src.length).At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        else
          SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hold⟩
  have hrdx' : t.regs.rdx.toBitVec.toNat = src.length := hrdx
  have hrcx' : t.regs.rcx.toBitVec.toNat = limit := hrcx
  have hlim : limit < 2 ^ 64 := by rw [← hrcx']; exact BitVec.isLt _
  by_cases hle : src.length ≤ limit
  · simp only [hle, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vcmp st
    have hvcmp : vcmp = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec := by kval
    have hc : (!vcmp.unsigned != t.regs.rdx.toBitVec.unsigned - t.regs.rcx.toBitVec.unsigned
        && !vcmp == BitVec.zero 64) = false := by
      rw [hvcmp]; simp only [BitVec.unsigned]
      by_cases he : t.regs.rdx.toBitVec = t.regs.rcx.toBitVec
      · rw [he]; simp
      · have hne : t.regs.rdx.toBitVec.toNat ≠ t.regs.rcx.toBitVec.toNat :=
          fun h => he (BitVec.eq_of_toNat_eq h)
        have : (((t.regs.rdx.toBitVec - t.regs.rcx.toBitVec).toNat : Int) !=
            (t.regs.rdx.toBitVec.toNat : Int) - (t.regs.rcx.toBitVec.toNat : Int)) = true := by
          rw [bne_iff_ne]; omega
        rw [this]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    have hsplit : ∀ x : List UInt8, x.length = src.length →
        Eq ((x ++ old.drop src.length).At out) =
          Eq (x.At out) ⋆ Eq ((old.drop src.length).At (out + BitVec.ofNat 64 src.length)) := by
      intro x hx
      rw [Mem.At_append_sep _ _ _ (by rw [hx, List.length_drop]; omega), hx]
    have hmem' : t.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (Eq ((old.take src.length).At out) ⋆
          (Eq (src.At inp) ⋆
            (Eq ((old.drop src.length).At (out + BitVec.ofNat 64 src.length)) ⋆ R)))) := by
      have h := hmem
      rw [← List.take_append_drop src.length old,
        hsplit (old.take src.length) (by rw [List.length_take]; omega)] at h
      refine cast (congrFun ?_ t.dmem) h
      ac_rfl
    refine eventually_weaken _ _ _ _ ?_
      (accept out inp (old.take src.length) src src.length
        (Eq ((old.drop src.length).At (out + BitVec.ofNat 64 src.length)) ⋆ R) ra
        { t with status := st } ?_ ?_ ?_ ?_
        (by rw [List.length_take]; omega) rfl)
    rotate_left
    · exact ⟨hal, hdf, hmem'⟩
    · exact hrdi
    · exact hrsi
    · exact hrdx
    rintro s' ⟨hpc, ⟨hsp, hdf', hsaved, hm'⟩, hrax⟩
    refine ⟨hpc, ⟨hsp, hdf', hsaved, ?_⟩, hrax⟩
    rw [hsplit src rfl]
    refine cast (congrFun ?_ s'.data.dmem) hm'
    ac_rfl
  · simp only [hle, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vcmp st
    have hvcmp : vcmp = t.regs.rdx.toBitVec - t.regs.rcx.toBitVec := by kval
    have hc : (!vcmp.unsigned != t.regs.rdx.toBitVec.unsigned - t.regs.rcx.toBitVec.unsigned
        && !vcmp == BitVec.zero 64) = true := by
      rw [hvcmp]; simp only [BitVec.unsigned]
      have := t.regs.rdx.toBitVec.isLt
      have h1 : (t.regs.rdx.toBitVec - t.regs.rcx.toBitVec).toNat =
          t.regs.rdx.toBitVec.toNat - t.regs.rcx.toBitVec.toNat := by
        rw [BitVec.toNat_sub]; omega
      have a : (((t.regs.rdx.toBitVec - t.regs.rcx.toBitVec).toNat : Int) !=
          (t.regs.rdx.toBitVec.toNat : Int) - (t.regs.rcx.toBitVec.toNat : Int)) = false := by
        simp only [bne_eq_false_iff_eq]; omega
      have b : (t.regs.rdx.toBitVec - t.regs.rcx.toBitVec == BitVec.zero 64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        rw [h1] at this; simp at this; omega
      rw [a, b]; rfl
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine reject _ ra { t with status := st } ?_
    exact ⟨hal, hdf, hmem⟩

end SszAsm.DeserializeBytes
