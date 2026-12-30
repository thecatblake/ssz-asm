import SszAsm.Common

/-!
# Byte copy

    size_t ssz_serialize_bytes(uint8_t *out /* rdi */, const uint8_t *in /* rsi */, size_t n /* rdx */);

Copies `n` bytes and returns `n`.  Every SSZ type whose value sits in memory as the bytes of
its encoding is serialized by this procedure; the theorems that say so are in
`SszAsm.Lib`.

The loop and its proof follow `Kraken/X64/Examples/Memcpy.lean` (MIT licence, AeneasVerif).
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm.Bytes

theorem byte_roundtrip (b : UInt8) :
    Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [b])).toInt = [b] := by
  have h := UInt8.toBytes_ofBytes [b] (Nat.le_refl 1)
  simpa [UInt8.toBytes, UInt8.ofBytes] using h

theorem replaceLow_low (r : BitVec 64) (b : BitVec 8) :
    BitVec.ofNat 8 (r.replaceLow b).toNat = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  change (r.replaceLow b).getLsbD i = b.getLsbD i
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth,
    show i < 64 by omega, decide_true, Bool.true_and]
  rw [show (r.drop 8).append b = r.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]

theorem sep_cons (b : UInt8) (bs : List UInt8) (p : BitVec 64)
    (h_len : bs.length + 1 ≤ 2 ^ 64) :
    Eq ((b :: bs).At p) = Eq ([b].At p) ⋆ Eq (bs.At (p + 1#64)) := by
  simpa [Nat.add_comm] using Mem.At_append_sep [b] bs p (by simp; omega)

/-- `ssz_serialize_bytes`: copy `rdx` bytes from `rsi` to `rdi`, return the count.
Whole 8-byte words first, then the remaining `rdx mod 8` bytes one at a time. -/
def copy : Program := ⸨prog|
ssz_serialize_bytes:
  movq %rdx, %rax
  movq %rdx, %r8
  shrq $3, %r8
  andq $7, %rdx
  subq $0, %r8
  jz ssz_copy_tail
ssz_copy_words:
  movq (%rsi), %rcx
  movq %rcx, (%rdi)
  addq $8, %rsi
  addq $8, %rdi
  subq $1, %r8
  jnz ssz_copy_words
ssz_copy_tail:
  subq $0, %rdx
  jz ssz_copy_done
ssz_copy_loop:
  movb (%rsi), %cl
  movb %cl, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %rdx
  jnz ssz_copy_loop
ssz_copy_done:
  ret
⸩

/-- Symbolic execution of one iteration of the byte loop. -/
theorem byte_step [WellFormedLayout copy] (s : MachineData)
    (b0 d0 : UInt8) (R_src R_dst : Mem 64 → Prop)
    (h_src : s.dmem =⋆ Eq ([b0].At s.regs.rsi.toBitVec) ⋆ R_src)
    (h_dst : s.dmem =⋆ Eq ([d0].At s.regs.rdi.toBitVec) ⋆ R_dst) :
    Eventually (step1 copy.toExecutable)
      (fun st =>
        st.pc = (if s.regs.rdx.toBitVec - 1#64 == 0#64
          then copy.toExecutable.addrOf 24
          else copy.toExecutable.addrOf 17) ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rsp = s.regs.rsp ∧
        st.data.regs.rsi = s.regs.rsi + 1 ∧
        st.data.regs.rdi = s.regs.rdi + 1 ∧
        st.data.regs.rdx = s.regs.rdx - 1 ∧
        st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧
        st.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 1
          (BitVec.ofInt 8 (Int.ofBytes [b0])).toInt)
      ⟨s, copy.toExecutable.addrOf 17⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h_src
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h_dst
  case h_len => exact rfl
  kstep 4
  tactic =>
  rename_i v_rsi _ v_rdi _ v_rdx _
  have h_rsi_eq : v_rsi = s.regs.rsi.toBitVec + 1#64 := by grind
  have h_rdi_eq : v_rdi = s.regs.rdi.toBitVec + 1#64 := by grind
  have h_rdx_eq : v_rdx = s.regs.rdx.toBitVec - 1#64 := by grind
  by_cases hzero : s.regs.rdx.toBitVec - 1#64 = 0#64
  · have hcond : (!(v_rdx == BitVec.zero 64)) = false := by
      simp [h_rdx_eq, hzero, BitVec.zero]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl,
      by simp [h_rsi_eq],
      by simp [h_rdi_eq],
      by simp [h_rdx_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    · simp (config := { zetaDelta := true })
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), replaceLow_low]
  · have hcond : (!(v_rdx == BitVec.zero 64)) = true := by
      simp [h_rdx_eq, hzero, BitVec.zero]
    simp only [hcond, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl,
      by simp [h_rsi_eq],
      by simp [h_rdi_eq],
      by simp [h_rdx_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    · simp (config := { zetaDelta := true })
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), replaceLow_low]

/-- One iteration of the word loop. -/
theorem word_step [WellFormedLayout copy] (s : MachineData)
    (w d : List UInt8) (F : Mem 64 → Prop) (hw : w.length = 8) (hd : d.length = 8)
    (h : s.dmem =⋆ Eq (d.At s.regs.rdi.toBitVec) ⋆ (Eq (w.At s.regs.rsi.toBitVec) ⋆ F)) :
    Eventually (step1 copy.toExecutable)
      (fun st =>
        st.pc = (if s.regs.r8.toBitVec - 1#64 == 0#64
          then copy.toExecutable.addrOf 14
          else copy.toExecutable.addrOf 7) ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rsp = s.regs.rsp ∧
        st.data.regs.rsi = s.regs.rsi + 8 ∧
        st.data.regs.rdi = s.regs.rdi + 8 ∧
        st.data.regs.r8 = s.regs.r8 - 1 ∧
        st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧
        st.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 8
          (BitVec.ofInt 64 (Int.ofBytes w)).toInt)
      ⟨s, copy.toExecutable.addrOf 7⟩ := by
  have h0 := rot2 h
  sym =>
  kstep 1
  case h_mem => tactic => kmem h0
  case h_len => exact hw
  kstep 1
  case h_mem => tactic => kmem h
  case h_len => exact hd
  kstep 4
  tactic =>
  rename_i v_rsi _ v_rdi _ v_r8 _
  have h_rsi_eq : v_rsi = s.regs.rsi.toBitVec + 8#64 := by grind
  have h_rdi_eq : v_rdi = s.regs.rdi.toBitVec + 8#64 := by grind
  have h_r8_eq : v_r8 = s.regs.r8.toBitVec - 1#64 := by grind
  by_cases hzero : s.regs.r8.toBitVec - 1#64 = 0#64
  · have hcond : (!(v_r8 == BitVec.zero 64)) = false := by
      simp [h_r8_eq, hzero, BitVec.zero]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl, rfl,
      by simp [h_rsi_eq],
      by simp [h_rdi_eq],
      by simp [h_r8_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    · simp (config := { zetaDelta := true })
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hcond : (!(v_r8 == BitVec.zero 64)) = true := by
      simp [h_r8_eq, hzero, BitVec.zero]
    simp only [hcond, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl, rfl,
      by simp [h_rsi_eq],
      by simp [h_rdi_eq],
      by simp [h_r8_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    · simp (config := { zetaDelta := true })
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]


/-- Ghost state threaded through the loop invariants. -/
structure LoopGhost where
  dstPtr : BitVec 64
  srcPtr : BitVec 64
  dst : List UInt8
  src : List UInt8
  frame : Mem 64 → Prop

theorem ptr_step (p : BitVec 64) (k : Nat) :
    p + 8 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (8 + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

/-- The byte loop: from `ssz_copy_tail` with `rdx` bytes left, to `ssz_copy_done`. -/
theorem tail_phase [WellFormedLayout copy] (t s : MachineData) (n : Nat)
    (dp sp : BitVec 64) (dst src : List UInt8) (frame₀ : Mem 64 → Prop)
    (h_rdx : s.regs.rdx.toNat = dst.length)
    (h_rdi : s.regs.rdi.toBitVec = dp) (h_rsi : s.regs.rsi.toBitVec = sp)
    (h_rax : s.regs.rax.toNat = n) (h_rsp : s.regs.rsp = t.regs.rsp) (hdf : s.df = false)
    (h_saved₀ : SysV.SavedRegs t s) (h_len : src.length = dst.length)
    (hmem₀ : s.dmem =⋆ Eq (dst.At dp) ⋆ Eq (src.At sp) ⋆ frame₀) :
    Eventually (step1 copy.toExecutable)
      (fun st =>
        st.pc = copy.toExecutable.addrOf 24 ∧
        st.data.regs.rax.toNat = n ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq (src.At dp) ⋆ Eq (src.At sp) ⋆ frame₀))
      ⟨s, copy.toExecutable.addrOf 14⟩ := by
  by_cases hn : dst.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero (h_len.trans hn)
    simp only [List.length_nil] at h_rdx
    sym => kstep 2; tactic =>
    rename_i v status
    have hv : v = 0 := by grind
    simp [hv]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, h_rax, h_rsp, hdf, h_saved₀, hmem₀⟩
  · sym => kstep 2; tactic =>
    rename_i v status
    have hzf : (v == BitVec.zero 64) = false := by grind
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tailrec_loop
      (onLoop := fun (g : LoopGhost) st =>
        st.pc = copy.toExecutable.addrOf 17 ∧
        0 < g.dst.length ∧
        st.data.regs.rdx.toNat = g.dst.length ∧
        st.data.regs.rdi.toBitVec = g.dstPtr ∧
        st.data.regs.rsi.toBitVec = g.srcPtr ∧
        st.data.regs.rax.toNat = n ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        g.src.length = g.dst.length ∧
        (st.data.dmem =⋆ Eq (g.dst.At g.dstPtr) ⋆ Eq (g.src.At g.srcPtr) ⋆ g.frame))
      (onExit := fun (g : LoopGhost) st =>
        st.pc = copy.toExecutable.addrOf 24 ∧
        st.data.regs.rax.toNat = n ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq (g.src.At g.dstPtr) ⋆ Eq (g.src.At g.srcPtr) ⋆ g.frame))
      (fun g' g => g'.dst.length < g.dst.length)
      (InvImage.wf (fun g : LoopGhost => g.dst.length) Nat.lt_wfRel.wf)
      ⟨dp, sp, dst, src, frame₀⟩
      ⟨rfl, Nat.pos_of_ne_zero hn,
        by grind, h_rdi, h_rsi, h_rax, h_rsp, hdf, h_saved₀, h_len, hmem₀⟩
      ?_ (fun _ h => h)
    -- Loop body: one byte copied per iteration
    rintro ⟨dp, sp, dbs, sbs, frame⟩ ⟨s, pc⟩
      ⟨hpc, hv_pos, h_rdx_v, h_rdi_v, h_rsi_v, h_rax_v, h_rsp_v, h_df_v, h_saved, h_sl, h_m⟩
    dsimp only at hpc hv_pos h_rdx_v h_rdi_v h_rsi_v h_rax_v h_rsp_v h_df_v h_saved h_sl h_m
    subst hpc
    cases dbs with
    | nil => simp at hv_pos
    | cons d0 ds =>
      cases sbs with
      | nil => simp at h_sl
      | cons b0 bs =>
        simp only [List.length_cons] at h_rdx_v h_sl
        have h_lt64 : ds.length + 1 < 2 ^ 64 := h_rdx_v ▸ s.regs.rdx.toNat_lt
        rw [sep_cons d0 ds dp (by omega), sep_cons b0 bs sp (by omega)] at h_m
        have h_m_src : s.dmem =⋆ Eq ([b0].At s.regs.rsi.toBitVec) ⋆
            (Eq ([d0].At dp) ⋆ Eq (ds.At (dp + 1#64)) ⋆ Eq (bs.At (sp + 1#64)) ⋆ frame) := by
          rw [h_rsi_v]; ecancel
        have h_m_dst : s.dmem =⋆ Eq ([d0].At s.regs.rdi.toBitVec) ⋆
            (Eq (ds.At (dp + 1#64)) ⋆ Eq ([b0].At sp) ⋆ Eq (bs.At (sp + 1#64)) ⋆ frame) := by
          rw [h_rdi_v]; ecancel
        refine eventually_weaken _ _ _ _ ?_ (byte_step s b0 d0 _ _ h_m_src h_m_dst)
        rintro st ⟨hpc', hrax', hrsp', hrsi', hrdi', hrdx', hdf', hsaved', hdmem'⟩
        have hdmem_sep : st.data.dmem =⋆
            Eq ([b0].At dp) ⋆ Eq (ds.At (dp + 1#64)) ⋆
            Eq ([b0].At sp) ⋆ Eq (bs.At (sp + 1#64)) ⋆ frame := by
          have hs := Mem.storeInt_sep s.regs.rdi.toBitVec 1 [d0]
            (Eq (ds.At (dp + 1#64)) ⋆ Eq ([b0].At sp) ⋆ Eq (bs.At (sp + 1#64)) ⋆ frame)
            s.dmem ⟨h_m_dst, rfl⟩ (BitVec.ofInt 8 (Int.ofBytes [b0])).toInt
          rw [← hdmem'] at hs
          rw [h_rdi_v, byte_roundtrip] at hs
          simpa only [sep_assoc] using hs
        have hsaved_t : SysV.SavedRegs t st.data :=
          ⟨hsaved'.1.trans h_saved.1, hsaved'.2.1.trans h_saved.2.1,
           hsaved'.2.2.1.trans h_saved.2.2.1, hsaved'.2.2.2.1.trans h_saved.2.2.2.1,
           hsaved'.2.2.2.2.1.trans h_saved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans h_saved.2.2.2.2.2⟩
        by_cases hv1 : ds.length = 0
        · have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hv1
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hds_nil; subst hbs_nil
          have hzero : (s.regs.rdx.toBitVec - 1#64 == 0#64) = true := by
            simp only [beq_iff_eq]
            apply BitVec.eq_of_toNat_eq
            have : s.regs.rdx.toBitVec.toNat = 1 := h_rdx_v
            simp [BitVec.toNat_sub, this]
          simp only [hzero, ↓reduceIte] at hpc'
          refine .break ⟨hpc', by rw [hrax', h_rax_v], by rw [hrsp', h_rsp_v],
            by rw [hdf', h_df_v], hsaved_t, ?_⟩
          dsimp only
          rw [sep_cons b0 [] dp (by decide), sep_cons b0 [] sp (by decide)]
          ecancel
        · have hnz : (s.regs.rdx.toBitVec - 1#64 == 0#64) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            have h1 : s.regs.rdx.toBitVec.toNat = ds.length + 1 := h_rdx_v
            have h2 := congrArg BitVec.toNat heq
            simp [BitVec.toNat_sub, h1] at h2
            omega
          simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc'
          refine .loop
            ⟨dp + 1#64, sp + 1#64, ds, bs, Eq ([b0].At dp) ⋆ Eq ([b0].At sp) ⋆ frame⟩
            ⟨hpc', by dsimp; omega, ?_, ?_, ?_, by rw [hrax', h_rax_v], by rw [hrsp', h_rsp_v],
             by rw [hdf', h_df_v], hsaved_t, by dsimp; omega, ?_⟩
            (by dsimp; omega) ?_
          · rw [hrdx']
            change (s.regs.rdx.toBitVec - 1#64).toNat = ds.length
            have h1 : s.regs.rdx.toBitVec.toNat = ds.length + 1 := h_rdx_v
            simp [BitVec.toNat_sub, h1]; omega
          · change st.data.regs.rdi.toBitVec = dp + 1#64
            rw [hrdi', UInt64.toBitVec_add, h_rdi_v]; rfl
          · change st.data.regs.rsi.toBitVec = sp + 1#64
            rw [hrsi', UInt64.toBitVec_add, h_rsi_v]; rfl
          · dsimp only; ecancel
          · rintro t_s ⟨hQ_pc, hQ_rax, hQ_rsp, hQ_df, hQ_saved, hQ_mem⟩
            dsimp only at hQ_pc hQ_rax hQ_rsp hQ_df hQ_saved hQ_mem ⊢
            refine ⟨hQ_pc, hQ_rax, hQ_rsp, hQ_df, hQ_saved, ?_⟩
            rw [sep_cons b0 bs dp (by omega), sep_cons b0 bs sp (by omega)]
            ecancel

/-- The word loop: from `ssz_copy_words` with `r8` words left, to `ssz_copy_tail`. -/
theorem word_phase [WellFormedLayout copy] (t s : MachineData) (n m : Nat)
    (dp sp : BitVec 64) (dst src : List UInt8) (frame₀ : Mem 64 → Prop)
    (hpos : 0 < dst.length) (hbound : dst.length < 2 ^ 64)
    (h_r8 : s.regs.r8.toNat * 8 = dst.length) (h_rdx : s.regs.rdx.toNat = m)
    (h_rdi : s.regs.rdi.toBitVec = dp) (h_rsi : s.regs.rsi.toBitVec = sp)
    (h_rax : s.regs.rax.toNat = n) (h_rsp : s.regs.rsp = t.regs.rsp) (hdf : s.df = false)
    (h_saved₀ : SysV.SavedRegs t s) (h_len : src.length = dst.length)
    (hmem₀ : s.dmem =⋆ Eq (dst.At dp) ⋆ Eq (src.At sp) ⋆ frame₀) :
    Eventually (step1 copy.toExecutable)
      (fun st =>
        st.pc = copy.toExecutable.addrOf 14 ∧
        st.data.regs.rdx.toNat = m ∧
        st.data.regs.rdi.toBitVec = dp + BitVec.ofNat 64 dst.length ∧
        st.data.regs.rsi.toBitVec = sp + BitVec.ofNat 64 dst.length ∧
        st.data.regs.rax.toNat = n ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq (src.At dp) ⋆ Eq (src.At sp) ⋆ frame₀))
      ⟨s, copy.toExecutable.addrOf 7⟩ := by
  refine tailrec_loop
    (onLoop := fun (g : LoopGhost) st =>
      st.pc = copy.toExecutable.addrOf 7 ∧
      0 < g.dst.length ∧ g.dst.length < 2 ^ 64 ∧
      st.data.regs.r8.toNat * 8 = g.dst.length ∧
      st.data.regs.rdx.toNat = m ∧
      st.data.regs.rdi.toBitVec = g.dstPtr ∧
      st.data.regs.rsi.toBitVec = g.srcPtr ∧
      st.data.regs.rax.toNat = n ∧
      st.data.regs.rsp = t.regs.rsp ∧
      st.data.df = false ∧
      SysV.SavedRegs t st.data ∧
      g.src.length = g.dst.length ∧
      (st.data.dmem =⋆ Eq (g.dst.At g.dstPtr) ⋆ Eq (g.src.At g.srcPtr) ⋆ g.frame))
    (onExit := fun (g : LoopGhost) st =>
      st.pc = copy.toExecutable.addrOf 14 ∧
      st.data.regs.rdx.toNat = m ∧
      st.data.regs.rdi.toBitVec = g.dstPtr + BitVec.ofNat 64 g.dst.length ∧
      st.data.regs.rsi.toBitVec = g.srcPtr + BitVec.ofNat 64 g.dst.length ∧
      st.data.regs.rax.toNat = n ∧
      st.data.regs.rsp = t.regs.rsp ∧
      st.data.df = false ∧
      SysV.SavedRegs t st.data ∧
      (st.data.dmem =⋆ Eq (g.src.At g.dstPtr) ⋆ Eq (g.src.At g.srcPtr) ⋆ g.frame))
    (fun g' g => g'.dst.length < g.dst.length)
    (InvImage.wf (fun g : LoopGhost => g.dst.length) Nat.lt_wfRel.wf)
    ⟨dp, sp, dst, src, frame₀⟩
    ⟨rfl, hpos, hbound, h_r8, h_rdx, h_rdi, h_rsi, h_rax, h_rsp, hdf, h_saved₀, h_len, hmem₀⟩
    ?_ (fun _ h => h)
  rintro ⟨dp, sp, dbs, sbs, frame⟩ ⟨s, pc⟩
    ⟨hpc, hv_pos, hv_lt, h_r8_v, h_rdx_v, h_rdi_v, h_rsi_v, h_rax_v, h_rsp_v, h_df_v, h_saved,
      h_sl, h_m⟩
  dsimp only at hpc hv_pos hv_lt h_r8_v h_rdx_v h_rdi_v h_rsi_v h_rax_v h_rsp_v h_df_v h_saved h_sl h_m
  subst hpc
  obtain ⟨d0, ds, rfl, hd0, hds⟩ := split8 dbs (n := dbs.length - 8) (by omega)
  obtain ⟨s0, ss, rfl, hs0, hss⟩ := split8 sbs (n := (d0 ++ ds).length - 8) (by omega)
  simp only [List.length_append, hd0] at hv_pos hv_lt h_r8_v h_sl hss hds
  have hss' : ss.length = ds.length := by omega
  rw [sep_assoc, At_cons_word d0 ds dp _ hd0 (by omega), At_cons_word s0 ss sp _ hs0 (by omega)] at h_m
  have h_ws : s.dmem =⋆ Eq (d0.At s.regs.rdi.toBitVec) ⋆ (Eq (s0.At s.regs.rsi.toBitVec) ⋆
      (Eq (ds.At (dp + 8)) ⋆ (Eq (ss.At (sp + 8)) ⋆ frame))) := by
    rw [h_rdi_v, h_rsi_v]; ecancel
  refine eventually_weaken _ _ _ _ ?_ (word_step s s0 d0 _ hs0 hd0 h_ws)
  rintro st ⟨hpc', hrax', hrdx', hrsp', hrsi', hrdi', hr8', hdf', hsaved', hdmem'⟩
  have g := store_word h_ws hd0 hs0
  rw [← hdmem', h_rdi_v, h_rsi_v] at g
  have hsaved_t : SysV.SavedRegs t st.data :=
    ⟨hsaved'.1.trans h_saved.1, hsaved'.2.1.trans h_saved.2.1,
     hsaved'.2.2.1.trans h_saved.2.2.1, hsaved'.2.2.2.1.trans h_saved.2.2.2.1,
     hsaved'.2.2.2.2.1.trans h_saved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans h_saved.2.2.2.2.2⟩
  have h_r8n : s.regs.r8.toBitVec.toNat * 8 = 8 + ds.length := h_r8_v
  have hrdi_st : st.data.regs.rdi.toBitVec = dp + 8 := by
    rw [hrdi', UInt64.toBitVec_add, h_rdi_v]; rfl
  have hrsi_st : st.data.regs.rsi.toBitVec = sp + 8 := by
    rw [hrsi', UInt64.toBitVec_add, h_rsi_v]; rfl
  by_cases hv1 : ds.length = 0
  · have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hv1
    have hss_nil : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hds_nil; subst hss_nil
    have hzero : (s.regs.r8.toBitVec - 1#64 == 0#64) = true := by
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      have : s.regs.r8.toBitVec.toNat = 1 := by
        simp only [List.length_nil] at h_r8n; omega
      simp [BitVec.toNat_sub, this]
    simp only [hzero, ↓reduceIte] at hpc'
    refine .break ⟨hpc', by rw [hrdx', h_rdx_v], ?_, ?_, by rw [hrax', h_rax_v],
      by rw [hrsp', h_rsp_v], by rw [hdf', h_df_v], hsaved_t, ?_⟩
    · dsimp only; rw [hrdi_st]; simp [hd0]
    · dsimp only; rw [hrsi_st]; simp [hd0]
    · dsimp only
      rw [sep_assoc, At_cons_word s0 [] dp _ hs0 (by simp), At_cons_word s0 [] sp _ hs0 (by simp)]
      ecancel
  · have hnz : (s.regs.r8.toBitVec - 1#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have h2 := congrArg BitVec.toNat heq
      have h3 : 1 ≤ s.regs.r8.toBitVec.toNat := by omega
      simp [BitVec.toNat_sub] at h2
      omega
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine .loop
      ⟨dp + 8, sp + 8, ds, ss, Eq (s0.At dp) ⋆ Eq (s0.At sp) ⋆ frame⟩
      ⟨hpc', by dsimp; omega, by dsimp; omega, ?_, by rw [hrdx', h_rdx_v], hrdi_st, hrsi_st,
       by rw [hrax', h_rax_v], by rw [hrsp', h_rsp_v],
       by rw [hdf', h_df_v], hsaved_t, by dsimp; omega, ?_⟩
      (by simp [hd0]) ?_
    · rw [hr8']
      change (s.regs.r8.toBitVec - 1#64).toNat * 8 = ds.length
      have h3 : 1 ≤ s.regs.r8.toBitVec.toNat := by omega
      have h4 := s.regs.r8.toBitVec.isLt
      simp [BitVec.toNat_sub]; omega
    · dsimp only; ecancel
    · rintro t_s ⟨hQ_pc, hQ_rdx, hQ_rdi, hQ_rsi, hQ_rax, hQ_rsp, hQ_df, hQ_saved, hQ_mem⟩
      dsimp only at hQ_pc hQ_rdx hQ_rdi hQ_rsi hQ_rax hQ_rsp hQ_df hQ_saved hQ_mem ⊢
      refine ⟨hQ_pc, hQ_rdx, ?_, ?_, hQ_rax, hQ_rsp, hQ_df, hQ_saved, ?_⟩
      · rw [hQ_rdi, ptr_step, List.length_append, hd0]
      · rw [hQ_rsi, ptr_step, List.length_append, hd0]
      · rw [sep_assoc, At_cons_word s0 ss dp _ hs0 (by omega), At_cons_word s0 ss sp _ hs0 (by omega)]
        ecancel

theorem copy_spec [WellFormedLayout copy]
    (dst_ptr src_ptr : BitVec 64) (dst src : List UInt8) (n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec copy (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At dst_ptr) ⋆ Eq (src.At src_ptr) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = dst_ptr ∧
        t.regs.rsi.toBitVec = src_ptr ∧
        t.regs.rdx.toNat = n ∧
        dst.length = n ∧ src.length = n)
      (fun t s =>
        SysV.Ret 0 (Eq (src.At dst_ptr) ⋆ Eq (src.At src_ptr) ⋆ R) ra t s ∧
        s.regs.rax.toNat = n) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨_, hdf, hmem⟩, h_rdi, h_rsi, h_rdx, h_dst_len, h_src_len⟩
  simp only [Owned.zero, emp_sep] at hmem
  let frame₀ : Mem 64 → Prop := RetCell ra t.regs.rsp.toBitVec ⋆ R
  have hmem₀ : t.dmem =⋆ Eq (dst.At dst_ptr) ⋆ Eq (src.At src_ptr) ⋆ frame₀ := by
    dsimp [frame₀]; ecancel
  have hn64 : n < 2 ^ 64 := h_rdx ▸ t.regs.rdx.toNat_lt
  let Q (st : MachineState) : Prop :=
    st.pc = copy.toExecutable.addrOf 24 ∧
    st.data.regs.rax.toNat = n ∧
    st.data.regs.rsp = t.regs.rsp ∧
    st.data.df = false ∧
    SysV.SavedRegs t st.data ∧
    (st.data.dmem =⋆ Eq (src.At dst_ptr) ⋆ Eq (src.At src_ptr) ⋆ frame₀)
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym => kstep 6; tactic =>
    rename_i v8a _ _ vdx _ v8 status
    have h8 : v8.toNat = n / 8 := by
      simp (config := { zetaDelta := true }) [Nat.shiftRight_eq_div_pow]
      rw [h_rdx, Nat.mod_eq_of_lt (by omega)]
    have hdx : vdx.toNat = n % 8 := by
      simp (config := { zetaDelta := true })
      rw [h_rdx]
      exact Nat.and_two_pow_sub_one_eq_mod n 3
    by_cases hk : n / 8 = 0
    · have hc : (v8 == BitVec.zero 64) = true := by
        simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h8, hk]; rfl
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ (fun _ h => h)
        (tail_phase t _ n dst_ptr src_ptr dst src frame₀ ?_ h_rdi h_rsi h_rdx rfl hdf
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (h_src_len.trans h_dst_len.symm) hmem₀)
      show vdx.toNat = dst.length
      omega
    · have hc : (v8 == BitVec.zero 64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [h8] at this
        exact hk this
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      obtain ⟨dA, dB, hd_eq, hdA, hdB⟩ : ∃ a b, dst = a ++ b ∧ a.length = 8 * (n / 8) ∧
          b.length = n % 8 :=
        ⟨dst.take (8 * (n / 8)), dst.drop (8 * (n / 8)), (List.take_append_drop _ _).symm,
          by simp; omega, by simp; omega⟩
      obtain ⟨sA, sB, hs_eq, hsA, hsB⟩ : ∃ a b, src = a ++ b ∧ a.length = 8 * (n / 8) ∧
          b.length = n % 8 :=
        ⟨src.take (8 * (n / 8)), src.drop (8 * (n / 8)), (List.take_append_drop _ _).symm,
          by simp; omega, by simp; omega⟩
      subst hd_eq hs_eq
      have hAA : sA.length = dA.length := by omega
      have hm : t.dmem =⋆ Eq (dA.At dst_ptr) ⋆ Eq (sA.At src_ptr) ⋆
          (Eq (dB.At (dst_ptr + BitVec.ofNat 64 dA.length)) ⋆
            Eq (sB.At (src_ptr + BitVec.ofNat 64 dA.length)) ⋆ frame₀) := by
        have h := hmem₀
        clear hmem₀ hmem
        rw [Mem.At_append_sep dA dB dst_ptr (by omega),
          Mem.At_append_sep sA sB src_ptr (by omega), hAA] at h
        refine cast (congrFun ?_ _) h
        ac_rfl
      refine eventually_trans _ _ _ _
        (word_phase t _ n (n % 8) dst_ptr src_ptr dA sA _ (by omega) (by omega) ?_ hdx
          h_rdi h_rsi h_rdx rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hAA hm) ?_
      · show v8.toNat * 8 = dA.length
        omega
      rintro ⟨s, pc⟩ ⟨hpc, hrdx, hrdi, hrsi, hrax, hrsp, hdf', hsaved, hm'⟩
      dsimp only at hpc hrdx hrdi hrsi hrax hrsp hdf' hsaved hm'
      subst hpc
      refine eventually_weaken _ _ _ _ ?_
        (tail_phase t s n _ _ dB sB (Eq (sA.At dst_ptr) ⋆ Eq (sA.At src_ptr) ⋆ frame₀)
          (by rw [hrdx, hdB]) hrdi hrsi hrax hrsp hdf' hsaved (by omega)
          (by refine cast (congrFun ?_ _) hm'; ac_rfl))
      rintro st ⟨hpc, hrax, hrsp, hdf', hsaved, hm'⟩
      refine ⟨hpc, hrax, hrsp, hdf', hsaved, ?_⟩
      rw [Mem.At_append_sep sA sB dst_ptr (by omega),
        Mem.At_append_sep sA sB src_ptr (by omega), hAA]
      refine cast (congrFun ?_ _) hm'
      ac_rfl
  · -- Epilogue: `done: ret`
    rintro ⟨s, pc⟩ ⟨hpc, h_rax, h_rsp, h_df, h_saved, h_m⟩
    dsimp only [Q] at hpc h_rax h_rsp h_df h_saved h_m
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Eq (src.At dst_ptr) ⋆ Eq (src.At src_ptr) ⋆ R) := by
      rw [h_rsp]; dsimp [frame₀] at h_m; ecancel
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, h_df, h_saved, ?_⟩, h_rax⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [h_rsp]
    · simp only [Owned.zero, emp_sep]
      rw [← h_rsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)

end SszAsm.Bytes
