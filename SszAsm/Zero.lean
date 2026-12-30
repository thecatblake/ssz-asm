import SszAsm.Bytes

/-!
# Zero fill

    void ssz_zero(uint8_t *out /* rdi */, size_t n /* rsi */);

Writes `n` zero bytes.  Merkleization uses it to pad the last node of packed data.

The loop and its proof follow `Kraken/X64/Examples/Memcpy.lean` (MIT licence, AeneasVerif).
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm.Zero

open SszAsm.Bytes (sep_cons)
open SszAsm (split8 At_cons_word)

/-- `ssz_zero`: write `rsi` zero bytes at `rdi`.
Whole 8-byte words first, then the remaining `rsi mod 8` bytes one at a time. -/
def zero : Program := ⸨prog|
ssz_zero:
  movq %rsi, %rcx
  shrq $3, %rcx
  andq $7, %rsi
  subq $0, %rcx
  jz ssz_zero_tail
ssz_zero_words:
  movq $0, (%rdi)
  addq $8, %rdi
  subq $1, %rcx
  jnz ssz_zero_words
ssz_zero_tail:
  subq $0, %rsi
  jz ssz_zero_done
ssz_zero_loop:
  movb $0, (%rdi)
  addq $1, %rdi
  subq $1, %rsi
  jnz ssz_zero_loop
ssz_zero_done:
  ret
⸩

/-- One iteration of the byte loop. -/
theorem byte_step [WellFormedLayout zero] (s : MachineData)
    (d0 : UInt8) (R_dst : Mem 64 → Prop)
    (h_dst : s.dmem =⋆ Eq ([d0].At s.regs.rdi.toBitVec) ⋆ R_dst) :
    Eventually (step1 zero.toExecutable)
      (fun st =>
        st.pc = (if s.regs.rsi.toBitVec - 1#64 == 0#64
          then zero.toExecutable.addrOf 19
          else zero.toExecutable.addrOf 14) ∧
        st.data.regs.rsp = s.regs.rsp ∧
        st.data.regs.rdi = s.regs.rdi + 1 ∧
        st.data.regs.rsi = s.regs.rsi - 1 ∧
        st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧
        st.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 1 0)
      ⟨s, zero.toExecutable.addrOf 14⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact h_dst
  case h_len => exact rfl
  kstep 3
  tactic =>
  rename_i v_rdi _ v_rsi _
  have h_rdi_eq : v_rdi = s.regs.rdi.toBitVec + 1#64 := by grind
  have h_rsi_eq : v_rsi = s.regs.rsi.toBitVec - 1#64 := by grind
  by_cases hzero : s.regs.rsi.toBitVec - 1#64 = 0#64
  · have hcond : (!(v_rsi == BitVec.zero 64)) = false := by
      simp [h_rsi_eq, hzero, BitVec.zero]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl,
      by simp [h_rdi_eq],
      by simp [h_rsi_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    simp (config := { zetaDelta := true })
  · have hcond : (!(v_rsi == BitVec.zero 64)) = true := by
      simp [h_rsi_eq, hzero, BitVec.zero]
    simp only [hcond, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl,
      by simp [h_rdi_eq],
      by simp [h_rsi_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    simp (config := { zetaDelta := true })

/-- One iteration of the word loop. -/
theorem word_step [WellFormedLayout zero] (s : MachineData)
    (d : List UInt8) (F : Mem 64 → Prop) (hd : d.length = 8)
    (h : s.dmem =⋆ Eq (d.At s.regs.rdi.toBitVec) ⋆ F) :
    Eventually (step1 zero.toExecutable)
      (fun st =>
        st.pc = (if s.regs.rcx.toBitVec - 1#64 == 0#64
          then zero.toExecutable.addrOf 11
          else zero.toExecutable.addrOf 6) ∧
        st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rsp = s.regs.rsp ∧
        st.data.regs.rdi = s.regs.rdi + 8 ∧
        st.data.regs.rcx = s.regs.rcx - 1 ∧
        st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧
        st.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 8 0)
      ⟨s, zero.toExecutable.addrOf 6⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => kmem h
  case h_len => exact hd
  kstep 3
  tactic =>
  rename_i v_rdi _ v_rcx _
  have h_rdi_eq : v_rdi = s.regs.rdi.toBitVec + 8#64 := by grind
  have h_rcx_eq : v_rcx = s.regs.rcx.toBitVec - 1#64 := by grind
  by_cases hzero : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hcond : (!(v_rcx == BitVec.zero 64)) = false := by
      simp [h_rcx_eq, hzero, BitVec.zero]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl,
      by simp [h_rdi_eq],
      by simp [h_rcx_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    simp (config := { zetaDelta := true })
  · have hcond : (!(v_rcx == BitVec.zero 64)) = true := by
      simp [h_rcx_eq, hzero, BitVec.zero]
    simp only [hcond, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨by simp [hzero], rfl, rfl,
      by simp [h_rdi_eq],
      by simp [h_rcx_eq],
      rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    congr 1
    simp (config := { zetaDelta := true })

structure LoopGhost where
  dstPtr : BitVec 64
  dst : List UInt8
  frame : Mem 64 → Prop

theorem toBytes8_zero : Int.toBytes 8 0 = List.replicate 8 (0 : UInt8) := by decide

/-- The byte loop: from `ssz_zero_tail` with `rsi` bytes left, to `ssz_zero_done`. -/
theorem tail_phase [WellFormedLayout zero] (t s : MachineData)
    (dp : BitVec 64) (dst : List UInt8) (frame₀ : Mem 64 → Prop)
    (h_rsi : s.regs.rsi.toNat = dst.length) (h_rdi : s.regs.rdi.toBitVec = dp)
    (h_rsp : s.regs.rsp = t.regs.rsp) (hdf : s.df = false)
    (h_saved₀ : SysV.SavedRegs t s)
    (hmem₀ : s.dmem =⋆ Eq (dst.At dp) ⋆ frame₀) :
    Eventually (step1 zero.toExecutable)
      (fun st =>
        st.pc = zero.toExecutable.addrOf 19 ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq ((List.replicate dst.length 0).At dp) ⋆ frame₀))
      ⟨s, zero.toExecutable.addrOf 11⟩ := by
  by_cases hn : dst.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero hn
    simp only [List.length_nil] at h_rsi
    sym => kstep 2; tactic =>
    rename_i v status
    have hv : v = 0 := by grind
    simp [hv]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, h_rsp, hdf, h_saved₀, hmem₀⟩
  · sym => kstep 2; tactic =>
    rename_i v status
    have hzf : (v == BitVec.zero 64) = false := by grind
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tailrec_loop
      (onLoop := fun (g : LoopGhost) st =>
        st.pc = zero.toExecutable.addrOf 14 ∧
        0 < g.dst.length ∧
        st.data.regs.rsi.toNat = g.dst.length ∧
        st.data.regs.rdi.toBitVec = g.dstPtr ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq (g.dst.At g.dstPtr) ⋆ g.frame))
      (onExit := fun (g : LoopGhost) st =>
        st.pc = zero.toExecutable.addrOf 19 ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq ((List.replicate g.dst.length 0).At g.dstPtr) ⋆ g.frame))
      (fun g' g => g'.dst.length < g.dst.length)
      (InvImage.wf (fun g : LoopGhost => g.dst.length) Nat.lt_wfRel.wf)
      ⟨dp, dst, frame₀⟩
      ⟨rfl, Nat.pos_of_ne_zero hn, by grind, h_rdi, h_rsp, hdf, h_saved₀, hmem₀⟩
      ?_ (fun _ h => h)
    rintro ⟨dp, dbs, frame⟩ ⟨s, pc⟩
      ⟨hpc, hv_pos, h_rsi_v, h_rdi_v, h_rsp_v, h_df_v, h_saved, h_m⟩
    dsimp only at hpc hv_pos h_rsi_v h_rdi_v h_rsp_v h_df_v h_saved h_m
    subst hpc
    cases dbs with
    | nil => simp at hv_pos
    | cons d0 ds =>
        simp only [List.length_cons] at h_rsi_v
        have h_lt64 : ds.length + 1 < 2 ^ 64 := h_rsi_v ▸ s.regs.rsi.toNat_lt
        rw [sep_cons d0 ds dp (by omega)] at h_m
        have h_m_dst : s.dmem =⋆ Eq ([d0].At s.regs.rdi.toBitVec) ⋆
            (Eq (ds.At (dp + 1#64)) ⋆ frame) := by
          rw [h_rdi_v]; ecancel
        refine eventually_weaken _ _ _ _ ?_ (byte_step s d0 _ h_m_dst)
        rintro st ⟨hpc', hrsp', hrdi', hrsi', hdf', hsaved', hdmem'⟩
        have hdmem_sep : st.data.dmem =⋆
            Eq ([(0 : UInt8)].At dp) ⋆ (Eq (ds.At (dp + 1#64)) ⋆ frame) := by
          have hs := Mem.storeInt_sep s.regs.rdi.toBitVec 1 [d0]
            (Eq (ds.At (dp + 1#64)) ⋆ frame)
            s.dmem ⟨h_m_dst, rfl⟩ 0
          rw [← hdmem'] at hs
          rw [h_rdi_v] at hs
          exact hs
        have hsaved_t : SysV.SavedRegs t st.data :=
          ⟨hsaved'.1.trans h_saved.1, hsaved'.2.1.trans h_saved.2.1,
           hsaved'.2.2.1.trans h_saved.2.2.1, hsaved'.2.2.2.1.trans h_saved.2.2.2.1,
           hsaved'.2.2.2.2.1.trans h_saved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans h_saved.2.2.2.2.2⟩
        by_cases hv1 : ds.length = 0
        · have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hv1
          subst hds_nil
          have hzero : (s.regs.rsi.toBitVec - 1#64 == 0#64) = true := by
            simp only [beq_iff_eq]
            apply BitVec.eq_of_toNat_eq
            have : s.regs.rsi.toBitVec.toNat = 1 := h_rsi_v
            simp [BitVec.toNat_sub, this]
          simp only [hzero, ↓reduceIte] at hpc'
          refine .break ⟨hpc', by rw [hrsp', h_rsp_v],
            by rw [hdf', h_df_v], hsaved_t, ?_⟩
          show st.data.dmem =⋆ Eq ([(0 : UInt8)].At dp) ⋆ frame
          rw [sep_cons 0 [] dp (by decide)]
          ecancel
        · have hnz : (s.regs.rsi.toBitVec - 1#64 == 0#64) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            have h1 : s.regs.rsi.toBitVec.toNat = ds.length + 1 := h_rsi_v
            have h2 := congrArg BitVec.toNat heq
            simp [BitVec.toNat_sub, h1] at h2
            omega
          simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc'
          refine .loop
            ⟨dp + 1#64, ds, Eq ([(0 : UInt8)].At dp) ⋆ frame⟩
            ⟨hpc', by dsimp; omega, ?_, ?_, by rw [hrsp', h_rsp_v],
             by rw [hdf', h_df_v], hsaved_t, ?_⟩
            (by dsimp; omega) ?_
          · rw [hrsi']
            change (s.regs.rsi.toBitVec - 1#64).toNat = ds.length
            have h1 : s.regs.rsi.toBitVec.toNat = ds.length + 1 := h_rsi_v
            simp [BitVec.toNat_sub, h1]; omega
          · change st.data.regs.rdi.toBitVec = dp + 1#64
            rw [hrdi', UInt64.toBitVec_add, h_rdi_v]; rfl
          · dsimp only; ecancel
          · rintro t_s ⟨hQ_pc, hQ_rsp, hQ_df, hQ_saved, hQ_mem⟩
            dsimp only at hQ_pc hQ_rsp hQ_df hQ_saved hQ_mem ⊢
            refine ⟨hQ_pc, hQ_rsp, hQ_df, hQ_saved, ?_⟩
            rw [List.length_cons, List.replicate_succ, sep_cons 0 _ dp (by simp; omega)]
            ecancel

theorem ptr_step (p : BitVec 64) (k : Nat) :
    p + 8 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (8 + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

/-- The word loop: from `ssz_zero_words` with `rcx` words left, to `ssz_zero_tail`. -/
theorem word_phase [WellFormedLayout zero] (t s : MachineData) (m : Nat)
    (dp : BitVec 64) (dst : List UInt8) (frame₀ : Mem 64 → Prop)
    (hpos : 0 < dst.length) (hbound : dst.length < 2 ^ 64)
    (h_rcx : s.regs.rcx.toNat * 8 = dst.length) (h_rsi : s.regs.rsi.toNat = m)
    (h_rdi : s.regs.rdi.toBitVec = dp)
    (h_rsp : s.regs.rsp = t.regs.rsp) (hdf : s.df = false)
    (h_saved₀ : SysV.SavedRegs t s)
    (hmem₀ : s.dmem =⋆ Eq (dst.At dp) ⋆ frame₀) :
    Eventually (step1 zero.toExecutable)
      (fun st =>
        st.pc = zero.toExecutable.addrOf 11 ∧
        st.data.regs.rsi.toNat = m ∧
        st.data.regs.rdi.toBitVec = dp + BitVec.ofNat 64 dst.length ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        (st.data.dmem =⋆ Eq ((List.replicate dst.length 0).At dp) ⋆ frame₀))
      ⟨s, zero.toExecutable.addrOf 6⟩ := by
  refine tailrec_loop
    (onLoop := fun (g : LoopGhost) st =>
      st.pc = zero.toExecutable.addrOf 6 ∧
      0 < g.dst.length ∧ g.dst.length < 2 ^ 64 ∧
      st.data.regs.rcx.toNat * 8 = g.dst.length ∧
      st.data.regs.rsi.toNat = m ∧
      st.data.regs.rdi.toBitVec = g.dstPtr ∧
      st.data.regs.rsp = t.regs.rsp ∧
      st.data.df = false ∧
      SysV.SavedRegs t st.data ∧
      (st.data.dmem =⋆ Eq (g.dst.At g.dstPtr) ⋆ g.frame))
    (onExit := fun (g : LoopGhost) st =>
      st.pc = zero.toExecutable.addrOf 11 ∧
      st.data.regs.rsi.toNat = m ∧
      st.data.regs.rdi.toBitVec = g.dstPtr + BitVec.ofNat 64 g.dst.length ∧
      st.data.regs.rsp = t.regs.rsp ∧
      st.data.df = false ∧
      SysV.SavedRegs t st.data ∧
      (st.data.dmem =⋆ Eq ((List.replicate g.dst.length 0).At g.dstPtr) ⋆ g.frame))
    (fun g' g => g'.dst.length < g.dst.length)
    (InvImage.wf (fun g : LoopGhost => g.dst.length) Nat.lt_wfRel.wf)
    ⟨dp, dst, frame₀⟩
    ⟨rfl, hpos, hbound, h_rcx, h_rsi, h_rdi, h_rsp, hdf, h_saved₀, hmem₀⟩
    ?_ (fun _ h => h)
  rintro ⟨dp, dbs, frame⟩ ⟨s, pc⟩
    ⟨hpc, hv_pos, hv_lt, h_rcx_v, h_rsi_v, h_rdi_v, h_rsp_v, h_df_v, h_saved, h_m⟩
  dsimp only at hpc hv_pos hv_lt h_rcx_v h_rsi_v h_rdi_v h_rsp_v h_df_v h_saved h_m
  subst hpc
  obtain ⟨d0, ds, rfl, hd0, hds⟩ := split8 dbs (n := dbs.length - 8) (by omega)
  simp only [List.length_append, hd0] at hv_pos hv_lt h_rcx_v hds
  rw [At_cons_word d0 ds dp _ hd0 (by omega)] at h_m
  have h_ws : s.dmem =⋆ Eq (d0.At s.regs.rdi.toBitVec) ⋆ (Eq (ds.At (dp + 8)) ⋆ frame) := by
    rw [h_rdi_v]; exact h_m
  refine eventually_weaken _ _ _ _ ?_ (word_step s d0 _ hd0 h_ws)
  rintro st ⟨hpc', hrsi', hrsp', hrdi', hrcx', hdf', hsaved', hdmem'⟩
  have g := Mem.storeInt_sep s.regs.rdi.toBitVec 8 d0 _ s.dmem ⟨h_ws, hd0⟩ 0
  rw [← hdmem', h_rdi_v, toBytes8_zero] at g
  have hsaved_t : SysV.SavedRegs t st.data :=
    ⟨hsaved'.1.trans h_saved.1, hsaved'.2.1.trans h_saved.2.1,
     hsaved'.2.2.1.trans h_saved.2.2.1, hsaved'.2.2.2.1.trans h_saved.2.2.2.1,
     hsaved'.2.2.2.2.1.trans h_saved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans h_saved.2.2.2.2.2⟩
  have h_rcxn : s.regs.rcx.toBitVec.toNat * 8 = 8 + ds.length := h_rcx_v
  have hrdi_st : st.data.regs.rdi.toBitVec = dp + 8 := by
    rw [hrdi', UInt64.toBitVec_add, h_rdi_v]; rfl
  by_cases hv1 : ds.length = 0
  · have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hv1
    subst hds_nil
    have hzero : (s.regs.rcx.toBitVec - 1#64 == 0#64) = true := by
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      have : s.regs.rcx.toBitVec.toNat = 1 := by
        simp only [List.length_nil] at h_rcxn; omega
      simp [BitVec.toNat_sub, this]
    simp only [hzero, ↓reduceIte] at hpc'
    refine .break ⟨hpc', by rw [hrsi', h_rsi_v], ?_,
      by rw [hrsp', h_rsp_v], by rw [hdf', h_df_v], hsaved_t, ?_⟩
    · dsimp only; rw [hrdi_st]; simp [hd0]
    · dsimp only
      rw [show (d0 ++ ([] : List UInt8)).length = 8 + 0 by simp [hd0], ← List.replicate_append_replicate,
        At_cons_word _ _ dp _ (by simp) (by simp)]
      exact g
  · have hnz : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have h2 := congrArg BitVec.toNat heq
      have h3 : 1 ≤ s.regs.rcx.toBitVec.toNat := by omega
      simp [BitVec.toNat_sub] at h2
      omega
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine .loop
      ⟨dp + 8, ds, Eq ((List.replicate 8 (0 : UInt8)).At dp) ⋆ frame⟩
      ⟨hpc', by dsimp; omega, by dsimp; omega, ?_, by rw [hrsi', h_rsi_v], hrdi_st,
       by rw [hrsp', h_rsp_v], by rw [hdf', h_df_v], hsaved_t, ?_⟩
      (by simp [hd0]) ?_
    · rw [hrcx']
      change (s.regs.rcx.toBitVec - 1#64).toNat * 8 = ds.length
      have h3 : 1 ≤ s.regs.rcx.toBitVec.toNat := by omega
      have h4 := s.regs.rcx.toBitVec.isLt
      simp [BitVec.toNat_sub]; omega
    · dsimp only
      refine cast (congrFun ?_ _) g
      ac_rfl
    · rintro t_s ⟨hQ_pc, hQ_rsi, hQ_rdi, hQ_rsp, hQ_df, hQ_saved, hQ_mem⟩
      dsimp only at hQ_pc hQ_rsi hQ_rdi hQ_rsp hQ_df hQ_saved hQ_mem ⊢
      refine ⟨hQ_pc, hQ_rsi, ?_, hQ_rsp, hQ_df, hQ_saved, ?_⟩
      · rw [hQ_rdi, ptr_step, List.length_append, hd0]
      · rw [show (d0 ++ ds).length = 8 + ds.length by simp [hd0], ← List.replicate_append_replicate,
          At_cons_word _ _ dp _ (by simp) (by simp; omega)]
        refine cast (congrFun ?_ _) hQ_mem
        ac_rfl

/-- `ssz_zero` writes `n` zero bytes. -/
theorem zero_spec [WellFormedLayout zero]
    (dst_ptr : BitVec 64) (dst : List UInt8) (n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec zero (some "ssz_zero") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At dst_ptr) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = dst_ptr ∧
        t.regs.rsi.toNat = n ∧
        dst.length = n)
      (fun t s =>
        SysV.Ret 0 (Eq ((List.replicate n 0).At dst_ptr) ⋆ R) ra t s) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨_, hdf, hmem⟩, h_rdi, h_rsi, h_dst_len⟩
  simp only [Owned.zero, emp_sep] at hmem
  let frame₀ : Mem 64 → Prop := RetCell ra t.regs.rsp.toBitVec ⋆ R
  have hmem₀ : t.dmem =⋆ Eq (dst.At dst_ptr) ⋆ frame₀ := by
    dsimp [frame₀]; ecancel
  have hn64 : n < 2 ^ 64 := h_rsi ▸ t.regs.rsi.toNat_lt
  let Q (st : MachineState) : Prop :=
    st.pc = zero.toExecutable.addrOf 19 ∧
    st.data.regs.rsp = t.regs.rsp ∧
    st.data.df = false ∧
    SysV.SavedRegs t st.data ∧
    (st.data.dmem =⋆ Eq ((List.replicate dst.length 0).At dst_ptr) ⋆ frame₀)
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym => kstep 5; tactic =>
    rename_i vca _ _ vsi _ vc status
    have h8 : vc.toNat = n / 8 := by
      simp (config := { zetaDelta := true }) [Nat.shiftRight_eq_div_pow]
      rw [h_rsi, Nat.mod_eq_of_lt (by omega)]
    have hsi : vsi.toNat = n % 8 := by
      simp (config := { zetaDelta := true })
      rw [h_rsi]
      exact Nat.and_two_pow_sub_one_eq_mod n 3
    by_cases hk : n / 8 = 0
    · have hc : (vc == BitVec.zero 64) = true := by
        simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h8, hk]; rfl
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ (fun _ h => h)
        (tail_phase t _ dst_ptr dst frame₀ ?_ h_rdi rfl hdf
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hmem₀)
      show vsi.toNat = dst.length
      omega
    · have hc : (vc == BitVec.zero 64) = false := by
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
      subst hd_eq
      have hm : t.dmem =⋆ Eq (dA.At dst_ptr) ⋆
          (Eq (dB.At (dst_ptr + BitVec.ofNat 64 dA.length)) ⋆ frame₀) := by
        have h := hmem₀
        rw [Mem.At_append_sep dA dB dst_ptr (by omega), sep_assoc] at h
        exact h
      refine eventually_trans _ _ _ _
        (word_phase t _ (n % 8) dst_ptr dA _ (by omega) (by omega) ?_ hsi
          h_rdi rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hm) ?_
      · show vc.toNat * 8 = dA.length
        omega
      rintro ⟨s, pc⟩ ⟨hpc, hrsi, hrdi, hrsp, hdf', hsaved, hm'⟩
      dsimp only at hpc hrsi hrdi hrsp hdf' hsaved hm'
      subst hpc
      refine eventually_weaken _ _ _ _ ?_
        (tail_phase t s _ dB (Eq ((List.replicate dA.length 0).At dst_ptr) ⋆ frame₀)
          (by rw [hrsi, hdB]) hrdi hrsp hdf' hsaved
          (by refine cast (congrFun ?_ _) hm'; ac_rfl))
      rintro st ⟨hpc, hrsp, hdf', hsaved, hm'⟩
      refine ⟨hpc, hrsp, hdf', hsaved, ?_⟩
      rw [List.length_append, ← List.replicate_append_replicate,
        Mem.At_append_sep _ _ dst_ptr (by simp; omega), List.length_replicate]
      refine cast (congrFun ?_ _) hm'
      ac_rfl
  · rintro ⟨s, pc⟩ ⟨hpc, h_rsp, h_df, h_saved, h_m⟩
    dsimp only [Q] at hpc h_rsp h_df h_saved h_m
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Eq ((List.replicate n 0).At dst_ptr) ⋆ R) := by
      rw [h_rsp, ← h_dst_len]; dsimp [frame₀] at h_m; ecancel
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, h_df, h_saved, ?_⟩⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [h_rsp]
    · simp only [Owned.zero, emp_sep]
      rw [← h_rsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)

end SszAsm.Zero
