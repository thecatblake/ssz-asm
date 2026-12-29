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

/-- `ssz_zero`: write `rsi` zero bytes at `rdi`. -/
def zero : Program := ⸨prog|
ssz_zero:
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

/-- One iteration of the loop. -/
theorem zero_step [WellFormedLayout zero] (s : MachineData)
    (d0 : UInt8) (R_dst : Mem 64 → Prop)
    (h_dst : s.dmem =⋆ Eq ([d0].At s.regs.rdi.toBitVec) ⋆ R_dst) :
    Eventually (step1 zero.toExecutable)
      (fun st =>
        st.pc = (if s.regs.rsi.toBitVec - 1#64 == 0#64
          then zero.toExecutable.addrOf 8
          else zero.toExecutable.addrOf 3) ∧
        st.data.regs.rsp = s.regs.rsp ∧
        st.data.regs.rdi = s.regs.rdi + 1 ∧
        st.data.regs.rsi = s.regs.rsi - 1 ∧
        st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧
        st.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 1 0)
      ⟨s, zero.toExecutable.addrOf 3⟩ := by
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

structure LoopGhost where
  dstPtr : BitVec 64
  dst : List UInt8
  frame : Mem 64 → Prop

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
  let Q (g : LoopGhost) (st : MachineState) : Prop :=
    st.pc = zero.toExecutable.addrOf 8 ∧
    st.data.regs.rsp = t.regs.rsp ∧
    st.data.df = false ∧
    SysV.SavedRegs t st.data ∧
    (st.data.dmem =⋆ Eq ((List.replicate g.dst.length 0).At g.dstPtr) ⋆ g.frame)
  refine eventually_trans _ (Q ⟨dst_ptr, dst, frame₀⟩) _ _ ?_ ?_
  · by_cases hn : n = 0
    · subst hn
      obtain rfl := List.eq_nil_of_length_eq_zero h_dst_len
      sym => kstep 2; tactic =>
      rename_i v status
      have hv : v = 0 := by grind
      simp [hv]
      sym => kstep 0; tactic =>
      exact .done _ ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem₀⟩
    · sym => kstep 2; tactic =>
      rename_i v status
      have hzf : (v == BitVec.zero 64) = false := by grind
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine tailrec_loop
        (onLoop := fun (g : LoopGhost) st =>
          st.pc = zero.toExecutable.addrOf 3 ∧
          0 < g.dst.length ∧
          st.data.regs.rsi.toNat = g.dst.length ∧
          st.data.regs.rdi.toBitVec = g.dstPtr ∧
          st.data.regs.rsp = t.regs.rsp ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          (st.data.dmem =⋆ Eq (g.dst.At g.dstPtr) ⋆ g.frame))
        (onExit := Q)
        (fun g' g => g'.dst.length < g.dst.length)
        (InvImage.wf (fun g : LoopGhost => g.dst.length) Nat.lt_wfRel.wf)
        ⟨dst_ptr, dst, frame₀⟩
        ⟨rfl, by rw [h_dst_len]; exact Nat.pos_of_ne_zero hn,
          by grind, h_rdi, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem₀⟩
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
          refine eventually_weaken _ _ _ _ ?_ (zero_step s d0 _ h_m_dst)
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
              dsimp only [Q] at hQ_pc hQ_rsp hQ_df hQ_saved hQ_mem ⊢
              refine ⟨hQ_pc, hQ_rsp, hQ_df, hQ_saved, ?_⟩
              rw [List.length_cons, List.replicate_succ, sep_cons 0 _ dp (by simp; omega)]
              ecancel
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
