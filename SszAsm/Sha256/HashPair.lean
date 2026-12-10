module

import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV
public import SszAsm.Sha256.Block
public import SszAsm.Sha256.Digest

/-!
# `ssz_hash_pair` computes SHA-256 of its 64-byte input

The main theorem is `SszAsm.HashPair.spec`: called under the System V convention with `%rdi`
pointing at 32 writable bytes and `%rsi` at a 64-byte message, the routine returns with the
SHA-256 digest of the message (`SszAsm.Sha256.sha256`, the FIPS 180-4 transcription) at `(%rdi)`,
the message and the rest of memory unchanged, and the callee-saved registers preserved.

Two things are assumed rather than proved, both in the precondition:

* the three regions (output, message, constant table) are disjoint, as the separating
  conjunction says;
* the constant table is readable as data at its label. Kraken keeps code and data memory apart,
  so this is the loader's obligation. `progWords_eq` checks that the table assumed here is, word
  for word, the `.long` directives of the assembly text.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open SszAsm SszAsm.Sha256 SszAsm.Lanes

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

@[expose] public section

namespace SszAsm.HashPair

/-- The constant table at the end of the routine, as 32-bit words: the round constants, the
byte-swap mask, the initial hash value in the two register layouts, and the padding block. -/
def tableWords : List Word :=
  K ++ [0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f,
        H0.f, H0.e, H0.b, H0.a, H0.h, H0.g, H0.d, H0.c, 0x00000080] ++
    List.replicate 14 0 ++ [0x00020000]

/-- The table as bytes in memory (little-endian words). -/
def table : List UInt8 :=
  tableWords.flatMap fun w => [⟨w.lane 8 0⟩, ⟨w.lane 8 1⟩, ⟨w.lane 8 2⟩, ⟨w.lane 8 3⟩]

/-- The `.long` directives of the assembly text, in order. -/
def progWords : List Word :=
  prog.filterMap fun
    | .word 4 (.int64 v) => some (v.toBitVec.setWidth 32)
    | _ => none

/-- The table the theorem assumes in memory is the one the assembly text defines. -/
theorem progWords_eq : progWords = tableWords := by decide

theorem table_K : ∀ g, g < 16 → load16 table (16 * g) = w4 K (4 * g) := by
  apply forall_lt_16
  decide

theorem table_mask : load16 table 256 = bswapMask := by decide
theorem table_iv1 : load16 table 272 = packABEF H0 := by decide
theorem table_iv2 : load16 table 288 = packCDGH H0 := by decide
theorem table_pad : msgWords (load16 table 304) (load16 table 320) (load16 table 336)
    (load16 table 352) = blockWords padBlock := by decide

theorem table_length : table.length = 368 := by decide

theorem loads16_of_At (bs : List UInt8) (a : BitVec 64) (off : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (h : m =⋆ Eq (bs.At a) ⋆ R) (hoff : off + 16 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    Loads16 m (a + BitVec.ofNat 64 off) (load16 bs off) := by
  have e : bs = bs.take off ++ ((bs.drop off).take 16 ++ (bs.drop off).drop 16) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [e, Mem.At_append_sep _ _ _ (by simp; omega), Mem.At_append_sep _ _ _ (by simp; omega)] at h
  have hl : (bs.take off).length = off := by simp; omega
  rw [hl] at h
  refine ⟨_, Mem.loadInt_sep ((bs.drop off).take 16) _ 16
    (Eq ((bs.take off).At a) ⋆ (Eq (((bs.drop off).drop 16).At
      (a + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take 16).length)) ⋆ R)) m ?_
    (by simp; omega) (by decide), rfl⟩
  ecancel

variable [WellFormedLayout prog]

abbrev lbl (l : String) : Int64 := @Labels.label! prog.toExecutable.labels l

private theorem lbl_entry : lbl "ssz_hash_pair" = prog.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem lbl_table : lbl "Lssz_sha256_k" = prog.toExecutable.addrOf 172 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

omit [WellFormedLayout prog] in
private theorem lea_addr (X Y : Int64) :
    (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
      Y.toBitVec := by
  grind

/-- The prologue: point `%rax` at the table, load the mask and the initial hash value, and set
the block counter. -/
theorem prologue (s : MachineData) (ka : BitVec 64)
    (hka : (prog.toExecutable.addrOf 172).toBitVec = ka)
    (h8 : Loads16 s.dmem (ka + 256#64) bswapMask)
    (h1 : Loads16 s.dmem (ka + 272#64) (packABEF H0))
    (h2 : Loads16 s.dmem (ka + 288#64) (packCDGH H0)) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 6 ∧
        st.data.regs = { s.regs with rax := .ofBitVec ka, rcx := 2 } ∧
        st.data.dmem = s.dmem ∧ st.data.df = s.df ∧
        (view st.data).x1 = packABEF H0 ∧ (view st.data).x2 = packCDGH H0 ∧
        (view st.data).x8 = bswapMask)
      ⟨s, prog.toExecutable.addrOf 0⟩ := by
  sym => kstep 1; tactic =>
  simp (config := { zetaDelta := true }) only [lea_addr, hka]
  sym => kstep 1; tactic =>
  refine all_loadAvx_of h8 (by simp) ?_
  sym => kstep 1; tactic =>
  refine all_loadAvx_of h1 (by simp) ?_
  sym => kstep 1; tactic =>
  refine all_loadAvx_of h2 (by simp) ?_
  sym => kstep 1; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  all_goals simp [view]

/-- The end of the first pass: point `%rsi` at the padding block and go round again. -/
theorem tail1 (s : MachineData) (hrcx : s.regs.rcx = 2) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 6 ∧
        st.data.regs = { s.regs with rsi := .ofBitVec (s.regs.rax.toBitVec + 304#64), rcx := 1 } ∧
        st.data.dmem = s.dmem ∧ st.data.df = s.df ∧ view st.data = view s)
      ⟨s, prog.toExecutable.addrOf 159⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrcx
  subst hrcx
  sym => kstep 3; tactic =>
  rename_i v st
  have hv : v = 1#64 := by simp (config := { zetaDelta := true }) [v]
  have hc : (!v == BitVec.zero 64) = true := by rw [hv]; decide
  simp only [hc, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp only [hv]
  rfl

/-- The end of the second pass, and the epilogue up to the stores: the digest is in `%xmm1` and
`%xmm2`, in memory order. -/
theorem tail2 (s : MachineData) (hrcx : s.regs.rcx = 1) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 169 ∧
        st.data.regs = { s.regs with rsi := .ofBitVec (s.regs.rax.toBitVec + 304#64), rcx := 0 } ∧
        st.data.dmem = s.dmem ∧ st.data.df = s.df ∧
        lo st.data.zmms.zmm1 = (epilogueFn (view s).x1 (view s).x2 (view s).x8).1 ∧
        lo st.data.zmms.zmm2 = (epilogueFn (view s).x1 (view s).x2 (view s).x8).2)
      ⟨s, prog.toExecutable.addrOf 159⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrcx
  subst hrcx
  sym => kstep 3; tactic =>
  rename_i v st
  have hv : v = 0#64 := by simp (config := { zetaDelta := true }) [v]
  have hc : (!v == BitVec.zero 64) = false := by rw [hv]; decide
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 7; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [hv]
    rfl
  all_goals
    simp (config := { zetaDelta := true }) only [view, lo, epilogueFn, BitVec.ofNat_toNat,
      Nat.shiftRight_zero, BitVec.setWidth_eq, setWidth_replaceLow, setWidth_replaceLow',
      ofNat_toNat_zmm]

/-- `ssz_hash_pair(out, in)` writes `sha256 in[0..64]` to `out[0..32]`. -/
theorem spec (out inp : BitVec 64) (msg : List UInt8) (hmsg : msg.length = 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    prog.toExecutable.ProcSpec (lbl "ssz_hash_pair") ra
      (fun t => SysV.Call 0 (Owned 32 out ⋆ (Eq (msg.At inp) ⋆
          (Eq (table.At (lbl "Lssz_sha256_k").toBitVec) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp)
      (fun t s => SysV.Ret 0 (Eq ((sha256 msg).At out) ⋆ (Eq (msg.At inp) ⋆
          (Eq (table.At (lbl "Lssz_sha256_k").toBitVec) ⋆ R))) ra t s) := by
  rw [lbl_entry, lbl_table]
  rintro t ⟨⟨-, hdf, hmem⟩, hout, hinp⟩
  simp only [Owned.zero, emp_sep] at hmem
  generalize hF : RetCell ra t.regs.rsp.toBitVec = F at hmem
  generalize hka : (prog.toExecutable.addrOf 172).toBitVec = ka at hmem ⊢
  have hM : t.dmem =⋆ Eq (msg.At inp) ⋆ (F ⋆ (Owned 32 out ⋆ (Eq (table.At ka) ⋆ R))) := by ecancel
  have hTb : t.dmem =⋆ Eq (table.At ka) ⋆ (F ⋆ (Owned 32 out ⋆ (Eq (msg.At inp) ⋆ R))) := by ecancel
  have ld := fun off (h : off + 16 ≤ 64) =>
    loads16_of_At msg inp off _ _ hM (hmsg ▸ h) (by rw [hmsg]; decide)
  have lt := fun off (h : off + 16 ≤ 368) =>
    loads16_of_At table ka off _ _ hTb (table_length ▸ h) (by rw [table_length]; decide)
  -- The prologue.
  refine eventually_trans _ _ _ _ (prologue t ka hka (table_mask ▸ lt 256 (by omega))
    (table_iv1 ▸ lt 272 (by omega)) (table_iv2 ▸ lt 288 (by omega))) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hr, hm, hd, h1, h2, h8⟩
  simp only at hpc hr hm hd h1 h2 h8
  subst hpc
  -- The first block: the message.
  refine eventually_trans _ _ _ _ (block d H0 (load16 msg 0) (load16 msg 16) (load16 msg 32)
    (load16 msg 48) ?_ ?_ ?_ ?_ ?_ h1 h2 h8) ?_
  · rw [hm, hr]; simpa [hinp] using ld 0 (by omega)
  · rw [hm, hr]; simpa [hinp] using ld 16 (by omega)
  · rw [hm, hr]; simpa [hinp] using ld 32 (by omega)
  · rw [hm, hr]; simpa [hinp] using ld 48 (by omega)
  · intro g hg
    rw [hm, hr, ← table_K g hg]
    exact lt (16 * g) (by omega)
  rintro ⟨d2, pc⟩ ⟨hpc, hr2, hm2, hd2, g1, g2, g8⟩
  simp only at hpc hr2 hm2 hd2 g1 g2 g8
  subst hpc
  refine eventually_trans _ _ _ _ (tail1 d2 (by rw [hr2, hr])) ?_
  rintro ⟨d3, pc⟩ ⟨hpc, hr3, hm3, hd3, hv3⟩
  simp only at hpc hr3 hm3 hd3 hv3
  subst hpc
  -- The second block: the padding.
  refine eventually_trans _ _ _ _ (block d3 _ (load16 table 304) (load16 table 320)
    (load16 table 336) (load16 table 352) ?_ ?_ ?_ ?_ ?_ (hv3 ▸ g1) (hv3 ▸ g2) (hv3 ▸ g8)) ?_
  · rw [hm3, hm2, hm, hr3, hr2, hr]; exact lt 304 (by omega)
  · rw [hm3, hm2, hm, hr3, hr2, hr]; simpa [BitVec.add_assoc] using lt 320 (by omega)
  · rw [hm3, hm2, hm, hr3, hr2, hr]; simpa [BitVec.add_assoc] using lt 336 (by omega)
  · rw [hm3, hm2, hm, hr3, hr2, hr]; simpa [BitVec.add_assoc] using lt 352 (by omega)
  · intro g hg
    rw [hm3, hm2, hm, hr3, hr2, hr, ← table_K g hg]
    exact lt (16 * g) (by omega)
  rintro ⟨d4, pc⟩ ⟨hpc, hr4, hm4, hd4, k1, k2, k8⟩
  simp only at hpc hr4 hm4 hd4 k1 k2 k8
  subst hpc
  refine eventually_trans _ _ _ _ (tail2 d4 (by rw [hr4, hr3])) ?_
  rintro ⟨d5, pc⟩ ⟨hpc, hr5, hm5, hd5, z1, z2⟩
  simp only at hpc hr5 hm5 hd5 z1 z2
  subst hpc
  rw [k1, k2, k8, table_pad, msgWords_load16 msg hmsg] at z1 z2
  -- The stores and the return.
  obtain ⟨regs5, zmms5, status5, df5, dmem5⟩ := d5
  simp only [hr4, hr3, hr2, hr] at hr5
  simp only [hm4, hm3, hm2, hm] at hm5
  simp only [hd4, hd3, hd2, hd, hdf] at hd5
  simp only at z1 z2
  subst hr5 hm5 hd5
  rw [show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 _ _ (by omega)] at hmem
  have h : t.dmem =⋆ Owned 16 out ⋆ (Owned 16 (out + BitVec.ofNat 64 16) ⋆
      (F ⋆ (Eq (msg.At inp) ⋆ (Eq (table.At ka) ⋆ R)))) := by ecancel
  obtain ⟨b0, hb0, h⟩ := Owned.elim h
  have h : t.dmem =⋆ Owned 16 (out + BitVec.ofNat 64 16) ⋆ (Eq (b0.At out) ⋆
      (F ⋆ (Eq (msg.At inp) ⋆ (Eq (table.At ka) ⋆ R)))) := by ecancel
  obtain ⟨b1, hb1, h⟩ := Owned.elim h
  have h0 : t.dmem =⋆ Eq (b0.At out) ⋆ (Eq (b1.At (out + BitVec.ofNat 64 16)) ⋆
      (F ⋆ (Eq (msg.At inp) ⋆ (Eq (table.At ka) ⋆ R)))) := by ecancel
  have st1 : ∀ V1 : BitVec 128, Mem.storeInt t.dmem out 16 V1.toInt =⋆
      Eq (b1.At (out + BitVec.ofNat 64 16)) ⋆ (Eq ((Int.toBytes 16 V1.toInt).At out) ⋆
      (F ⋆ (Eq (msg.At inp) ⋆ (Eq (table.At ka) ⋆ R)))) := by
    intro V1
    have := Mem.storeInt_sep out 16 b0 _ _ ⟨h0, hb0⟩ V1.toInt
    rw [sep_comm_l] at this
    exact this
  have st2 : ∀ V1 V2 : BitVec 128,
      (Mem.storeInt t.dmem out 16 V1.toInt).storeInt (out + BitVec.ofNat 64 16) 16 V2.toInt =⋆
      F ⋆ (Eq ((Int.toBytes 16 V1.toInt).At out) ⋆
      (Eq ((Int.toBytes 16 V2.toInt).At (out + BitVec.ofNat 64 16)) ⋆
      (Eq (msg.At inp) ⋆ (Eq (table.At ka) ⋆ R)))) := by
    intro V1 V2
    have := Mem.storeInt_sep (out + BitVec.ofNat 64 16) 16 b1 _ _ ⟨st1 V1, hb1⟩ V2.toInt
    have e : ∀ a b f r : Mem 64 → Prop, (b ⋆ (a ⋆ (f ⋆ r))) = (f ⋆ (a ⋆ (b ⋆ r))) := by
      intros; ac_rfl
    rw [e] at this
    exact this
  sym => kstep 1; tactic =>
  refine all_storeAvx_of b0 _ h0 hb0 (by simp [hout]) ?_
  sym => kstep 1; tactic =>
  refine all_storeAvx_of b1 _ (st1 _) hb1 (by simp [hout]) ?_
  subst hF
  sym =>
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact st2 _ _
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · have e1 := (ofNat_toNat_zmm zmms5.zmm1).trans z1
    have e2 := (ofNat_toNat_zmm zmms5.zmm2).trans z2
    have fin := st2 (epilogueFn (packABEF (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) (packCDGH (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) bswapMask).1 (epilogueFn (packABEF (compress (compress H0
        (blockWords msg)) (blockWords padBlock))) (packCDGH (compress (compress H0
        (blockWords msg)) (blockWords padBlock))) bswapMask).2
    have happ := Mem.At_append_sep
      (Int.toBytes 16 (epilogueFn (packABEF (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) (packCDGH (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) bswapMask).1.toInt)
      (Int.toBytes 16 (epilogueFn (packABEF (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) (packCDGH (compress (compress H0 (blockWords msg))
        (blockWords padBlock))) bswapMask).2.toInt) out (by simp [Int.toBytes_length])
    rw [digest_bytes, ← sha256_64 msg hmsg, Int.toBytes_length] at happ
    simp (config := { zetaDelta := true }) only [Owned.zero, emp_sep, e1, e2]
    rw [happ, sep_assoc]
    exact Owned.intro fin (Int.toBytes_length 8 ra.toBitVec.toInt)

end SszAsm.HashPair
