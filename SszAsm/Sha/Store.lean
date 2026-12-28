import SszAsm.Sha.Load

/-!
# Writing the digest and returning
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm.Sha

/-- Sixteen bytes in front of other bytes occupy the first sixteen addresses. -/
theorem At_cons16 (w rest : List UInt8) (a : BitVec 64) (X : Mem 64 → Prop)
    (hw : w.length = 16) (hr : rest.length + 16 ≤ 2 ^ 64) :
    Eq ((w ++ rest).At a) ⋆ X = Eq (w.At a) ⋆ (Eq (rest.At (a + 16)) ⋆ X) := by
  rw [Mem.At_append_sep w rest a (by omega), hw, sep_assoc]
  rfl

theorem split16 (l : List UInt8) {n : Nat} (h : l.length = 16 + n) :
    ∃ w rest, l = w ++ rest ∧ w.length = 16 ∧ rest.length = n :=
  ⟨l.take 16, l.drop 16, (List.take_append_drop 16 l).symm, by simp; omega, by simp; omega⟩

/-- Writes the eight words of the hash value big-endian to `rdi`, and returns. -/
def storeRet : Program := ⸨prog|
  movdqa %xmm2, %xmm7
  punpckhqdq %xmm1, %xmm7
  pshufb %xmm11, %xmm7
  movdqu %xmm7, (%rdi)
  punpcklqdq %xmm1, %xmm2
  pshufb %xmm11, %xmm2
  movdqu %xmm2, 16(%rdi)
  ret
⸩

set_option maxHeartbeats 1000000 in
theorem storeRet_spec [WellFormedLayout storeRet] (out : BitVec 64) (dst : List UInt8)
    (A C Rv : BitVec 128) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec storeRet none ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ R) ra t ∧ t.regs.rdi.toBitVec = out ∧ dst.length = 32 ∧
        t.zmms.get (.xmm .mm1) = A ∧ t.zmms.get (.xmm .mm2) = C ∧ t.zmms.get (.xmm .mm11) = Rv)
      (fun t s =>
        SysV.Ret 0 (Eq ((Int.toBytes 16
            ((BitVec.unpack (w := .W128) .W64 true C A (by decide)).shuffleBytes
              (w := .W128) Rv).toInt ++
          Int.toBytes 16
            ((BitVec.unpack (w := .W128) .W64 false C A (by decide)).shuffleBytes
              (w := .W128) Rv).toInt).At out) ⋆ R) ra t s) := by
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hdst, hA, hC, hRv⟩
  simp only [Owned.zero, emp_sep] at hmem
  obtain ⟨d0, d1, rfl, hd0, hd1⟩ := split16 dst (n := 16) hdst
  have g0 := rot2 hmem
  rw [At_cons16 _ _ _ _ hd0 (by omega)] at g0
  have l0 := Mem.loadInt_sep d0 out 16 _ _ g0 hd0 (by decide)
  have g1 := fun v => rot2 (Mem.storeInt_sep out 16 d0 _ t.dmem ⟨g0, hd0⟩ v)
  have l1 := fun v => Mem.loadInt_sep d1 (out + 16) 16 _ _ (g1 v) hd1 (by decide)
  have g2 := fun v w => Mem.storeInt_sep (out + 16) 16 d1 _ _ ⟨g1 v, hd1⟩ w
  change Eventually (step1 (Kraken.Layout.apply storeRet _)) _
    ⟨t, (Kraken.Layout.apply storeRet _).startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrdi]
  refine Effects.All_storeAvx (fun h => by cases h) l0 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrdi]
  refine Effects.All_storeAvx (fun h => by cases h) (l1 _) ?_
  simp only [Kraken.Effects.All]
  rw [hA, hC, hRv]
  have gfin := fun v w => rot2 (g2 v w)
  have gout : ∀ v w, (Mem.storeInt (Mem.storeInt t.dmem out 16 v) (out + 16) 16 w) =⋆
      RetCell ra t.regs.rsp.toBitVec ⋆
        (Eq ((Int.toBytes 16 v ++ Int.toBytes 16 w).At out) ⋆ R) := by
    intro v w
    have h := gfin v w
    rw [← At_cons16 _ _ _ _ (Int.toBytes_length _ _) (by rw [Int.toBytes_length]; omega)] at h
    exact rot2 h
  sym =>
  kstep
  case h_mem => tactic => knorm; exact rot3 (g2 _ _)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp only [Owned.zero, emp_sep]
    exact Owned.intro (gout _ _) (Int.toBytes_length _ _)

end SszAsm.Sha
