import SszAsm.Sha.Xmm

/-!
# Four SHA-256 rounds in machine code

`quad c0 c1` runs four rounds with the round constants `c0`, `c1` (two per quadword) and
advances the message schedule by four words.  Its effect on the six registers that hold the
hash state and the schedule is the pure function `quadV`.

Register use: `xmm1` = (f, e, b, a), `xmm2` = (h, g, d, c), `xmm3`..`xmm6` = sixteen schedule
words, `xmm0` and `xmm7` scratch, `rax` scratch.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser

namespace SszAsm.Sha

def quad (c0 c1 : Int64) : Program := ⸨prog|
  movabsq $❰c0❱, %rax
  movq %rax, %xmm0
  movabsq $❰c1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm0
  paddd %xmm3, %xmm0
  sha256rnds2 %xmm0, %xmm1, %xmm2
  pshufd $0x0E, %xmm0, %xmm0
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm3
  movdqa %xmm6, %xmm7
  palignr $4, %xmm5, %xmm7
  paddd %xmm7, %xmm3
  sha256msg2 %xmm6, %xmm3
  movdqa %xmm3, %xmm7
  movdqa %xmm4, %xmm3
  movdqa %xmm5, %xmm4
  movdqa %xmm6, %xmm5
  movdqa %xmm7, %xmm6
⸩

/-- Unfolds one fetched SSE instruction, keeping one value per xmm register. -/
macro "avx" : tactic => `(tactic|
  simp only [AvxOperation.interp, AvxRegOrMem.interp, RegOrMem.interp, Reg.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Reg64s.get, Reg64s.get64,
    Kraken.Effects.All, ConstExpr.interp!, get_setLegacy, reduceCtorEq, ↓reduceIte])

/-- The registers one block of SHA-256 computes with. -/
structure V where
  (abef cdgh m0 m1 m2 m3 : BitVec 128)

/-- Every register the hash procedure tracks: the block registers, the two byte-shuffle masks
(`xmm8`, `xmm11`) and the saved hash value (`xmm9`, `xmm10`). -/
structure X where
  v : V
  (mask sa sc rev : BitVec 128)

/-- The view of a machine state the SHA-256 code computes with. -/
def view (s : MachineData) : X :=
  ⟨⟨s.zmms.get (.xmm .mm1), s.zmms.get (.xmm .mm2), s.zmms.get (.xmm .mm3),
    s.zmms.get (.xmm .mm4), s.zmms.get (.xmm .mm5), s.zmms.get (.xmm .mm6)⟩,
   s.zmms.get (.xmm .mm8), s.zmms.get (.xmm .mm9), s.zmms.get (.xmm .mm10),
   s.zmms.get (.xmm .mm11)⟩

/-- What the register-only SHA-256 code leaves alone: memory, the direction flag, and every
general register but `rax`. -/
structure Keep (s s' : MachineData) : Prop where
  dmem : s'.dmem = s.dmem
  df : s'.df = s.df
  regs : s'.regs = { s.regs with rax := s'.regs.rax }

theorem Keep.refl (s : MachineData) : Keep s s := ⟨rfl, rfl, rfl⟩

theorem Keep.trans {s s' s'' : MachineData} (h : Keep s s') (h' : Keep s' s'') : Keep s s'' :=
  ⟨h'.dmem.trans h.dmem, h'.df.trans h.df, by rw [h'.regs, h.regs]⟩

/-- Two round constants per quadword, as `quad` builds them. -/
def kvec (c0 c1 : Int64) : BitVec 128 := c1.toBitVec ++ c0.toBitVec

theorem unpack_consts (c0 c1 : Int64) (h) :
    BitVec.unpack LaneWidth.W64 false
      (BitVec.setWidth 128 (BitVec.ofNat 64 (BitVec.ofNat 64 c0.toBitVec.toNat).toNat))
      (BitVec.setWidth 128 (BitVec.ofNat 64 (BitVec.ofNat 64 c1.toBitVec.toNat).toNat)) h =
      kvec c0 c1 := by
  rw [unpackLow64, kvec]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_decide

/-- The four rounds and the schedule step of `quad`, on register values. -/
def quadV (k : BitVec 128) (v : V) : V :=
  let wk := BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) k v.m0 (by decide)
  let c1 := Sha256.rounds2 v.cdgh v.abef wk
  let a1 := Sha256.rounds2 v.abef c1 (wk.shuffleDwords (w := .W128) 14#8)
  let next := Sha256.msg2
    (BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) (Sha256.msg1 v.m0 v.m1)
      (v.m3.alignBytes (w := .W128) v.m2 4#8) (by decide)) v.m3
  ⟨a1, c1, v.m1, v.m2, v.m3, next⟩

/-- A code fragment that acts on the tracked registers as `f` and keeps the rest. -/
def Step (p : Program) (f : X → X) : Prop :=
  ∀ (L : WellFormedLayout p), haveI := L
    FragmentSpec p (fun _ => True) (fun s s' => Keep s s' ∧ view s' = f (view s))

theorem labelClosed_of_usedLabels {p : Program} (h : p.usedLabels = []) : p.LabelClosed := by
  simp [Program.LabelClosed, h]

theorem Step.append {p q : Program} {f g : X → X} (hp : Step p f) (hq : Step q g)
    (cp : p.usedLabels = []) (cq : q.usedLabels = []) : Step (p ++ q) (fun x => g (f x)) := by
  intro _
  exact FragmentSpec.append (fun {L} => hp L) (fun {L} => hq L) (fun _ h => h)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, by rw [h₂.2, h₁.2]⟩)
    (labelClosed_of_usedLabels cp) (labelClosed_of_usedLabels cq)

theorem usedLabels_append (p q : Program) :
    Program.usedLabels (p ++ q) = p.usedLabels ++ q.usedLabels := by
  simp [Program.usedLabels]

theorem quad_usedLabels (c0 c1 : Int64) : (quad c0 c1).usedLabels = [] := rfl

set_option maxHeartbeats 2000000 in
theorem quad_step (c0 c1 : Int64) :
    Step (quad c0 c1) (fun x => { x with v := quadV (kvec c0 c1) x.v }) := by
  intro _ s _
  change Eventually (step1 (Kraken.Layout.apply (quad c0 c1) _)) _
    ⟨s, (Kraken.Layout.apply (quad c0 c1) _).startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 2
  tactic =>
  avx
  sym =>
  kstep 2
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
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, quadV, get_setLegacy, reduceCtorEq, ↓reduceIte, unpack_consts]

/-! ## Sequences of fragments -/

theorem Step.nil : Step [] (fun x => x) := by
  intro _ s _
  change Eventually (step1 (Kraken.Layout.apply [] _)) _
    ⟨s, (Kraken.Layout.apply [] _).startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  exact .done _ ⟨rfl, Keep.refl s, rfl⟩

theorem Step.flatMap {α : Type} (prog : α → Program) (f : α → X → X)
    (h : ∀ a, Step (prog a) (f a)) (hl : ∀ a, (prog a).usedLabels = []) (l : List α) :
    Step (l.flatMap prog) (fun x => l.foldl (fun x a => f a x) x) ∧
      Program.usedLabels (l.flatMap prog) = [] := by
  induction l with
  | nil => exact ⟨Step.nil, rfl⟩
  | cons a l ih =>
    refine ⟨?_, ?_⟩
    · have h1 := Step.append (h a) ih.1 (hl a) ih.2
      exact h1
    · rw [List.flatMap_cons, usedLabels_append, hl a, ih.2]; rfl

end SszAsm.Sha
