import SszAsm.Sha.Quad

/-!
# The register-only fragments around the rounds

Loading constants, saving the hash value before a block, and adding it back afterwards.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser

namespace SszAsm.Sha

/-- Loads the two byte-shuffle masks and the initial hash value. -/
def init (m0 m1 r0 r1 a0 a1 b0 b1 : Int64) : Program := ⸨prog|
  movabsq $❰m0❱, %rax
  movq %rax, %xmm8
  movabsq $❰m1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm8
  movabsq $❰r0❱, %rax
  movq %rax, %xmm11
  movabsq $❰r1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm11
  movabsq $❰a0❱, %rax
  movq %rax, %xmm1
  movabsq $❰a1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm1
  movabsq $❰b0❱, %rax
  movq %rax, %xmm2
  movabsq $❰b1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm2
⸩

/-- Loads sixteen constant schedule words. -/
def message (a0 a1 b0 b1 c0 c1 d0 d1 : Int64) : Program := ⸨prog|
  movabsq $❰a0❱, %rax
  movq %rax, %xmm3
  movabsq $❰a1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm3
  movabsq $❰b0❱, %rax
  movq %rax, %xmm4
  movabsq $❰b1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm4
  movabsq $❰c0❱, %rax
  movq %rax, %xmm5
  movabsq $❰c1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm5
  movabsq $❰d0❱, %rax
  movq %rax, %xmm6
  movabsq $❰d1❱, %rax
  movq %rax, %xmm7
  punpcklqdq %xmm7, %xmm6
⸩

/-- Saves the hash value before the rounds of a block. -/
def save : Program := ⸨prog|
  movdqa %xmm1, %xmm9
  movdqa %xmm2, %xmm10
⸩

/-- Adds the saved hash value to the working variables, FIPS 180-4 §6.2.2, step 4. -/
def feed : Program := ⸨prog|
  paddd %xmm9, %xmm1
  paddd %xmm10, %xmm2
⸩

set_option maxHeartbeats 2000000 in
theorem init_step (m0 m1 r0 r1 a0 a1 b0 b1 : Int64) :
    Step (init m0 m1 r0 r1 a0 a1 b0 b1) (fun x =>
      { x with mask := kvec m0 m1, rev := kvec r0 r1,
               v := { x.v with abef := kvec a0 a1, cdgh := kvec b0 b1 } }) := by
  intro _ s _
  change Eventually (step1 (Kraken.Layout.apply (init m0 m1 r0 r1 a0 a1 b0 b1) _)) _
    ⟨s, (Kraken.Layout.apply (init m0 m1 r0 r1 a0 a1 b0 b1) _).startAddr⟩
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
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, get_setLegacy, reduceCtorEq, ↓reduceIte, unpack_consts]

set_option maxHeartbeats 2000000 in
theorem message_step (a0 a1 b0 b1 c0 c1 d0 d1 : Int64) :
    Step (message a0 a1 b0 b1 c0 c1 d0 d1) (fun x =>
      { x with v := { x.v with m0 := kvec a0 a1, m1 := kvec b0 b1, m2 := kvec c0 c1,
                               m3 := kvec d0 d1 } }) := by
  intro _ s _
  change Eventually (step1 (Kraken.Layout.apply (message a0 a1 b0 b1 c0 c1 d0 d1) _)) _
    ⟨s, (Kraken.Layout.apply (message a0 a1 b0 b1 c0 c1 d0 d1) _).startAddr⟩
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
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, get_setLegacy, reduceCtorEq, ↓reduceIte, unpack_consts]

theorem save_step : Step save (fun x => { x with sa := x.v.abef, sc := x.v.cdgh }) := by
  intro _ s _
  kprologue save with s
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, get_setLegacy, reduceCtorEq, ↓reduceIte]

/-- The hash value after a block: the working variables plus the saved value. -/
def feedV (x : X) : X :=
  { x with v := { x.v with
      abef := BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) x.v.abef x.sa (by decide),
      cdgh := BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) x.v.cdgh x.sc (by decide) } }

theorem feed_step : Step feed feedV := by
  intro _ s _
  kprologue feed with s
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, feedV, get_setLegacy, reduceCtorEq, ↓reduceIte]

theorem init_usedLabels (m0 m1 r0 r1 a0 a1 b0 b1 : Int64) :
    (init m0 m1 r0 r1 a0 a1 b0 b1).usedLabels = [] := rfl
theorem message_usedLabels (a0 a1 b0 b1 c0 c1 d0 d1 : Int64) :
    (message a0 a1 b0 b1 c0 c1 d0 d1).usedLabels = [] := rfl
theorem save_usedLabels : save.usedLabels = [] := rfl
theorem feed_usedLabels : feed.usedLabels = [] := rfl

end SszAsm.Sha
