import SszAsm.Sha.Frags

/-!
# Loading the message block

Two loaders fill the schedule registers `xmm3`..`xmm6` with sixteen big-endian words:
one reads a 64-byte block, the other reads a `Checkpoint` and lays out its two chunks.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser

namespace SszAsm.Sha

/-- A fragment that fills the schedule registers and keeps everything else. -/
def LoadSpec (load : Program) (P : MachineData → Prop) (m0 m1 m2 m3 : BitVec 128) : Prop :=
  ∀ (L : WellFormedLayout load), haveI := L
    FragmentSpec load P (fun s s' => Keep s s' ∧
      view s' = { view s with v := { (view s).v with m0 := m0, m1 := m1, m2 := m2, m3 := m3 } })

theorem vaddr (x : BitVec 64) (d : Int64) :
    BitVec.ofInt 64 ((BitVec.extractLsb' 0 64 x).toInt + d.toInt) = x + d.toBitVec := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, show BitVec.ofInt 64 d.toInt = d.toBitVec from
    BitVec.ofInt_toInt]
  congr 1
  bv_decide

theorem vaddr' (x : BitVec 64) (d : Int64) :
    BitVec.ofInt 64 (x.toInt + d.toInt) = x + d.toBitVec := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, show BitVec.ofInt 64 d.toInt = d.toBitVec from
    BitVec.ofInt_toInt]

theorem vaddr0 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by bv_decide

/-- Normalizes the address of a vector load or store. -/
macro "vmem" : tactic => `(tactic|
  (simp (config := { zetaDelta := true }) only [AddrExpr.interp, ConstExpr.interp!]
   simp only [BitVec.setWidth_eq, Reg64s.get64, BitVec.toAddressSize, BitVec.signed,
     BitVec.take, Int.add_zero, Width.bits, Int64.toInt_zero, vaddr, vaddr', vaddr0, BitVec.ofInt_toInt,
     Int64.toBitVec_ofNat]))

/-- Reads a 64-byte block at `rsi`. -/
def loadBlock : Program := ⸨prog|
  movdqu (%rsi), %xmm3
  pshufb %xmm8, %xmm3
  movdqu 16(%rsi), %xmm4
  pshufb %xmm8, %xmm4
  movdqu 32(%rsi), %xmm5
  pshufb %xmm8, %xmm5
  movdqu 48(%rsi), %xmm6
  pshufb %xmm8, %xmm6
⸩

theorem loadBlock_usedLabels : loadBlock.usedLabels = [] := rfl

set_option maxHeartbeats 1000000 in
theorem loadBlock_spec (a : BitVec 64) (M : BitVec 128) (i0 i1 i2 i3 : Int) :
    LoadSpec loadBlock
      (fun s => s.regs.rsi.toBitVec = a ∧ s.zmms.get (.xmm .mm8) = M ∧
        Mem.loadInt s.dmem a 16 = some i0 ∧ Mem.loadInt s.dmem (a + 16#64) 16 = some i1 ∧
        Mem.loadInt s.dmem (a + 32#64) 16 = some i2 ∧ Mem.loadInt s.dmem (a + 48#64) 16 = some i3)
      ((BitVec.ofInt 128 i0).shuffleBytes (w := .W128) M)
      ((BitVec.ofInt 128 i1).shuffleBytes (w := .W128) M)
      ((BitVec.ofInt 128 i2).shuffleBytes (w := .W128) M)
      ((BitVec.ofInt 128 i3).shuffleBytes (w := .W128) M) := by
  rintro _ s ⟨hrsi, hmask, h0, h1, h2, h3⟩
  change Eventually (step1 (Kraken.Layout.apply loadBlock _)) _
    ⟨s, (Kraken.Layout.apply loadBlock _).startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h0 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h1 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h2 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h3 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, get_setLegacy, reduceCtorEq, ↓reduceIte, hmask]

/-- Reads a `Checkpoint` at `rsi` as the two chunks of its merkleization: the epoch padded
with zeros to 32 bytes, then the root. -/
def loadCheckpoint : Program := ⸨prog|
  movq (%rsi), %xmm3
  pshufb %xmm8, %xmm3
  pxor %xmm4, %xmm4
  movdqu 8(%rsi), %xmm5
  pshufb %xmm8, %xmm5
  movdqu 24(%rsi), %xmm6
  pshufb %xmm8, %xmm6
⸩

theorem loadCheckpoint_usedLabels : loadCheckpoint.usedLabels = [] := rfl

set_option maxHeartbeats 1000000 in
theorem loadCheckpoint_spec (a : BitVec 64) (M : BitVec 128) (e : List UInt8) (i2 i3 : Int)
    (F : Mem 64 → Prop) :
    LoadSpec loadCheckpoint
      (fun s => s.regs.rsi.toBitVec = a ∧ s.zmms.get (.xmm .mm8) = M ∧
        (s.dmem =⋆ Eq (e.At a) ⋆ F) ∧ e.length = 8 ∧
        Mem.loadInt s.dmem (a + 8#64) 16 = some i2 ∧ Mem.loadInt s.dmem (a + 24#64) 16 = some i3)
      ((BitVec.setWidth 128 (BitVec.ofInt 64 (Int.ofBytes e))).shuffleBytes (w := .W128) M)
      (0#128)
      ((BitVec.ofInt 128 i2).shuffleBytes (w := .W128) M)
      ((BitVec.ofInt 128 i3).shuffleBytes (w := .W128) M) := by
  rintro _ s ⟨hrsi, hmask, he, hel, h2, h3⟩
  change Eventually (step1 (Kraken.Layout.apply loadCheckpoint _)) _
    ⟨s, (Kraken.Layout.apply loadCheckpoint _).startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi, load_sep s a .W64 _ e F he hel]
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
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
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h2 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  sym =>
  kstep 1
  tactic =>
  avx
  vmem
  rw [hrsi]
  refine Effects.All_loadAvx (fun h => by cases h) h3 ?_
  simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  avx
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [view, get_setLegacy, reduceCtorEq, ↓reduceIte, hmask, BitVec.xor_self]

end SszAsm.Sha
