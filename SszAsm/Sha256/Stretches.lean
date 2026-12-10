module

import Kraken.Tactics
import Kraken.X64.Parser
public import SszAsm.Sha256.Machine

/-!
# `ssz_hash_pair`, one group of instructions at a time

Each theorem runs a short stretch of the block loop symbolically and states its effect on the
registers as one of the pure functions of `SszAsm.Sha256.Algebra`: `loadFn` for the start of a
block, `groupFn g` for rounds `4g` to `4g + 3`, and `finalFn` for the end. All of them leave the
general-purpose registers, the direction flag and memory alone.

The theorems differ only in program positions and offsets.
-/

open Kraken (WellFormedLayout)
open Kraken.X64.Parser
open SszAsm SszAsm.Sha256

set_option linter.unusedSimpArgs false

public section

namespace SszAsm.HashPair

variable [WellFormedLayout prog]

/-- A stretch of the program from directive `n` to directive `n'` that only changes XMM registers,
by `f`. -/
abbrev Stretch (n n' : Nat) (f : View → View) (s : MachineData) : Prop :=
  Eventually (step1 prog.toExecutable)
    (fun st => st.pc = prog.toExecutable.addrOf n' ∧ st.data.regs = s.regs ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df ∧ view st.data = f (view s))
    ⟨s, prog.toExecutable.addrOf n⟩

local macro "finish_stretch" : tactic => `(tactic|
  (refine .done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
   simp (config := { zetaDelta := true }) only [view, lo, loadFn, finalFn, groupFn, View.msg,
     View.setMsg, rnd4, wkOf, schedOf, BitVec.ofNat_toNat, Nat.shiftRight_zero, BitVec.setWidth_eq,
     setWidth_replaceLow, setWidth_replaceLow', ofNat_toNat_zmm, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff,
     ↓reduceIte, and_self, and_true, true_and, and_false, false_and, reduceCtorEq]))

theorem stretch_load (s : MachineData) (d0 d1 d2 d3 : BitVec 128)
    (h0 : Loads16 s.dmem s.regs.rsi.toBitVec d0)
    (h1 : Loads16 s.dmem (s.regs.rsi.toBitVec + 16#64) d1)
    (h2 : Loads16 s.dmem (s.regs.rsi.toBitVec + 32#64) d2)
    (h3 : Loads16 s.dmem (s.regs.rsi.toBitVec + 48#64) d3) :
    Stretch 6 17 (loadFn d0 d1 d2 d3) s := by
  sym => kstep 3; tactic =>
  refine all_loadAvx_of h0 (by simp) ?_
  sym => kstep 2; tactic =>
  refine all_loadAvx_of h1 (by simp) ?_
  sym => kstep 2; tactic =>
  refine all_loadAvx_of h2 (by simp) ?_
  sym => kstep 2; tactic =>
  refine all_loadAvx_of h3 (by simp) ?_
  sym => kstep 1; tactic =>
  finish_stretch

theorem stretch_group0 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem s.regs.rax.toBitVec k) : Stretch 17 22 (groupFn 0 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 4; tactic =>
  finish_stretch

theorem stretch_group1 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 16#64) k) : Stretch 22 28 (groupFn 1 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 5; tactic =>
  finish_stretch

theorem stretch_group2 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 32#64) k) : Stretch 28 34 (groupFn 2 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 5; tactic =>
  finish_stretch

theorem stretch_group3 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 48#64) k) : Stretch 34 44 (groupFn 3 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group4 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 64#64) k) : Stretch 44 54 (groupFn 4 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group5 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 80#64) k) : Stretch 54 64 (groupFn 5 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group6 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 96#64) k) : Stretch 64 74 (groupFn 6 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group7 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 112#64) k) : Stretch 74 84 (groupFn 7 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group8 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 128#64) k) : Stretch 84 94 (groupFn 8 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group9 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 144#64) k) : Stretch 94 104 (groupFn 9 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group10 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 160#64) k) : Stretch 104 114 (groupFn 10 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group11 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 176#64) k) : Stretch 114 124 (groupFn 11 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group12 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 192#64) k) : Stretch 124 134 (groupFn 12 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 9; tactic =>
  finish_stretch

theorem stretch_group13 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 208#64) k) : Stretch 134 143 (groupFn 13 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 8; tactic =>
  finish_stretch

theorem stretch_group14 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 224#64) k) : Stretch 143 152 (groupFn 14 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 8; tactic =>
  finish_stretch

theorem stretch_group15 (s : MachineData) (k : BitVec 128)
    (hk : Loads16 s.dmem (s.regs.rax.toBitVec + 240#64) k) : Stretch 152 157 (groupFn 15 k) s := by
  sym => kstep 1; tactic =>
  refine all_loadAvx_of hk (by simp) ?_
  sym => kstep 4; tactic =>
  finish_stretch

theorem stretch_final (s : MachineData) : Stretch 157 159 finalFn s := by
  sym => kstep 2; tactic =>
  finish_stretch

end SszAsm.HashPair
