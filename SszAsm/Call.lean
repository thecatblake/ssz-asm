import SszAsm.Common

/-!
# Calling a procedure of the same program

`call_spec_at` executes a `call` instruction with the callee's specification: the return address
is pushed, the callee runs to it, and execution continues after the `call`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm

/-- The state right after a `call` pushed the return address `ra`. -/
abbrev pushed (s : MachineData) (ra : Int64) : MachineData :=
  { s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8),
           dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8) 8 ra.toBitVec.toInt }

/-- A `call` pushes the address of the next instruction and jumps to the label. -/
theorem call_at {p : Program} [WellFormedLayout p] {k : Nat} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hl : lbl ∈ Kraken.Program.labels p)
    {post : MachineState → Prop} (s : MachineData) (old : List UInt8) (F : Mem 64 → Prop)
    (hstk : s.dmem =⋆ Eq (old.At (s.regs.rsp.toBitVec - 8)) ⋆ F) (hold : old.length = 8)
    (hcont : Eventually (step1 p.toExecutable) post
      ⟨pushed s (p.toExecutable.addrOf (k + 1)),
        (p.toExecutable.labels.label? lbl).get (Kraken.label?_isSome_of_mem hl)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hstk' : s.dmem =⋆ Eq (old.At (s.regs.get64 .rsp - 8)) ⋆ F := hstk
  apply step_at hd
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp]
  rw [show Width.W64.bytesv = (8 : BitVec 64) from rfl,
    store_sep { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } _ .W64 _ _ old F hstk'
      hold]
  simp only [ConstExpr.interp!, Kraken.Effects.All, Kraken.Effects.All_require_write_access,
    Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec,
    Labels.label!_of_label? (Option.some_get (Kraken.label?_isSome_of_mem hl)).symm]
  exact hcont

/-- A `call` to a procedure with a specification: the precondition must hold once the return
address is pushed, and execution continues after the `call` from any state the callee may
return in. -/
theorem call_spec_at {p : Program} [WellFormedLayout p] {k : Nat} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hl : lbl ∈ Kraken.Program.labels p)
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (spec : CallSpec p (some lbl) (p.toExecutable.addrOf (k + 1)) Pre Post hl)
    {post : MachineState → Prop} (s : MachineData) (old : List UInt8) (F : Mem 64 → Prop)
    (hstk : s.dmem =⋆ Eq (old.At (s.regs.rsp.toBitVec - 8)) ⋆ F) (hold : old.length = 8)
    (hpre : Pre (pushed s (p.toExecutable.addrOf (k + 1))))
    (hnext : ∀ s', Post (pushed s (p.toExecutable.addrOf (k + 1))) s' →
      Eventually (step1 p.toExecutable) post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  call_at hd hl s old F hstk hold
    (eventually_trans _ _ _ _ (spec _ hpre) (by rintro ⟨s', pc⟩ ⟨rfl, h⟩; exact hnext s' h))

/-- A System V `call` from a frame whose next stack slot is free: the callee needs no stack of
its own, the stack is aligned, and `X` is everything else the caller owns. -/
theorem sysv_call_at {p : Program} [WellFormedLayout p] {k : Nat} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label lbl) .after_current_instruction))))))
    (hl : lbl ∈ Kraken.Program.labels p)
    {X X' : Mem 64 → Prop} {A : MachineData → Prop}
    (spec : CallSpec p (some lbl) (p.toExecutable.addrOf (k + 1))
      (fun t => SysV.Call 0 X (p.toExecutable.addrOf (k + 1)) t ∧ A t)
      (fun t s => SysV.Ret 0 X' (p.toExecutable.addrOf (k + 1)) t s) hl)
    {post : MachineState → Prop} (s : MachineData)
    (hmem : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hA : A (pushed s (p.toExecutable.addrOf (k + 1))))
    (hnext : ∀ s', s'.regs.rsp = s.regs.rsp → s'.df = false → SysV.SavedRegs s s' →
      (s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X') →
      Eventually (step1 p.toExecutable) post ⟨s', p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  obtain ⟨old, hold, hm⟩ := Owned.elim hmem
  refine call_spec_at hd hl spec s old X hm hold ⟨⟨?_, hdf, ?_⟩, hA⟩ ?_
  · show (s.regs.rsp.toBitVec - 8).toNat % 16 = 8
    bv_omega
  · simp only [Owned.zero, emp_sep]
    exact Mem.storeInt_sep _ 8 old X _ ⟨hm, hold⟩ _
  · rintro s' ⟨hrsp, hdf', hsaved, hm'⟩
    simp only [Owned.zero, emp_sep] at hm'
    refine hnext s' ?_ hdf' hsaved hm'
    apply UInt64.eq_of_toBitVec_eq
    rw [hrsp]
    show s.regs.rsp.toBitVec - 8 + 8 = s.regs.rsp.toBitVec
    bv_omega

end SszAsm
