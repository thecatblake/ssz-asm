module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
import Kraken.Tactics
import Kraken.X64.Parser
public import SszAsm.Include
public import SszAsm.Sha256.Algebra

/-!
# `ssz_hash_pair`: the program and the machine-level vocabulary of its proof

Kraken's `kstep` does not unfold the SSE interpreter by default. The attributes below let it step
through the register-to-register SSE and SHA instructions; loads and stores of XMM registers are
stepped by hand with `all_loadAvx_of` and `all_storeAvx_of`.
-/

open Kraken (WellFormedLayout Labels)
open Kraken.X64.Parser
open SszAsm

@[expose] public section

attribute [kstep] AvxOperation.interp AvxRegOrMem.interp MachineData.setAvxLegacy
  MachineData.setAvxLegacyReg RegZmms.setLegacy RegZmms.get RegZmms.get512 RegZmms.set512
  AvxReg.base AvxWidth.bits AvxWidth.bytes

namespace SszAsm.HashPair

def prog : Program := include_asm "asm/ssz_hash_pair.S"

/-- The XMM part of a ZMM register. -/
abbrev lo (z : ZmmValue) : BitVec 128 := BitVec.setWidth 128 z

theorem setWidth_replaceLow' (old : BitVec 512) (v : BitVec 128) :
    BitVec.setWidth 128 (BitVec.replaceLow old v) = v := by
  apply Lanes.ext_getLsbD
  intro i hi
  have h : i < 512 := by omega
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, h, decide_true, Bool.true_and]
  rw [show (BitVec.drop old 128).append v = BitVec.drop old 128 ++ v from rfl, BitVec.getLsbD_append]
  simp [hi]

@[simp] theorem setWidth_replaceLow (old : ZmmValue) (v : BitVec 128) :
    BitVec.setWidth 128 (BitVec.replaceLow old v) = v := setWidth_replaceLow' old v

@[simp] theorem ofNat_toNat_zmm (z : ZmmValue) : BitVec.ofNat 128 (BitVec.toNat z) = lo z :=
  BitVec.ofNat_toNat ..

/-- The sixteen bytes at `addr` are readable and hold `v`, least significant byte first. -/
def Loads16 (m : Mem 64) (addr : BitVec 64) (v : BitVec 128) : Prop :=
  ∃ i, Mem.loadInt m addr 16 = some i ∧ BitVec.ofInt 128 i = v

theorem all_loadAvx_of {s : MachineData} {addr addr' : BitVec 64} {v : BitVec 128}
    {ret : BitVec 128 → MachineData → Effects} {post : MachineState → Prop}
    (h : Loads16 s.dmem addr' v) (ha : addr = addr') (hk : (ret v s).All post) :
    (s.loadAvx addr .W128 ret false).All post := by
  obtain ⟨i, hi, rfl⟩ := h
  subst ha
  exact Effects.All_loadAvx (by simp) hi hk

theorem all_storeAvx_of {s : MachineData} {addr addr' : BitVec 64} {v : BitVec 128}
    {ret : MachineData → Effects} {post : MachineState → Prop} (bs : List UInt8)
    (R : Mem 64 → Prop) (h : s.dmem =⋆ Eq (bs.At addr') ⋆ R) (hl : bs.length = 16)
    (ha : addr = addr')
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr' 16 v.toInt }).All post) :
    (s.storeAvx (w := .W128) addr v ret false).All post := by
  subst ha
  exact Effects.All_storeAvx (w := .W128) (by simp) (Mem.loadInt_sep bs _ 16 R _ h hl (by decide)) hk

open SszAsm.Sha256 (View)

/-- The registers `ssz_hash_pair` computes with, as XMM values. -/
def view (s : MachineData) : View :=
  ⟨lo s.zmms.zmm1, lo s.zmms.zmm2, lo s.zmms.zmm3, lo s.zmms.zmm4, lo s.zmms.zmm5, lo s.zmms.zmm6,
    lo s.zmms.zmm8, lo s.zmms.zmm9, lo s.zmms.zmm10⟩

end SszAsm.HashPair
