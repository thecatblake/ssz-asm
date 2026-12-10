module

import Kraken.X64.Parser
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import SszAsm.Include
import SszAsm.Sha256.Spec
meta import SszAsm.Sha256.Spec

/-!
# Running `ssz_hash_pair` through Kraken's executable semantics

The SHA extensions are not available on every machine this repository is developed on, so the
assembly is also *run* here, instruction by instruction, by Kraken's interpreter (`Executable.eval`),
and its output is compared with the specification `Sha256.sha256` on concrete inputs.

This is a test, not a proof: it exercises the same assembly text and the same instruction
semantics as the proofs, on a made-up layout, for a handful of inputs.
-/

open Kraken (Labels label!)
open Kraken.X64.Parser
open SszAsm

namespace SszAsm.Sha256.HashPairEval

def prog : Program := include_asm "asm/ssz_hash_pair.S"

private def outPtr : BitVec 64 := 0x20000
private def inPtr : BitVec 64 := 0x10000
private def stackPtr : BitVec 64 := 0x7ffecafee208
private def returnAddr : Int64 := 0x1337

/-- Run `ssz_hash_pair` on a 64-byte input and return the 32 bytes it writes. -/
def run (input : List UInt8) : Except String (List UInt8) :=
  let exe := prog.fakeLayout
  let := exe.labels
  -- The loader's job: the program's data words are readable at their addresses.
  let rodata : Mem 64 := exe.withAddresses.foldl (fun m d =>
    match d.directive with
    | .word n c => m.storeInt d.addr.toBitVec n (c.interp! ⟨d.addr, d.addr + .ofNat n⟩).toInt
    | _ => m) ∅
  let dmem := ((rodata.storeBytes inPtr input).storeBytes outPtr (List.replicate 32 0)).storeInt
    stackPtr 8 returnAddr.toInt
  let data : MachineData :=
    { regs := { rdi := .ofBitVec outPtr, rsi := .ofBitVec inPtr, rsp := .ofBitVec stackPtr }, dmem }
  match exe.eval { data, pc := label! "ssz_hash_pair" } (fun st => st.pc == returnAddr) with
  | .error e => .error e
  | .ok st =>
    match st.data.dmem.loadBytes outPtr 32 with
    | some out => .ok out
    | none => .error "output not mapped"

private def agrees (input : List UInt8) : Bool :=
  match run input with
  | .ok out => out == Sha256.sha256 input
  | .error _ => false

private def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

-- The SSZ zero hash of depth 1: two zero chunks.
#guard (run (List.replicate 64 0)).toOption.map hex ==
  some "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"

#guard agrees (List.replicate 64 0)
#guard agrees (List.replicate 64 0xff)
#guard agrees ((List.range 64).map (·.toUInt8))
#guard agrees ((List.range 64).map fun i => (i * 197 + 13).toUInt8)
#guard agrees ((List.range 64).map fun i => (i * i * 31 + 7 * i + 0x80).toUInt8)

end SszAsm.Sha256.HashPairEval
