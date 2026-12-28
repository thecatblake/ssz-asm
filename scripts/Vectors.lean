import SszAsm.SpecRoot

/-!
# Test vectors from EthLib

Prints the cases of the differential test, one per line.  Every expected value is computed
here by `EthLib.Serialization.Ssz` (`serialize`, `deserialize`, `hashTreeRoot`) and
`EthLib.Cryptography.Hash.sha256`; `test/difftest.c` runs the assembly on the same inputs.

    ser  <type> <value>  <expected encoding>
    de   <type> <input>  <ok expected-value | err>
    root <type> <value>  <expected root>
    pair <64 bytes>      <expected sha256>

Values are written as the bytes of their in-memory representation, in hex (`-` when empty).

Run: `lake env lean --run scripts/Vectors.lean > build/vectors.txt`
-/

open EthLib.Serialization
open SszAsm

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

def hex (b : ByteArray) : String :=
  if b.size = 0 then "-" else
    String.ofList (b.data.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

/-- A small deterministic generator (SplitMix64), so that the vectors are reproducible. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

def randBytes (n : Nat) : StateM UInt64 ByteArray := do
  let mut out := ByteArray.empty
  for _ in [0:n] do
    let (s, v) := next (← get)
    set s
    out := out.push v.toUInt8
  return out

/-- The little-endian bytes of a number: the in-memory representation of `uintN`. -/
def le (k n : Nat) : ByteArray := ⟨(List.range k).toArray.map fun i => (n / 256 ^ i % 256).toUInt8⟩

def okHex : Except Ssz.Err ByteArray → String
  | .ok b => hex b
  | .error _ => "SPEC-ERROR"

/-- The types under test: name, descriptor, size of the encoding. -/
def types : List (String × Ssz.Desc × Nat) :=
  [("u8", .uint 1, 1), ("u16", .uint 2, 2), ("u32", .uint 4, 4), ("u64", .uint 8, 8),
   ("bool", .bool, 1), ("b32", bytes32T, 32), ("cp", checkpointT, 40)]

/-- A value of the type from the bytes of its representation. -/
def valueOf (name : String) (repr : ByteArray) : Ssz.Value :=
  let num (b : ByteArray) := b.data.toList.reverse.foldl (fun acc x => acc * 256 + x.toNat) 0
  match name with
  | "bool" => .bool (repr[0]! != 0)
  | "b32" => .bytes repr
  | "cp" => checkpointV (num (repr.extract 0 8)) (repr.extract 8 40)
  | _ => .uint (num repr)

def edgeReprs (name : String) (size : Nat) : List ByteArray :=
  if name == "bool" then [⟨#[0]⟩, ⟨#[1]⟩]
  else [⟨Array.replicate size 0⟩, ⟨Array.replicate size 0xff⟩, le size 1,
        ⟨(Array.replicate size 0).set! (size - 1) 0x80⟩]

def emitValue (name : String) (desc : Ssz.Desc) (repr : ByteArray) : IO Unit := do
  let value := valueOf name repr
  IO.println s!"ser {name} {hex repr} {okHex (Ssz.serialize desc value)}"
  IO.println s!"root {name} {hex repr} {okHex (Ssz.hashTreeRoot desc value)}"

def emitDecode (name : String) (desc : Ssz.Desc) (input : ByteArray) : IO Unit := do
  match Ssz.deserialize desc input with
  | .ok value => IO.println s!"de {name} {hex input} ok {okHex (Ssz.serialize desc value)}"
  | .error _ => IO.println s!"de {name} {hex input} err"

def main : IO Unit := do
  let mut seed : UInt64 := 0x5a17
  for (name, desc, size) in types do
    for repr in edgeReprs name size do
      emitValue name desc repr
      emitDecode name desc repr
    for _ in [0:24] do
      let (repr, s) := (randBytes size).run seed
      seed := s
      let repr := if name == "bool" then ⟨#[repr[0]! % 2]⟩ else repr
      emitValue name desc repr
      emitDecode name desc repr
    -- Wrong lengths, from empty to a few bytes too long, and (for `bool`) bad bytes.
    for len in [0:size + 4] do
      let (input, s) := (randBytes len).run seed
      seed := s
      emitDecode name desc input
    if name == "bool" then
      for b in [2, 3, 0x7f, 0x80, 0xfe, 0xff, 0x10, 0x81] do
        emitDecode name desc ⟨#[b]⟩
  for i in [0:48] do
    let (msg, s) := (randBytes 64).run seed
    seed := s
    let msg := if i == 0 then ⟨Array.replicate 64 0⟩ else if i == 1 then ⟨Array.replicate 64 0xff⟩ else msg
    IO.println s!"pair {hex msg} {hex (EthLib.Cryptography.Hash.sha256 msg)}"
