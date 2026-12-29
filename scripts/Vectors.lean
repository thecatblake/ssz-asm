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
    copy  <type> <value> <expected encoding>
    mroot <type> <nodes> <capacity in nodes> <length to mix in, or -> <expected root>
    dfix  <type> <input> <size of the type> <ok expected-value | err>
    dlist <type> <input> <limit of the byte list> <ok expected-value | err>

`copy` and `mroot` are the types of any size.  The value of a `copy` line is the in-memory
representation, built here without EthLib; the nodes of an `mroot` line are the bytes the
caller packs (zero-padded by the test to whole nodes), or the roots of the elements or fields.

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

/-! ## Types of any size -/

def num (b : ByteArray) : Nat := b.data.toList.reverse.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- Bits packed into bytes, lowest bit first: the in-memory representation of a bitvector. -/
def packBools (bits : List Bool) : ByteArray :=
  ⟨(List.range ((bits.length + 7) / 8)).toArray.map fun i =>
    ((List.range 8).foldl (fun acc j => if bits.getD (8 * i + j) false then acc + 2 ^ j else acc)
      0).toUInt8⟩

def cat (parts : List ByteArray) : ByteArray := parts.foldl (· ++ ·) ByteArray.empty

def chunksOf (n : Nat) : Nat := (n + 31) / 32

def emitAny (name : String) (desc : Ssz.Desc) (value : Ssz.Value) (repr : Option ByteArray)
    (nodes : ByteArray) (capacity : Nat) (mix : Option Nat) : IO Unit := do
  if let some repr := repr then
    IO.println s!"copy {name} {hex repr} {okHex (Ssz.serialize desc value)}"
  let mixed := match mix with | some n => toString n | none => "-"
  IO.println s!"mroot {name} {hex nodes} {capacity} {mixed} {okHex (Ssz.hashTreeRoot desc value)}"

/-- Decoding a fixed-size type from inputs of the right and of wrong lengths. -/
def emitFixed (name : String) (desc : Ssz.Desc) (size : Nat) (seed : UInt64) : IO UInt64 := do
  let mut seed := seed
  for len in [size, size, 0, size - 1, size + 1, size / 2, size + 7] do
    let (input, s) := (randBytes len).run seed
    seed := s
    match Ssz.deserialize desc input with
    | .ok value =>
      IO.println s!"dfix {name} {hex input} {size} ok {okHex (Ssz.serialize desc value)}"
    | .error _ => IO.println s!"dfix {name} {hex input} {size} err"
  return seed

/-- Decoding a byte list from inputs within and over its limit. -/
def emitByteList (limit : Nat) (seed : UInt64) : IO UInt64 := do
  let mut seed := seed
  for len in [0, 1, limit / 2, limit - 1, limit, limit, limit + 1, limit + 2, 2 * limit + 3] do
    let (input, s) := (randBytes len).run seed
    seed := s
    match Ssz.deserialize (.byteList limit) input with
    | .ok value =>
      IO.println s!"dlist bytelist{limit} {hex input} {limit} ok {okHex (Ssz.serialize (.byteList limit) value)}"
    | .error _ => IO.println s!"dlist bytelist{limit} {hex input} {limit} err"
  return seed

def rootOf (desc : Ssz.Desc) (value : Ssz.Value) : ByteArray :=
  match Ssz.hashTreeRoot desc value with
  | .ok r => r
  | .error _ => ByteArray.empty

def anyTypes (seed : UInt64) : IO UInt64 := do
  let mut seed := seed
  let draw (n : Nat) (seed : UInt64) : ByteArray × UInt64 := (randBytes n).run seed
  for round in [0:12] do
    -- byteVector(N), and uint128 / uint256 held in little-endian order
    for n in [1, 4, 20, 31, 33, 48, 64, 96] do
      let (b, s) := draw n seed
      seed := s
      emitAny s!"bytevector{n}" (.byteVector n) (.bytes b) (some b) b (chunksOf n) none
    for w in [16, 32] do
      let (b, s) := draw w seed
      seed := s
      let b := if round == 0 then ⟨Array.replicate w 0xff⟩ else b
      emitAny s!"uint{8 * w}" (.uint w) (.uint (num b)) (some b) b 1 none
    -- byteList(limit 100), from empty to full
    for n in [0, 1, 31, 32, 33, 64, 99, 100] do
      let (b, s) := draw n seed
      seed := s
      emitAny "bytelist100" (.byteList 100) (.bytes b) (some b) b (chunksOf 100) (some n)
    -- bitVector(N) and bitList(limit 300): the nodes are the packed bits, without delimiter
    for n in [1, 8, 10, 255, 256, 257, 300] do
      let (b, s) := draw n seed
      seed := s
      let bits := b.data.toList.map (· % 2 == 1)
      emitAny s!"bitvector{n}" (.bitVector n) (.bits bits.toArray) (some (packBools bits))
        (packBools bits) ((n + 255) / 256) none
    for n in [0, 1, 7, 8, 9, 255, 256, 257, 300] do
      let (b, s) := draw n seed
      seed := s
      let bits := b.data.toList.map (· % 2 == 1)
      emitAny "bitlist300" (.bitList 300) (.bits bits.toArray) (some (packBools (bits ++ [true])))
        (packBools bits) ((300 + 255) / 256) (some n)
    -- vector and list of a basic type: the nodes are the encodings, packed
    let (b, s) := draw 40 seed
    seed := s
    let u64s (b : ByteArray) : List Ssz.Value :=
      (List.range (b.size / 8)).map fun i => .uint (num (b.extract (8 * i) (8 * i + 8)))
    emitAny "vector_uint64_5" (.vector (.uint 8) 5) (.seq (u64s b)) (some b) b (chunksOf 40) none
    for n in [0, 1, 4, 5, 10] do
      let (b, s) := draw (8 * n) seed
      seed := s
      emitAny "list_uint64_10" (.list (.uint 8) 10) (.seq (u64s b)) (some b) b (chunksOf 80)
        (some n)
    -- vector and list of a composite type: the nodes are the roots of the elements
    let (b, s) := draw 96 seed
    seed := s
    let b32s (b : ByteArray) : List Ssz.Value :=
      (List.range (b.size / 32)).map fun i => .bytes (b.extract (32 * i) (32 * i + 32))
    emitAny "vector_bytes32_3" (.vector bytes32T 3) (.seq (b32s b)) (some b) b 3 none
    for n in [0, 1, 2, 3, 4] do
      let (b, s) := draw (40 * n) seed
      seed := s
      let cps := (List.range n).map fun i =>
        checkpointV (num (b.extract (40 * i) (40 * i + 8))) (b.extract (40 * i + 8) (40 * i + 40))
      emitAny "list_checkpoint_4" (.list checkpointT 4) (.seq cps) (some b)
        (cat (cps.map (rootOf checkpointT))) 4 (some n)
    -- a container: the nodes are the roots of the fields
    let (b, s) := draw 120 seed
    seed := s
    let fields : List (Ssz.Desc × Ssz.Value) :=
      [(.uint 8, .uint (num (b.extract 0 8))), (.byteVector 48, .bytes (b.extract 8 56)),
       (.uint 32, .uint (num (b.extract 56 88))), (bytes32T, .bytes (b.extract 88 120)),
       (checkpointT, checkpointV (num (b.extract 0 8)) (b.extract 88 120))]
    let desc : Ssz.Desc := .container ["a", "b", "c", "d", "e"] (fields.map (·.1))
    let repr := b ++ b.extract 0 8 ++ b.extract 88 120
    for n in [1, 4, 20, 31, 33, 48, 64, 96] do
      seed ← emitFixed s!"bytevector{n}" (.byteVector n) n seed
    for limit in [1, 5, 31, 32, 33, 64, 90] do
      seed ← emitByteList limit seed
    seed ← emitFixed "uint128" (.uint 16) 16 seed
    seed ← emitFixed "uint256" (.uint 32) 32 seed
    seed ← emitFixed "vector_uint64_5" (.vector (.uint 8) 5) 40 seed
    seed ← emitFixed "vector_bytes32_3" (.vector bytes32T 3) 96 seed
    seed ← emitFixed "container5" desc 160 seed
    emitAny "container5" desc (.seq (fields.map (·.2))) (some repr)
      (cat (fields.map fun f => rootOf f.1 f.2)) 5 none
  return seed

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
  let _ ← anyTypes seed
