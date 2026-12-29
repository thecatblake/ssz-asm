import SszAsm.Serialize
import SszAsm.Deserialize
import SszAsm.DeserializeSmall
import SszAsm.RootLeaf
import SszAsm.Root
import SszAsm.Merkle.Spec
import SszAsm.Types
import SszAsm.DeserializeBytes
import SszAsm.MixIn
import SszAsm.Pack

/-!
# The library

`lib` is the whole assembly file, `asm/ssz.s`: every procedure, one after the other.  This file
restates each procedure's theorem for `lib` itself, so that what is proved is the program
that is assembled and linked, not the procedures in isolation.

`scripts/Emit.lean` prints `lib` with Kraken's AT&T printer; CI checks that the result is
`asm/ssz.s` byte for byte.

These are the top-level theorems of the project.  Each has the form

    CallSpec lib (some "entry") ra Pre Post

which reads: started at the label `entry` in a state satisfying `Pre` (a System V call with
return address `ra`), the machine reaches `ra` in a state satisfying `Post`, which relates it
to `EthLib.Serialization.Ssz`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.SysV
open EthLib.Serialization
open EthLib.Cryptography.Hash

namespace SszAsm.Lib

/-- The whole library, in the order of `asm/ssz.s`. -/
def lib : Program :=
  Serialize.uint8 ++ Serialize.uint16 ++ Serialize.uint32 ++ Serialize.uint64 ++
  Serialize.bool ++ Copy.ssz_serialize_bytes32 ++ Copy.ssz_serialize_checkpoint ++
  DeserializeSmall.ssz_deserialize_uint8 ++ DeserializeSmall.ssz_deserialize_uint16 ++
  DeserializeSmall.ssz_deserialize_uint32 ++ Copy.ssz_deserialize_uint64 ++
  DeserializeSmall.ssz_deserialize_bool ++ Copy.ssz_deserialize_bytes32 ++
  Copy.ssz_deserialize_checkpoint ++
  RootLeaf.uint8 ++ RootLeaf.uint16 ++ RootLeaf.uint32 ++ RootLeaf.uint64 ++ RootLeaf.bool ++
  CopyRoot.ssz_hash_tree_root_bytes32 ++ Root.checkpoint ++
  MixIn.mix ++ RootBytes.root ++ DeserializeBytes.deser ++ Merkle.merkleize ++ Zero.zero ++ Bytes.copy ++ Sha.hashPair

/-- The entry points, exported as global symbols by `scripts/Emit.lean`. -/
def entries : List String :=
  ["ssz_serialize_uint8", "ssz_serialize_uint16", "ssz_serialize_uint32", "ssz_serialize_uint64",
   "ssz_serialize_bool", "ssz_serialize_bytes32", "ssz_serialize_checkpoint",
   "ssz_deserialize_uint8", "ssz_deserialize_uint16", "ssz_deserialize_uint32",
   "ssz_deserialize_uint64", "ssz_deserialize_bool", "ssz_deserialize_bytes32",
   "ssz_deserialize_checkpoint",
   "ssz_hash_tree_root_uint8", "ssz_hash_tree_root_uint16", "ssz_hash_tree_root_uint32",
   "ssz_hash_tree_root_uint64", "ssz_hash_tree_root_bool", "ssz_hash_tree_root_bytes32",
   "ssz_hash_tree_root_checkpoint", "ssz_mix_in_length", "ssz_hash_tree_root_bytes",
   "ssz_deserialize_bytes", "ssz_deserialize_bytelist", "ssz_merkleize", "ssz_zero",
   "ssz_serialize_bytes",
   "ssz_hash_pair"]

/-- Every entry point is a label of the library. -/
theorem entries_labels : ∀ e ∈ entries, e ∈ Kraken.Program.labels lib := by decide +kernel

/-! ## serialize -/

/-- `size_t ssz_serialize_uint8(uint8_t *out, uint8_t value)` -/
theorem serialize_uint8 [WellFormedLayout lib] :
    Serialize.UintSpec lib "ssz_serialize_uint8" 1 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (Serialize.uint8_spec out old n R ra)

/-- `size_t ssz_serialize_uint16(uint8_t *out, uint16_t value)` -/
theorem serialize_uint16 [WellFormedLayout lib] :
    Serialize.UintSpec lib "ssz_serialize_uint16" 2 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (Serialize.uint16_spec out old n R ra)

/-- `size_t ssz_serialize_uint32(uint8_t *out, uint32_t value)` -/
theorem serialize_uint32 [WellFormedLayout lib] :
    Serialize.UintSpec lib "ssz_serialize_uint32" 4 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (Serialize.uint32_spec out old n R ra)

/-- `size_t ssz_serialize_uint64(uint8_t *out, uint64_t value)` -/
theorem serialize_uint64 [WellFormedLayout lib] :
    Serialize.UintSpec lib "ssz_serialize_uint64" 8 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (Serialize.uint64_spec out old n R ra)

/-- `size_t ssz_serialize_bool(uint8_t *out, bool value)` -/
theorem serialize_bool [WellFormedLayout lib] (out : BitVec 64) (old : List UInt8) (b : Bool)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        t.regs.rsi.toNat % 2 ^ 8 = (if b then 1 else 0) ∧ old.length = 1)
      (fun t s => ∃ bytes,
        Ssz.serialize .bool (.bool b) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  CallSpec.of_slice (Serialize.bool_spec out old b R ra)

/-- `size_t ssz_serialize_bytes32(uint8_t *out, const uint8_t in[32])` -/
theorem serialize_bytes32 [WellFormedLayout lib] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ data.size = 32)
      (fun t s => ∃ bytes,
        Ssz.serialize bytes32T (.bytes data) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  CallSpec.of_slice (Serialize.bytes32_spec out inp old data R ra)

/-- `size_t ssz_serialize_checkpoint(uint8_t *out, const struct ssz_checkpoint *in)` -/
theorem serialize_checkpoint [WellFormedLayout lib] (out inp : BitVec 64)
    (old : List UInt8) (epoch : Nat) (root : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 40 ∧ epoch < 2 ^ 64 ∧ root.size = 32)
      (fun t s => ∃ bytes,
        Ssz.serialize checkpointT (checkpointV epoch root) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆
          (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  CallSpec.of_slice (Serialize.checkpoint_spec out inp old epoch root R ra)

/-! ## deserialize -/

/-- The specification shared by the deserializers: `desc` is the SSZ type, `size` the size of
the value in memory, and `Repr value bytes` says that `bytes` represent `value` in memory.

The procedure returns 0 and writes the value exactly when `Ssz.deserialize` accepts the input;
otherwise it returns 1 and leaves the output untouched. -/
abbrev DeserializeSpec (entry : Kraken.Label) (desc : Ssz.Desc) (size : Nat)
    (Repr : Ssz.Value → List UInt8 → Prop) [WellFormedLayout lib]
    (h : entry ∈ Kraken.Program.labels lib) : Prop :=
  ∀ (out inp : BitVec 64) (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec lib (some entry) ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = size)
      (fun t s =>
        match Ssz.deserialize desc data with
        | .ok value => ∃ bytes, Repr value bytes ∧
            SysV.Ret 0 (Eq (bytes.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) h

/-- A `uintN` in memory: `k` little-endian bytes. -/
def ReprUint (k : Nat) (value : Ssz.Value) (bytes : List UInt8) : Prop :=
  ∃ n, value = .uint n ∧ bytes = Nat.toBytes k n

/-- A `bool` in memory: one byte, 0 or 1. -/
def ReprBool (value : Ssz.Value) (bytes : List UInt8) : Prop :=
  ∃ b, value = .bool b ∧ bytes = [if b then 1 else 0]

/-- A `Bytes32` in memory: its 32 bytes. -/
def ReprBytes32 (value : Ssz.Value) (bytes : List UInt8) : Prop :=
  ∃ data, value = .bytes data ∧ bytes = reprBytes32 data

/-- A `Checkpoint` in memory: the epoch, little-endian, then the root. -/
def ReprCheckpoint (value : Ssz.Value) (bytes : List UInt8) : Prop :=
  ∃ epoch root, value = checkpointV epoch root ∧ bytes = reprCheckpoint epoch root

/-- `int ssz_deserialize_uint8(uint8_t *out, const uint8_t *in, size_t len)` -/
theorem deserialize_uint8 [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_uint8" (.uint 1) 1 (ReprUint 1) (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (DeserializeSmall.uint8_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize (.uint 1) data with
      | error e => exact id
      | ok value => rintro ⟨n, hv, hret, hrax⟩; exact ⟨_, ⟨n, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_uint16(uint16_t *out, const uint8_t *in, size_t len)` -/
theorem deserialize_uint16 [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_uint16" (.uint 2) 2 (ReprUint 2) (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (DeserializeSmall.uint16_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize (.uint 2) data with
      | error e => exact id
      | ok value => rintro ⟨n, hv, hret, hrax⟩; exact ⟨_, ⟨n, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_uint32(uint32_t *out, const uint8_t *in, size_t len)` -/
theorem deserialize_uint32 [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_uint32" (.uint 4) 4 (ReprUint 4) (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (DeserializeSmall.uint32_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize (.uint 4) data with
      | error e => exact id
      | ok value => rintro ⟨n, hv, hret, hrax⟩; exact ⟨_, ⟨n, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_uint64(uint64_t *out, const uint8_t *in, size_t len)` -/
theorem deserialize_uint64 [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_uint64" (.uint 8) 8 (ReprUint 8) (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (Deserialize.uint64_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize (.uint 8) data with
      | error e => exact id
      | ok value => rintro ⟨n, hv, hret, hrax⟩; exact ⟨_, ⟨n, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_bool(bool *out, const uint8_t *in, size_t len)` -/
theorem deserialize_bool [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_bool" .bool 1 ReprBool (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (DeserializeSmall.bool_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize .bool data with
      | error e => exact id
      | ok value => rintro ⟨b, hv, hret, hrax⟩; exact ⟨_, ⟨b, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_bytes32(uint8_t out[32], const uint8_t *in, size_t len)` -/
theorem deserialize_bytes32 [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_bytes32" bytes32T 32 ReprBytes32 (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (Deserialize.bytes32_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize bytes32T data with
      | error e => exact id
      | ok value => rintro ⟨d, hv, hret, hrax⟩; exact ⟨_, ⟨d, hv, rfl⟩, hret, hrax⟩)

/-- `int ssz_deserialize_checkpoint(struct ssz_checkpoint *out, const uint8_t *in, size_t len)` -/
theorem deserialize_checkpoint [WellFormedLayout lib] :
    DeserializeSpec "ssz_deserialize_checkpoint" checkpointT 40 ReprCheckpoint
      (by decide +kernel) :=
  fun out inp old data R ra => callSpec_conseq
    (CallSpec.of_slice (Deserialize.checkpoint_spec out inp old data R ra)) (fun _ h => h)
    (fun t s _ hp => by
      revert hp; cases Ssz.deserialize checkpointT data with
      | error e => exact id
      | ok value =>
        rintro ⟨epoch, root, hv, hret, hrax⟩; exact ⟨_, ⟨epoch, root, hv, rfl⟩, hret, hrax⟩)

/-! ## hash_tree_root -/

/-- `void ssz_hash_tree_root_uint8(uint8_t out[32], uint8_t value)` -/
theorem hashTreeRoot_uint8 [WellFormedLayout lib] :
    RootLeaf.UintSpec lib "ssz_hash_tree_root_uint8" 1 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (RootLeaf.uint8_spec out old n R ra)

/-- `void ssz_hash_tree_root_uint16(uint8_t out[32], uint16_t value)` -/
theorem hashTreeRoot_uint16 [WellFormedLayout lib] :
    RootLeaf.UintSpec lib "ssz_hash_tree_root_uint16" 2 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (RootLeaf.uint16_spec out old n R ra)

/-- `void ssz_hash_tree_root_uint32(uint8_t out[32], uint32_t value)` -/
theorem hashTreeRoot_uint32 [WellFormedLayout lib] :
    RootLeaf.UintSpec lib "ssz_hash_tree_root_uint32" 4 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (RootLeaf.uint32_spec out old n R ra)

/-- `void ssz_hash_tree_root_uint64(uint8_t out[32], uint64_t value)` -/
theorem hashTreeRoot_uint64 [WellFormedLayout lib] :
    RootLeaf.UintSpec lib "ssz_hash_tree_root_uint64" 8 (by decide +kernel) :=
  fun out old n R ra => CallSpec.of_slice (RootLeaf.uint64_spec out old n R ra)

/-- `void ssz_hash_tree_root_bool(uint8_t out[32], bool value)` -/
theorem hashTreeRoot_bool [WellFormedLayout lib] (out : BitVec 64) (old : List UInt8) (b : Bool)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_tree_root_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        t.regs.rsi.toNat % 2 ^ 8 = (if b then 1 else 0) ∧ old.length = 32)
      (fun t s => ∃ root,
        Ssz.hashTreeRoot .bool (.bool b) = .ok root ∧
        SysV.Ret 0 (Eq (root.data.toList.At out) ⋆ R) ra t s) :=
  CallSpec.of_slice (RootLeaf.bool_spec out old b R ra)

/-- `void ssz_hash_tree_root_bytes32(uint8_t out[32], const uint8_t in[32])` -/
theorem hashTreeRoot_bytes32 [WellFormedLayout lib] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_tree_root_bytes32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ data.size = 32)
      (fun t s => ∃ root,
        Ssz.hashTreeRoot bytes32T (.bytes data) = .ok root ∧
        SysV.Ret 0 (Eq (root.data.toList.At out) ⋆
          (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t s) :=
  CallSpec.of_slice (Root.bytes32_spec out inp old data R ra)

/-- `void ssz_hash_tree_root_checkpoint(uint8_t out[32], const struct ssz_checkpoint *in)` -/
theorem hashTreeRoot_checkpoint [WellFormedLayout lib] (out inp : BitVec 64)
    (old : List UInt8) (epoch : Nat) (root : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_tree_root_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ epoch < 2 ^ 64 ∧ root.size = 32)
      (fun t s => ∃ node,
        Ssz.hashTreeRoot checkpointT (checkpointV epoch root) = .ok node ∧
        SysV.Ret 0 (Eq (node.data.toList.At out) ⋆
          (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t s) :=
  CallSpec.of_slice (Root.checkpoint_spec out inp old epoch root R ra)

/-- `void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])`: EthLib's SHA-256 of 64 bytes,
the hash of SSZ merkleization (`Ssz.combine`). -/
theorem hashPair [WellFormedLayout lib] (out inp : BitVec 64) (dst : List UInt8)
    (msg : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_pair") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (msg.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        dst.length = 32 ∧ msg.size = 64)
      (fun t s =>
        SysV.Ret 0 (Eq ((sha256 msg).data.toList.At out) ⋆
          (Eq (msg.data.toList.At inp) ⋆ R)) ra t s) :=
  CallSpec.of_slice (Sha.hashPair_spec out inp dst msg R ra)

/-- `ssz_hash_pair` computes the parent of two merkle nodes, `Ssz.combine`. -/
theorem hashPair_combine [WellFormedLayout lib] (out inp : BitVec 64) (dst : List UInt8)
    (left right : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_pair") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq ((left ++ right).data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        dst.length = 32 ∧ left.size = 32 ∧ right.size = 32)
      (fun t s =>
        SysV.Ret 0 (Eq ((Ssz.combine left right).data.toList.At out) ⋆
          (Eq ((left ++ right).data.toList.At inp) ⋆ R)) ra t s) :=
  callSpec_conseq (hashPair out inp dst (left ++ right) R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hdst, hl, hr⟩ =>
      ⟨hcall, hrdi, hrsi, hdst, by rw [ByteArray.size_append, hl, hr]⟩)
    (fun _ _ _ hret => hret)

/-- `ssz_hash_pair` mixes a length into a root, `Ssz.mixIn`: the last step of the root of
every list. -/
theorem hashPair_mixIn [WellFormedLayout lib] (out inp : BitVec 64) (dst : List UInt8)
    (root word : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_hash_pair") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq ((root ++ word).data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        dst.length = 32 ∧ root.size = 32 ∧ word.size = 32)
      (fun t s =>
        SysV.Ret 0 (Eq ((Ssz.mixIn root word).data.toList.At out) ⋆
          (Eq ((root ++ word).data.toList.At inp) ⋆ R)) ra t s) :=
  hashPair_combine out inp dst root word R ra

/-! ## Types of any size

The procedures below are not tied to one type.  `ssz_serialize_bytes` copies an encoding;
`ssz_merkleize` computes the root of a bounded tree over any number of nodes.  Together with
`ssz_hash_pair` (`hashPair_mixIn`) they give the root of every type whose nodes the caller
lays out: `EthLib`'s theorems `Ssz.hashTreeRoot_byteVector`, `_byteList`, `_bitVector`,
`_bitList`, `_vector_basic`, `_vector_composite`, `_list_basic`, `_list_composite` and
`_container` each state the root of a type as `merkleizeBoundedUnchecked chunks (some capacity)`,
mixed with the length for a list. -/

/-- `size_t ssz_serialize_bytes(uint8_t *out, const uint8_t *in, size_t n)`: `n` bytes copied,
`n` returned. -/
theorem serialize_bytes [WellFormedLayout lib] (out inp : BitVec 64) (dst src : List UInt8)
    (n : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ Eq (src.At inp) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧ t.regs.rdx.toNat = n ∧
        dst.length = n ∧ src.length = n)
      (fun t s =>
        SysV.Ret 0 (Eq (src.At out) ⋆ Eq (src.At inp) ⋆ R) ra t s ∧ s.regs.rax.toNat = n) :=
  CallSpec.of_slice (Bytes.copy_spec out inp dst src n R ra)

/-- Serialization of a value held in memory as its encoding — a byte vector or byte list, a
`uint128` or `uint256` in little-endian order, the packed bytes of a bitvector, a vector or
list of fixed-size elements, a container of fixed-size fields: `ssz_serialize_bytes` writes
`Ssz.serialize` of it and returns its length. -/
theorem serialize_encoded [WellFormedLayout lib] (shape : Ssz.Desc) (value : Ssz.Value)
    (enc : ByteArray) (out inp : BitVec 64) (dst : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ Eq (enc.data.toList.At inp) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧ t.regs.rdx.toNat = enc.size ∧
        dst.length = enc.size ∧ Ssz.serialize shape value = .ok enc)
      (fun t s => ∃ bytes, Ssz.serialize shape value = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ Eq (enc.data.toList.At inp) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  callSpec_conseq (serialize_bytes out inp dst enc.data.toList enc.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hdst, _⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hdst, Array.length_toList⟩)
    (fun _ _ ⟨_, _, _, _, _, henc⟩ hret => ⟨enc, henc, hret⟩)

/-- `ByteVector[n]` of any length (`Bytes4`, `Bytes20`, `Bytes48`, `Bytes96`, …), held as
`uint8_t[n]`: `ssz_serialize_bytes(out, in, n)` writes `Ssz.serialize` of it. -/
theorem serialize_byteVector [WellFormedLayout lib] (n : Nat) (data : ByteArray)
    (out inp : BitVec 64) (dst : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ Eq (data.data.toList.At inp) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧ t.regs.rdx.toNat = n ∧
        dst.length = n ∧ data.size = n ∧ n < 2 ^ 32)
      (fun t s => ∃ bytes, Ssz.serialize (.byteVector n) (.bytes data) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ Eq (data.data.toList.At inp) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  callSpec_conseq (serialize_encoded (.byteVector n) (.bytes data) data out inp dst R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hdst, hsize, hn⟩ =>
      ⟨hcall, hrdi, hrsi, hsize ▸ hrdx, hsize ▸ hdst, _root_.SszAsm.serialize_byteVector hsize hn⟩)
    (fun _ _ _ hret => hret)

/-- `ByteList[limit]`, held as its `n ≤ limit` bytes: `ssz_serialize_bytes(out, in, n)` writes
`Ssz.serialize` of it. -/
theorem serialize_byteList [WellFormedLayout lib] (limit : Nat) (data : ByteArray)
    (out inp : BitVec 64) (dst : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ Eq (data.data.toList.At inp) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ dst.length = data.size ∧
        data.size ≤ limit ∧ data.size < 2 ^ 32)
      (fun t s => ∃ bytes, Ssz.serialize (.byteList limit) (.bytes data) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ Eq (data.data.toList.At inp) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  callSpec_conseq (serialize_encoded (.byteList limit) (.bytes data) data out inp dst R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hdst, hlim, hn⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hdst, _root_.SszAsm.serialize_byteList hlim hn⟩)
    (fun _ _ _ hret => hret)

/-- An unsigned integer of any byte width (`uint128`: 16, `uint256`: 32), held in memory as
its little-endian bytes `Ssz.uintBytes width n`: `ssz_serialize_bytes(out, in, width)` writes
`Ssz.serialize` of it. -/
theorem serialize_uintN [WellFormedLayout lib] (width n : Nat)
    (out inp : BitVec 64) (dst : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_serialize_bytes") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ Eq ((Ssz.uintBytes width n).data.toList.At inp) ⋆ R)
          ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = (Ssz.uintBytes width n).size ∧
        dst.length = (Ssz.uintBytes width n).size ∧ n < 2 ^ (8 * width))
      (fun t s => ∃ bytes, Ssz.serialize (.uint width) (.uint n) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆
          Eq ((Ssz.uintBytes width n).data.toList.At inp) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  callSpec_conseq
    (serialize_encoded (.uint width) (.uint n) (Ssz.uintBytes width n) out inp dst R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hdst, hfit⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hdst, serialize_uint hfit⟩)
    (fun _ _ _ hret => hret)

/-- `int ssz_deserialize_bytes(uint8_t *out, const uint8_t *in, size_t len, size_t size)`:
returns 0 and copies the input when `len = size`; returns 1 and writes nothing otherwise. -/
theorem deserialize_bytes [WellFormedLayout lib] (out inp : BitVec 64) (old src : List UInt8)
    (size : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytes") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toNat = size ∧ old.length = size)
      (fun t s =>
        if src.length = size then
          SysV.Ret 16 (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧ s.regs.rax.toNat = 0
        else
          SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) :=
  CallSpec.of_slice (DeserializeBytes.deser_spec out inp old src size R ra)

/-- Deserialization of a type of fixed size that accepts every input of that size, with the
value held in memory as its encoding: `ssz_deserialize_bytes` returns 0 and writes the value
exactly when `Ssz.deserialize` accepts the `len` input bytes; otherwise it returns 1 and
leaves the output untouched. -/
theorem deserialize_fixed [WellFormedLayout lib] (shape : Ssz.Desc) (size : Nat)
    (legal : shape.wellFormed = .ok ()) (fixed : shape.fixedSize = some size)
    (total : ∀ data : ByteArray, data.size = size → ∃ value, Ssz.deserialize shape data = .ok value)
    (out inp : BitVec 64) (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop)
    (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytes") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ t.regs.rcx.toNat = size ∧ old.length = size)
      (fun t s =>
        match Ssz.deserialize shape data with
        | .ok value => ∃ bytes, Ssz.serialize shape value = .ok bytes ∧
            SysV.Ret 16 (Eq (bytes.data.toList.At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  have hlen : data.data.toList.length = data.size := Array.length_toList
  refine callSpec_conseq (deserialize_bytes out inp old data.data.toList size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hold⟩ => ⟨hcall, hrdi, hrsi, hlen ▸ hrdx, hrcx, hold⟩)
    ?_
  intro t s _ hp
  rw [hlen] at hp
  by_cases hsize : data.size = size
  · rw [if_pos hsize] at hp
    obtain ⟨value, hv⟩ := total data hsize
    rw [hv]
    exact ⟨data, (Ssz.serialize_iff_deserialize legal).mpr hv, hp⟩
  · rw [if_neg hsize] at hp
    obtain ⟨e, he⟩ := deserialize_error_of_size legal fixed hsize
    rw [he]
    exact hp

/-- `ByteVector[n]`: `ssz_deserialize_bytes(out, in, len, n)` is `Ssz.deserialize`. -/
theorem deserialize_byteVector [WellFormedLayout lib] (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 32)
    (out inp : BitVec 64) (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop)
    (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytes") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ t.regs.rcx.toNat = n ∧ old.length = n)
      (fun t s =>
        match Ssz.deserialize (.byteVector n) data with
        | .ok value => ∃ bytes, Ssz.serialize (.byteVector n) value = .ok bytes ∧
            SysV.Ret 16 (Eq (bytes.data.toList.At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) :=
  deserialize_fixed (.byteVector n) n (byteVector_wellFormed h0) rfl
    (fun _ h => ⟨_, _root_.SszAsm.deserialize_byteVector h0 hn h⟩) out inp old data R ra

/-- `uint128` (`width = 16`) and `uint256` (`width = 32`), held as little-endian bytes:
`ssz_deserialize_bytes(out, in, len, width)` is `Ssz.deserialize`. -/
theorem deserialize_uintN [WellFormedLayout lib] (width : Nat) (hw : width = 16 ∨ width = 32)
    (out inp : BitVec 64) (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop)
    (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytes") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ t.regs.rcx.toNat = width ∧ old.length = width)
      (fun t s =>
        match Ssz.deserialize (.uint width) data with
        | .ok value => ∃ bytes, Ssz.serialize (.uint width) value = .ok bytes ∧
            SysV.Ret 16 (Eq (bytes.data.toList.At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) :=
  deserialize_fixed (.uint width) width (uint_wellFormed hw) rfl
    (fun _ h => by
      obtain ⟨n, _, hd, _⟩ := _root_.SszAsm.deserialize_uintN (uint_wellFormed hw) h
      exact ⟨_, hd⟩) out inp old data R ra

/-- `int ssz_deserialize_bytelist(uint8_t *out, const uint8_t *in, size_t len, size_t limit)`:
returns 0 and copies the input to the front of the `limit`-byte output buffer when
`len ≤ limit`; returns 1 and writes nothing otherwise. -/
theorem deserialize_bytelist [WellFormedLayout lib] (out inp : BitVec 64) (old src : List UInt8)
    (limit : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytelist") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toNat = limit ∧ old.length = limit)
      (fun t s =>
        if src.length ≤ limit then
          SysV.Ret 16 (Eq ((src ++ old.drop src.length).At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        else
          SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) :=
  CallSpec.of_slice (DeserializeBytes.bytelist_spec out inp old src limit R ra)

/-- `ByteList[limit]`: `ssz_deserialize_bytelist(out, in, len, limit)` is `Ssz.deserialize`.
The value is its `len` bytes at the front of the output buffer; the caller keeps `len` as its
length. Inputs of `2^32` bytes or more, which no offset can describe, are excluded. -/
theorem deserialize_byteList [WellFormedLayout lib] (limit : Nat)
    (out inp : BitVec 64) (old : List UInt8) (data : ByteArray) (hn : data.size < 2 ^ 32)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_deserialize_bytelist") ra
      (fun t =>
        SysV.Call 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ t.regs.rcx.toNat = limit ∧ old.length = limit)
      (fun t s =>
        match Ssz.deserialize (.byteList limit) data with
        | .ok value => ∃ bytes : ByteArray, value = .bytes bytes ∧
            SysV.Ret 16 (Eq ((bytes.data.toList ++ old.drop bytes.size).At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 16 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  have hlen : data.data.toList.length = data.size := Array.length_toList
  refine callSpec_conseq (deserialize_bytelist out inp old data.data.toList limit R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hold⟩ => ⟨hcall, hrdi, hrsi, hlen ▸ hrdx, hrcx, hold⟩)
    ?_
  intro t s _ hp
  rw [hlen] at hp
  by_cases hle : data.size ≤ limit
  · rw [if_pos hle] at hp
    rw [_root_.SszAsm.deserialize_byteList hn hle]
    exact ⟨data, rfl, hp⟩
  · rw [if_neg hle] at hp
    obtain ⟨e, he⟩ := _root_.SszAsm.deserialize_byteList_error (limit := limit) (data := data)
      (by omega)
    rw [he]
    exact hp

/-- `void ssz_zero(uint8_t *out, size_t n)`: `n` zero bytes, the padding of the last node. -/
theorem zero [WellFormedLayout lib] (out : BitVec 64) (dst : List UInt8) (n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec lib (some "ssz_zero") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toNat = n ∧ dst.length = n)
      (fun t s => SysV.Ret 0 (Eq ((List.replicate n 0).At out) ⋆ R) ra t s) :=
  CallSpec.of_slice (Zero.zero_spec out dst n R ra)

/-- `void ssz_merkleize(uint8_t *work, size_t count, size_t depth)`.

`work` holds 64 scratch bytes, then `count ≥ 1` nodes of 32 bytes, then at least 32 more
bytes.  The procedure leaves at `work + 64` the root of the tree of the given depth over the
nodes, `Ssz.subtreeAt chunks depth 0`; the rest of the buffer is overwritten. -/
theorem merkleize [WellFormedLayout lib] (work : BitVec 64) (chunks : Array ByteArray)
    (scratch tail : List UInt8) (depth : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (hscratch : scratch.length = 64) (hchunks : Merkle.All32 chunks.toList)
    (hcount : 1 ≤ chunks.size) (htail : 32 ≤ tail.length)
    (hsize : 64 + 32 * chunks.size + tail.length < 2 ^ 64) :
    CallSpec lib (some "ssz_merkleize") ra
      (fun t =>
        SysV.Call 48 (Eq ((scratch ++ (Merkle.flat chunks.toList ++ tail)).At work) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = work ∧ t.regs.rsi.toNat = chunks.size ∧
        t.regs.rdx.toNat = depth)
      (fun t s => ∃ scratch' tail', scratch'.length = 64 ∧
        tail'.length = 32 * (chunks.size - 1) + tail.length ∧
        SysV.Ret 48 (Eq ((scratch' ++ ((Ssz.subtreeAt chunks depth 0).data.toList ++
          tail')).At work) ⋆ R) ra t s) :=
  CallSpec.of_slice
    (Merkle.merkleize_root_spec work chunks scratch tail depth R ra hscratch hchunks hcount
      htail hsize)

/-- The root of a bounded tree, as the specification computes it: with the depth of the
capacity, `ssz_merkleize` returns `Ssz.merkleizeBoundedUnchecked chunks (some capacity)`. -/
theorem merkleize_bounded [WellFormedLayout lib] (work : BitVec 64) (chunks : Array ByteArray)
    (capacity : Nat) (scratch tail : List UInt8) (R : Mem 64 → Prop) (ra : Int64)
    (hscratch : scratch.length = 64) (hchunks : Merkle.All32 chunks.toList)
    (hcount : 1 ≤ chunks.size) (hcap : chunks.size ≤ capacity) (htail : 32 ≤ tail.length)
    (hsize : 64 + 32 * chunks.size + tail.length < 2 ^ 64) :
    CallSpec lib (some "ssz_merkleize") ra
      (fun t =>
        SysV.Call 48 (Eq ((scratch ++ (Merkle.flat chunks.toList ++ tail)).At work) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = work ∧ t.regs.rsi.toNat = chunks.size ∧
        t.regs.rdx.toNat = Ssz.depthFor capacity)
      (fun t s => ∃ root scratch' tail',
        Ssz.merkleizeBoundedUnchecked chunks (some capacity) = .ok root ∧
        scratch'.length = 64 ∧ tail'.length = 32 * (chunks.size - 1) + tail.length ∧
        SysV.Ret 48 (Eq ((scratch' ++ (root.data.toList ++ tail')).At work) ⋆ R) ra t s) :=
  callSpec_conseq
    (merkleize work chunks scratch tail (Ssz.depthFor capacity) R ra hscratch hchunks hcount
      htail hsize)
    (fun _ h => h)
    (fun _ _ _ ⟨s', t', h1, h2, hret⟩ =>
      ⟨_, s', t', Merkle.merkleize_some chunks capacity hcap, h1, h2, hret⟩)

/-- The tree over no nodes — an empty list — is the tree over one zero node, which is how
`ssz_merkleize`, needing at least one node, computes it. -/
theorem merkleize_empty (capacity : Nat) :
    Ssz.merkleizeBoundedUnchecked #[] (some capacity) =
      Ssz.merkleizeBoundedUnchecked #[Ssz.zeroChunk] (some (max capacity 1)) := by
  have hd : Ssz.depthFor (max capacity 1) = Ssz.depthFor capacity := by
    rcases Nat.eq_zero_or_pos capacity with rfl | h
    · show Ssz.depthFor 1 = Ssz.depthFor 0
      have h1 : Ssz.depthFor 1 = 0 := Ssz.depthFor_pow 0
      have h0 : Ssz.depthFor 0 = 0 := by unfold Ssz.depthFor; simp
      rw [h1, h0]
    · rw [Nat.max_eq_left h]
  rw [Merkle.merkleize_some _ _ (by simp), Merkle.merkleize_some _ _ (by simp; omega),
    Merkle.subtreeAt_zeroChunk, hd]

/-! ## Roots of values held as bytes

`ssz_hash_tree_root_bytes` packs the bytes into nodes and merkleizes them; `ssz_mix_in_length`
mixes a length into a root.  No glue is left to the caller for a byte vector, a wide integer
or a byte list. -/

/-- `void ssz_hash_tree_root_bytes(uint8_t *out, const uint8_t *in, size_t len, uint8_t *work,
size_t count, size_t depth)`: for nodes whose bytes are the input followed by zeros, the
procedure writes to `out` the root of the tree of the given depth over them. -/
theorem hash_tree_root_bytes [WellFormedLayout lib] (out inp work : BitVec 64)
    (dst src buf : List UInt8) (chunks : Array ByteArray) (depth : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (hcs : Merkle.All32 chunks.toList) (hn : 1 ≤ chunks.size)
    (hsrc : src.length ≤ 32 * chunks.size)
    (hflat : Merkle.flat chunks.toList =
      src ++ List.replicate (32 * chunks.size - src.length) 0)
    (hbuf : 64 + 32 * (chunks.size + 1) ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    CallSpec lib (some "ssz_hash_tree_root_bytes") ra
      (fun t =>
        SysV.Call 112 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ (Eq (buf.At work) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toBitVec = work ∧
        t.regs.r8.toNat = chunks.size ∧ t.regs.r9.toNat = depth ∧ dst.length = 32)
      (fun t s => ∃ buf' : List UInt8, buf'.length = buf.length ∧
        SysV.Ret 112 (Eq ((Ssz.subtreeAt chunks depth 0).data.toList.At out) ⋆
          (Eq (src.At inp) ⋆ (Eq (buf'.At work) ⋆ R))) ra t s) := by
  refine callSpec_conseq
    (CallSpec.of_slice (RootBytes.root_spec out inp work dst src buf chunks.size depth R ra hn
      hsrc hbuf hl)) (fun _ h => h) ?_
  intro t s _ hret
  refine ⟨RootBytes.final buf src chunks.size depth,
    RootBytes.final_length buf src chunks.size depth hn hsrc hbuf, ?_⟩
  have hroot := Merkle.laid_root buf src chunks depth hcs hn hsrc hflat hbuf
  rw [show Merkle.slice (RootBytes.final buf src chunks.size depth) 64 32 =
    (Ssz.subtreeAt chunks depth 0).data.toList from hroot] at hret
  exact hret

/-- The root of the bounded tree over the packed bytes of `data`, as the specification
computes it: `count` is the number of nodes the bytes fill (1 for no bytes) and `depth` the
depth of the capacity. -/
theorem hash_tree_root_packed [WellFormedLayout lib] (out inp work : BitVec 64)
    (dst buf : List UInt8) (data : ByteArray) (capacity : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (hcap : (Ssz.packBytes data).size ≤ capacity)
    (hbuf : 64 + 32 * (max 1 (Ssz.packBytes data).size + 1) ≤ buf.length)
    (hl : buf.length < 2 ^ 64) :
    CallSpec lib (some "ssz_hash_tree_root_bytes") ra
      (fun t =>
        SysV.Call 112 (Eq (dst.At out) ⋆ (Eq (data.data.toList.At inp) ⋆
          (Eq (buf.At work) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ t.regs.rcx.toBitVec = work ∧
        t.regs.r8.toNat = max 1 (Ssz.packBytes data).size ∧
        t.regs.r9.toNat = Ssz.depthFor capacity ∧ dst.length = 32)
      (fun t s => ∃ (root : ByteArray) (buf' : List UInt8),
        Ssz.merkleizeBoundedUnchecked (Ssz.packBytes data) (some capacity) = .ok root ∧
        buf'.length = buf.length ∧
        SysV.Ret 112 (Eq (root.data.toList.At out) ⋆
          (Eq (data.data.toList.At inp) ⋆ (Eq (buf'.At work) ⋆ R))) ra t s) := by
  have hlen : data.data.toList.length = data.size := Array.length_toList
  have hle := Merkle.size_le_packBytes data
  by_cases h0 : (Ssz.packBytes data).size = 0
  · have hpk : Ssz.packBytes data = #[] := Array.eq_empty_of_size_eq_zero h0
    have hnil : data.data.toList = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; omega)
    have hmax : max 1 (Ssz.packBytes data).size = (#[Ssz.zeroChunk] : Array ByteArray).size := by
      rw [h0]; rfl
    rw [hmax] at hbuf ⊢
    refine callSpec_conseq (hash_tree_root_bytes out inp work dst data.data.toList buf
      #[Ssz.zeroChunk] (Ssz.depthFor capacity) R ra ?_ (by decide) (by rw [hnil]; decide)
      (by rw [hnil]; rfl) hbuf hl)
      (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hdst⟩ =>
        ⟨hcall, hrdi, hrsi, hlen ▸ hrdx, hrcx, hr8, hr9, hdst⟩) ?_
    · intro c hc
      rw [List.mem_singleton.mp hc]; rfl
    · rintro t s - ⟨buf', hb, hret⟩
      refine ⟨_, buf', ?_, hb, hret⟩
      rw [hpk, Merkle.merkleize_some _ _ (by simp), Merkle.subtreeAt_zeroChunk]
  · have hmax : max 1 (Ssz.packBytes data).size = (Ssz.packBytes data).size := by omega
    rw [hmax] at hbuf ⊢
    refine callSpec_conseq (hash_tree_root_bytes out inp work dst data.data.toList buf
      (Ssz.packBytes data) (Ssz.depthFor capacity) R ra (Merkle.all32_packBytes data)
      (by omega) (by rw [hlen]; exact hle) (by rw [hlen]; exact Merkle.flat_packBytes data)
      hbuf hl)
      (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hdst⟩ =>
        ⟨hcall, hrdi, hrsi, hlen ▸ hrdx, hrcx, hr8, hr9, hdst⟩) ?_
    rintro t s - ⟨buf', hb, hret⟩
    exact ⟨_, buf', Merkle.merkleize_some _ _ hcap, hb, hret⟩

/-- `ByteVector[n]`: with `count = ⌈n / 32⌉` and the depth of that count,
`ssz_hash_tree_root_bytes` writes `Ssz.hashTreeRoot`. -/
theorem hash_tree_root_byteVector [WellFormedLayout lib] (n : Nat) (out inp work : BitVec 64)
    (dst buf : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64)
    (h0 : 0 < n) (hsize : data.size = n)
    (hbuf : 64 + 32 * (Ssz.chunksForBytes n + 1) ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    CallSpec lib (some "ssz_hash_tree_root_bytes") ra
      (fun t =>
        SysV.Call 112 (Eq (dst.At out) ⋆ (Eq (data.data.toList.At inp) ⋆
          (Eq (buf.At work) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = n ∧ t.regs.rcx.toBitVec = work ∧
        t.regs.r8.toNat = Ssz.chunksForBytes n ∧
        t.regs.r9.toNat = Ssz.depthFor (Ssz.chunksForBytes n) ∧ dst.length = 32)
      (fun t s => ∃ (root : ByteArray) (buf' : List UInt8),
        Ssz.hashTreeRoot (.byteVector n) (.bytes data) = .ok root ∧
        buf'.length = buf.length ∧
        SysV.Ret 112 (Eq (root.data.toList.At out) ⋆
          (Eq (data.data.toList.At inp) ⋆ (Eq (buf'.At work) ⋆ R))) ra t s) := by
  have hpk : (Ssz.packBytes data).size = Ssz.chunksForBytes n := by
    rw [Ssz.packBytes_size, hsize]; rfl
  have hpos : 1 ≤ Ssz.chunksForBytes n := by
    show 1 ≤ (n + 32 - 1) / 32
    omega
  have hmax : max 1 (Ssz.packBytes data).size = Ssz.chunksForBytes n := by rw [hpk]; omega
  refine callSpec_conseq (hash_tree_root_packed out inp work dst buf data
    (Ssz.chunksForBytes n) R ra (by rw [hpk]; exact Nat.le_refl _) (by rw [hmax]; exact hbuf) hl)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hdst⟩ =>
      ⟨hcall, hrdi, hrsi, hsize ▸ hrdx, hrcx, hmax ▸ hr8, hr9, hdst⟩) ?_
  rintro t s - ⟨root, buf', hroot, hb, hret⟩
  exact ⟨root, buf', by rw [Ssz.hashTreeRoot_byteVector n data hsize]; exact hroot, hb, hret⟩

/-- `uint128` (`width = 16`) and `uint256` (`width = 32`), held as little-endian bytes: with
`count = 1` and `depth = 0`, `ssz_hash_tree_root_bytes` writes `Ssz.hashTreeRoot`. -/
theorem hash_tree_root_uintN [WellFormedLayout lib] (width n : Nat)
    (out inp work : BitVec 64) (dst buf : List UInt8) (R : Mem 64 → Prop) (ra : Int64)
    (hw : width = 16 ∨ width = 32) (hfit : n < 2 ^ (8 * width))
    (hbuf : 128 ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    CallSpec lib (some "ssz_hash_tree_root_bytes") ra
      (fun t =>
        SysV.Call 112 (Eq (dst.At out) ⋆ (Eq ((Ssz.uintBytes width n).data.toList.At inp) ⋆
          (Eq (buf.At work) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = width ∧ t.regs.rcx.toBitVec = work ∧
        t.regs.r8.toNat = 1 ∧ t.regs.r9.toNat = 0 ∧ dst.length = 32)
      (fun t s => ∃ (root : ByteArray) (buf' : List UInt8),
        Ssz.hashTreeRoot (.uint width) (.uint n) = .ok root ∧
        buf'.length = buf.length ∧
        SysV.Ret 112 (Eq (root.data.toList.At out) ⋆
          (Eq ((Ssz.uintBytes width n).data.toList.At inp) ⋆ (Eq (buf'.At work) ⋆ R))) ra t s) := by
  have hsize : (Ssz.uintBytes width n).size = width := by
    show (Ssz.uintBytes width n).data.toList.length = width
    rw [← natToBytes_eq_uintBytes, Nat.toBytes_length]
  have hc : Ssz.chunksForBytes width = 1 := by rcases hw with rfl | rfl <;> rfl
  have hd : Ssz.depthFor (Ssz.chunksForBytes width) = 0 := by rw [hc]; exact Ssz.depthFor_pow 0
  refine callSpec_conseq (hash_tree_root_byteVector width out inp work dst buf
    (Ssz.uintBytes width n) R ra (by rcases hw with rfl | rfl <;> decide) hsize
    (by rw [hc]; exact hbuf) hl)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hdst⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hrcx, hc ▸ hr8, hd ▸ hr9, hdst⟩) ?_
  rintro t s - ⟨root, buf', hroot, hb, hret⟩
  exact ⟨root, buf', by rw [Ssz.hashTreeRoot_uint_eq_byteVector width n hfit]; exact hroot, hb,
    hret⟩

/-- `void ssz_mix_in_length(uint8_t *out, uint8_t *pair, size_t length)`: `pair` holds a root
in its first 32 bytes; the procedure writes the length after it and writes to `out`
`Ssz.mixIn root length`, the root of a list. -/
theorem mix_in_length [WellFormedLayout lib] (out pair : BitVec 64) (dst junk : List UInt8)
    (root : ByteArray) (v : UInt64) (R : Mem 64 → Prop) (ra : Int64)
    (hroot : root.size = 32) (hjunk : junk.length = 32) :
    CallSpec lib (some "ssz_mix_in_length") ra
      (fun t =>
        SysV.Call 32 (Eq (dst.At out) ⋆ (Eq ((root.data.toList ++ junk).At pair) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = pair ∧ t.regs.rdx = v ∧
        dst.length = 32)
      (fun t s =>
        SysV.Ret 32 (Eq ((Ssz.mixIn root (Ssz.uintBytes 32 v.toNat)).data.toList.At out) ⋆
          (Eq ((root.data.toList ++ (Ssz.uintBytes 32 v.toNat).data.toList).At pair) ⋆ R))
          ra t s) := by
  refine callSpec_conseq
    (CallSpec.of_slice (MixIn.mix_spec out pair dst root.data.toList junk v R ra
      (by rw [Array.length_toList]; exact hroot) hjunk)) (fun _ h => h) ?_
  intro t s _ hret
  have hp : MixIn.pairOf root.data.toList v =
      root.data.toList ++ (Ssz.uintBytes 32 v.toNat).data.toList := by
    rw [MixIn.pairOf, Merkle.word_bytes]
  rw [hp, Merkle.sha_pair root (Ssz.uintBytes 32 v.toNat)] at hret
  exact hret

/-- `List`-kind roots: the root of a byte list is the two procedures in sequence.  With `root`
the result of `ssz_hash_tree_root_bytes` (`hash_tree_root_packed` at the capacity of the
limit) and the length mixed in by `ssz_mix_in_length`, the result is `Ssz.hashTreeRoot`. -/
theorem hash_tree_root_byteList (limit : Nat) (data root : ByteArray) (h : data.size ≤ limit)
    (hn : data.size < 2 ^ 64)
    (hr : Ssz.merkleizeBoundedUnchecked (Ssz.packBytes data)
      (some (Ssz.chunksForBytes limit)) = .ok root) :
    Ssz.hashTreeRoot (.byteList limit) (.bytes data) =
      .ok (Ssz.mixIn root (Ssz.uintBytes 32 data.size)) :=
  Merkle.byteList_root limit data root h hn hr

end SszAsm.Lib
