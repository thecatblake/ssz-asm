import SszAsm.Serialize
import SszAsm.Deserialize
import SszAsm.DeserializeSmall
import SszAsm.RootLeaf
import SszAsm.Root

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
  CopyRoot.ssz_hash_tree_root_bytes32 ++ Root.checkpoint ++ Sha.hashPair

/-- The entry points, exported as global symbols by `scripts/Emit.lean`. -/
def entries : List String :=
  ["ssz_serialize_uint8", "ssz_serialize_uint16", "ssz_serialize_uint32", "ssz_serialize_uint64",
   "ssz_serialize_bool", "ssz_serialize_bytes32", "ssz_serialize_checkpoint",
   "ssz_deserialize_uint8", "ssz_deserialize_uint16", "ssz_deserialize_uint32",
   "ssz_deserialize_uint64", "ssz_deserialize_bool", "ssz_deserialize_bytes32",
   "ssz_deserialize_checkpoint",
   "ssz_hash_tree_root_uint8", "ssz_hash_tree_root_uint16", "ssz_hash_tree_root_uint32",
   "ssz_hash_tree_root_uint64", "ssz_hash_tree_root_bool", "ssz_hash_tree_root_bytes32",
   "ssz_hash_tree_root_checkpoint", "ssz_hash_pair"]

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

end SszAsm.Lib
