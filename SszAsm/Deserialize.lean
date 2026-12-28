import SszAsm.Common
import SszAsm.Spec
import SszAsm.Copy

/-!
# `deserialize` for the fixed-size SSZ types

Each procedure follows the System V AMD64 ABI:

    int ssz_deserialize_T(T *out /* rdi */, const uint8_t *in /* rsi */, size_t len /* rdx */);

It returns 0 and writes the decoded value to `out` exactly when
`EthLib.Serialization.Ssz.deserialize` accepts the `len` input bytes; otherwise it returns 1
and leaves `out` untouched.  Both directions are part of each theorem: the postcondition is a
`match` on the result of the specification.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Serialization

namespace SszAsm.Deserialize

/-- `ssz_deserialize_uint64` decides and computes `Ssz.deserialize (uint64)`. -/
theorem uint64_spec [WellFormedLayout Copy.ssz_deserialize_uint64] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Copy.ssz_deserialize_uint64 (some "ssz_deserialize_uint64") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 8)
      (fun t s =>
        match Ssz.deserialize (.uint 8) data with
        | .ok value => ∃ n, value = .uint n ∧
            SysV.Ret 0 (Eq ((reprUint64 n).At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (Copy.ssz_deserialize_uint64_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 8
  · obtain ⟨n, -, hread, hrepr⟩ := deserialize_uint64 hsize
    rw [hread]
    rw [if_pos hsize] at hret hrax
    exact ⟨n, rfl, by rw [← hrepr]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size uint64T_wellFormed rfl hsize
    rw [hread]
    rw [if_neg hsize] at hret hrax
    exact ⟨hret, hrax⟩

/-- `ssz_deserialize_bytes32` decides and computes `Ssz.deserialize (ByteVector[32])`. -/
theorem bytes32_spec [WellFormedLayout Copy.ssz_deserialize_bytes32] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Copy.ssz_deserialize_bytes32 (some "ssz_deserialize_bytes32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 32)
      (fun t s =>
        match Ssz.deserialize bytes32T data with
        | .ok value => ∃ root, value = .bytes root ∧
            SysV.Ret 0 (Eq ((reprBytes32 root).At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (Copy.ssz_deserialize_bytes32_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 32
  · rw [deserialize_bytes32 hsize]
    rw [if_pos hsize] at hret hrax
    exact ⟨data, rfl, hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size bytes32T_wellFormed rfl hsize
    rw [hread]
    rw [if_neg hsize] at hret hrax
    exact ⟨hret, hrax⟩

/-- `ssz_deserialize_checkpoint` decides and computes `Ssz.deserialize` of `Checkpoint`. -/
theorem checkpoint_spec [WellFormedLayout Copy.ssz_deserialize_checkpoint] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Copy.ssz_deserialize_checkpoint (some "ssz_deserialize_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 40)
      (fun t s =>
        match Ssz.deserialize checkpointT data with
        | .ok value => ∃ epoch root, value = checkpointV epoch root ∧
            SysV.Ret 0 (Eq ((reprCheckpoint epoch root).At out) ⋆
              (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (Copy.ssz_deserialize_checkpoint_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 40
  · obtain ⟨epoch, root, -, -, hread, hrepr⟩ := deserialize_checkpoint hsize
    rw [hread]
    rw [if_pos hsize] at hret hrax
    exact ⟨epoch, root, rfl, by rw [← hrepr]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size checkpointT_wellFormed rfl hsize
    rw [hread]
    rw [if_neg hsize] at hret hrax
    exact ⟨hret, hrax⟩

end SszAsm.Deserialize
