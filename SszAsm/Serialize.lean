import SszAsm.Common
import SszAsm.Spec
import SszAsm.Copy

/-!
# `serialize` for the basic SSZ types

Each procedure follows the System V AMD64 ABI:

    size_t ssz_serialize_T(uint8_t *out /* rdi */, T value /* rsi */);

It writes the SSZ encoding of `value` to `out` and returns the number of bytes written.
Each theorem states that the bytes written are exactly `EthLib.Serialization.Ssz.serialize`.

`Bytes32` and `Checkpoint` are passed by pointer:

    size_t ssz_serialize_bytes32(uint8_t *out, const uint8_t in[32]);
    size_t ssz_serialize_checkpoint(uint8_t *out, const struct checkpoint *in);
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Serialization

namespace SszAsm.Serialize

def uint8 : Program := ⸨prog|
ssz_serialize_uint8:
  movb %sil, (%rdi)
  movl $1, %eax
  ret
⸩

def uint16 : Program := ⸨prog|
ssz_serialize_uint16:
  movw %si, (%rdi)
  movl $2, %eax
  ret
⸩

def uint32 : Program := ⸨prog|
ssz_serialize_uint32:
  movl %esi, (%rdi)
  movl $4, %eax
  ret
⸩

def uint64 : Program := ⸨prog|
ssz_serialize_uint64:
  movq %rsi, (%rdi)
  movl $8, %eax
  ret
⸩

def bool : Program := ⸨prog|
ssz_serialize_bool:
  movb %sil, (%rdi)
  movl $1, %eax
  ret
⸩

/-- The specification shared by the `uintN` serializers: `k` is the byte width `N / 8`. -/
abbrev UintSpec (p : Program) [WellFormedLayout p] (entry : Label) (k : Nat)
    (h : entry ∈ Kraken.Program.labels p) : Prop :=
  ∀ (out : BitVec 64) (old : List UInt8) (n : Nat) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p (some entry) ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        -- The value is the low `8k` bits of `rsi`; the ABI leaves the bits above unspecified.
        t.regs.rsi.toNat % 2 ^ (8 * k) = n ∧ old.length = k)
      (fun t s => ∃ bytes,
        Ssz.serialize (.uint k) (.uint n) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) h

/-- Proof script shared by the `uintN` serializers. -/
macro "ser_uint" k:num v:term : tactic => `(tactic| (
  intro out old n R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hlen⟩
  simp only [Owned.zero, emp_sep] at hmem
  have hmem' : t.dmem =⋆ Eq (old.At t.regs.rdi.toBitVec) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rw [hrdi]; ecancel
  have hv : (($v : UInt64 → BitVec (8 * $k)) t.regs.rsi).toNat = n := by
    rw [← hrsi]; simp
  have hst := Mem.storeInt_sep _ $k old _ _ ⟨hmem', hlen⟩
    (($v : UInt64 → BitVec (8 * $k)) t.regs.rsi).toInt
  rw [sep_comm_l, toBytes_toInt_eq_uintBytes, hv] at hst
  have hfits : Ssz.uintFits $k n = true := by
    rw [Ssz.uintFits_iff, ← hrsi]; exact Nat.mod_lt _ (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hmem'
  case h_len => exact hlen
  kstep 1
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hst
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  refine .done _ ⟨?_, Ssz.uintBytes $k n, ?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp [Ssz.serialize, hfits]
  · simp (config := { zetaDelta := true })
  · simp only [Owned.zero, emp_sep]
    rw [← hrdi]
    simp (config := { zetaDelta := true })
    exact Owned.intro hst (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [Ssz.uintBytes, ByteArray.size]
    rfl))

theorem uint8_spec [WellFormedLayout uint8] :
    UintSpec uint8 "ssz_serialize_uint8" 1 (by decide) := by ser_uint 1 (fun r => BitVec.ofNat 8 r.toNat)

theorem uint16_spec [WellFormedLayout uint16] :
    UintSpec uint16 "ssz_serialize_uint16" 2 (by decide) := by ser_uint 2 (fun r => BitVec.ofNat 16 r.toNat)

theorem uint32_spec [WellFormedLayout uint32] :
    UintSpec uint32 "ssz_serialize_uint32" 4 (by decide) := by ser_uint 4 (fun r => BitVec.ofNat 32 r.toNat)

theorem uint64_spec [WellFormedLayout uint64] :
    UintSpec uint64 "ssz_serialize_uint64" 8 (by decide) := by ser_uint 8 (fun r => r.toBitVec)

/-- `ssz_serialize_bool` writes `Ssz.serialize .bool`.

The System V ABI passes a `bool` as 0 or 1 in the low byte of its register. -/
theorem bool_spec [WellFormedLayout bool] (out : BitVec 64) (old : List UInt8) (b : Bool)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec bool (some "ssz_serialize_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        t.regs.rsi.toNat % 2 ^ 8 = (if b then 1 else 0) ∧ old.length = 1)
      (fun t s => ∃ bytes,
        Ssz.serialize .bool (.bool b) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ R) ra t s ∧
        s.regs.rax.toNat = bytes.size) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hlen⟩
  simp only [Owned.zero, emp_sep] at hmem
  have hmem' : t.dmem =⋆ Eq (old.At t.regs.rdi.toBitVec) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rw [hrdi]; ecancel
  have hv : (BitVec.ofNat (8 * 1) t.regs.rsi.toNat).toNat = (if b then 1 else 0) := by
    rw [← hrsi]; simp
  have hst := Mem.storeInt_sep _ 1 old _ _ ⟨hmem', hlen⟩
    (BitVec.ofNat (8 * 1) t.regs.rsi.toNat).toInt
  rw [sep_comm_l, toBytes_toInt_eq_uintBytes, hv] at hst
  have hbytes : (Ssz.uintBytes 1 (if b then 1 else 0)).data.toList =
      (ByteArray.mk #[if b then 1 else 0]).data.toList := by
    cases b <;> rfl
  rw [hbytes] at hst
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hmem'
  case h_len => exact hlen
  kstep 1
  kstep
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hst
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  refine .done _ ⟨?_, _, serialize_bool b, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp only [Owned.zero, emp_sep]
    rw [← hrdi]
    simp (config := { zetaDelta := true })
    exact Owned.intro hst (Int.toBytes_length _ _)

/-- `ssz_serialize_bytes32` writes `Ssz.serialize (ByteVector[32])`. -/
theorem bytes32_spec [WellFormedLayout Copy.ssz_serialize_bytes32] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Copy.ssz_serialize_bytes32 (some "ssz_serialize_bytes32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ data.size = 32)
      (fun t s => ∃ bytes,
        Ssz.serialize bytes32T (.bytes data) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = bytes.size) :=
  callSpec_conseq (Copy.ssz_serialize_bytes32_copy out inp old (reprBytes32 data) R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hold, hdata⟩ =>
      ⟨hcall, hrdi, hrsi, hold, by rw [Array.length_toList]; exact hdata⟩)
    (fun _ _ ⟨_, _, _, _, hdata⟩ ⟨hret, hrax⟩ =>
      ⟨data, serialize_bytes32 hdata, hret, hrax.trans hdata.symm⟩)

/-- `ssz_serialize_checkpoint` writes `Ssz.serialize` of the `Checkpoint` container. -/
theorem checkpoint_spec [WellFormedLayout Copy.ssz_serialize_checkpoint] (out inp : BitVec 64)
    (old : List UInt8) (epoch : Nat) (root : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Copy.ssz_serialize_checkpoint (some "ssz_serialize_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 40 ∧ epoch < 2 ^ 64 ∧ root.size = 32)
      (fun t s => ∃ bytes,
        Ssz.serialize checkpointT (checkpointV epoch root) = .ok bytes ∧
        SysV.Ret 0 (Eq (bytes.data.toList.At out) ⋆
          (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = bytes.size) := by
  have hbytes : (Ssz.uintBytes 8 epoch ++ root).data.toList = reprCheckpoint epoch root := by
    rw [ByteArray.data_append, Array.toList_append, ← natToBytes_eq_uintBytes]
  refine callSpec_conseq
    (Copy.ssz_serialize_checkpoint_copy out inp old (reprCheckpoint epoch root) R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hold, _, hroot⟩ => ⟨hcall, hrdi, hrsi, hold, ?_⟩)
    (fun _ _ ⟨_, _, _, _, hepoch, hroot⟩ ⟨hret, hrax⟩ =>
      ⟨_, serialize_checkpoint hepoch hroot, by rw [hbytes]; exact hret, ?_⟩)
  · rw [List.length_append, Nat.toBytes_length, Array.length_toList]
    show 8 + root.size = 40
    omega
  · rw [hrax]
    have := congrArg List.length hbytes
    rw [Array.length_toList, List.length_append, Nat.toBytes_length, Array.length_toList] at this
    show 40 = (Ssz.uintBytes 8 epoch ++ root).data.size
    rw [this]
    show 40 = 8 + root.size
    omega

end SszAsm.Serialize
