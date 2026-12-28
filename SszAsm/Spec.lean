import EthLib.Serialization.Ssz.Codec.Serialize
import EthLib.Serialization.Ssz.Codec.Deserialize
import EthLib.Serialization.Proofs.Ssz.Codec.Canonicality
import Kraken.ToBytes

/-!
# The EthLib SSZ specification, evaluated at the types this library implements

Nothing here restates the specification: each lemma evaluates `EthLib.Serialization.Ssz`
at one concrete type, so that the assembly proofs can cite the result.
-/

open EthLib.Serialization

namespace SszAsm

/-- `Bytes32`, the SSZ type `ByteVector[32]`. -/
abbrev bytes32T : Ssz.Desc := .byteVector 32

/-- The consensus-layer `Checkpoint` container: `epoch : uint64`, `root : Bytes32`. -/
abbrev checkpointT : Ssz.Desc := .container ["epoch", "root"] [.uint 8, bytes32T]

/-- A `Checkpoint` value. -/
abbrev checkpointV (epoch : Nat) (root : ByteArray) : Ssz.Value :=
  .seq [.uint epoch, .bytes root]

theorem serialize_bool (b : Bool) :
    Ssz.serialize .bool (.bool b) = .ok ⟨#[if b then 1 else 0]⟩ := by
  simp [Ssz.serialize]

theorem serialize_uint {k n : Nat} (h : n < 2 ^ (8 * k)) :
    Ssz.serialize (.uint k) (.uint n) = .ok (Ssz.uintBytes k n) := by
  simp [Ssz.serialize, h]

theorem serialize_bytes32 {data : ByteArray} (h : data.size = 32) :
    Ssz.serialize bytes32T (.bytes data) = .ok data := by
  simp [Ssz.serialize, h, Ssz.bytesPerOffset]
  rfl

theorem serialize_checkpoint {epoch : Nat} {root : ByteArray}
    (he : epoch < 2 ^ 64) (hr : root.size = 32) :
    Ssz.serialize checkpointT (checkpointV epoch root) =
      .ok (Ssz.uintBytes 8 epoch ++ root) := by
  have hu : (Ssz.uintBytes 8 epoch).size = 8 := by simp [Ssz.uintBytes, ByteArray.size]
  simp [Ssz.serialize, Ssz.serializeFields, Ssz.serializeFieldsFrom, he, hr, Ssz.assembleStruct,
    Ssz.assemble, Ssz.headWidth, Ssz.headWidthFrom, Ssz.bodyWidth, Ssz.bodyWidthFrom,
    Ssz.headOfFrom, Ssz.bodiesOfFrom, Ssz.Desc.isFixed, hu, Ssz.bytesPerOffset,
    bind, Except.bind, pure, Except.pure, Ssz.Desc.fixedSize]
  exact ByteArray.empty_append

/-! ## Machine representations

How a value of each type sits in memory, stated without reference to SSZ. -/

/-- A `uint64_t`: eight bytes, least significant first. -/
abbrev reprUint64 (n : Nat) : List UInt8 := Nat.toBytes 8 n

/-- A `uint8_t[32]`. -/
abbrev reprBytes32 (data : ByteArray) : List UInt8 := data.data.toList

/-- `struct { uint64_t epoch; uint8_t root[32]; }`, which has no padding. -/
abbrev reprCheckpoint (epoch : Nat) (root : ByteArray) : List UInt8 :=
  reprUint64 epoch ++ reprBytes32 root

/-- Kraken's little-endian bytes of a natural number are EthLib's `uintBytes`. -/
theorem natToBytes_eq_uintBytes (k n : Nat) :
    Nat.toBytes k n = (Ssz.uintBytes k n).data.toList := by
  suffices h : Nat.toBytes k n = (EthLib.Base.ByteOrder.toLE k n).toList by
    simpa [Ssz.uintBytes, Vector.toList] using h
  induction k generalizing n with
  | zero => simp [Nat.toBytes, EthLib.Base.ByteOrder.toLE]
  | succ k ih =>
    have ih' := ih (n / 256)
    simp only [EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn] at ih' ⊢
    rw [Nat.toBytes, List.ofFn_succ, ih']
    congr 1
    · simp only [Nat.take, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · congr 1
      funext i
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem natOfBytes_lt (l : List UInt8) : Nat.ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons b bs ih =>
    rw [Nat.ofBytes_cons, List.length_cons, Nat.pow_succ]
    have := b.toNat_lt
    omega

/-! ## Decoding, through EthLib's own round-trip theorems -/

theorem bytes32T_wellFormed : bytes32T.wellFormed = .ok () := by rfl
theorem checkpointT_wellFormed : checkpointT.wellFormed = .ok () := by rfl
theorem uint64T_wellFormed : (Ssz.Desc.uint 8).wellFormed = .ok () := by rfl

/-- A fixed-size type refuses every input of another size. -/
theorem deserialize_error_of_size {shape : Ssz.Desc} {width : Nat} {data : ByteArray}
    (legal : shape.wellFormed = .ok ()) (fixed : shape.fixedSize = some width)
    (wrong : data.size ≠ width) : ∃ e, Ssz.deserialize shape data = .error e := by
  cases read : Ssz.deserialize shape data with
  | error e => exact ⟨e, rfl⟩
  | ok value =>
    exact absurd (Ssz.serialize_size_of_encoding legal fixed
      ((Ssz.serialize_iff_deserialize legal).mpr read)) wrong

theorem deserialize_uint64 {data : ByteArray} (h : data.size = 8) :
    ∃ n, n < 2 ^ 64 ∧ Ssz.deserialize (.uint 8) data = .ok (.uint n) ∧
      data.data.toList = reprUint64 n := by
  have hl : data.data.toList.length = 8 := by rw [Array.length_toList]; exact h
  refine ⟨Nat.ofBytes data.data.toList, ?_, ?_, ?_⟩
  · have := natOfBytes_lt data.data.toList; rw [hl] at this; exact this
  · apply Ssz.roundTrip_of_encoding uint64T_wellFormed
    rw [serialize_uint (by have := natOfBytes_lt data.data.toList; rw [hl] at this; exact this)]
    congr 1
    apply ByteArray.ext
    apply Array.ext'
    rw [← natToBytes_eq_uintBytes, Nat.toBytes_ofBytes 8 _ (by omega), List.take_of_length_le (by omega)]
  · rw [reprUint64, Nat.toBytes_ofBytes 8 _ (by omega), List.take_of_length_le (by omega)]

theorem deserialize_bytes32 {data : ByteArray} (h : data.size = 32) :
    Ssz.deserialize bytes32T data = .ok (.bytes data) :=
  Ssz.roundTrip_of_encoding bytes32T_wellFormed (serialize_bytes32 h)

theorem deserialize_checkpoint {data : ByteArray} (h : data.size = 40) :
    ∃ epoch root, epoch < 2 ^ 64 ∧ root.size = 32 ∧
      Ssz.deserialize checkpointT data = .ok (checkpointV epoch root) ∧
      data.data.toList = reprCheckpoint epoch root := by
  have hl : data.data.toList.length = 40 := by rw [Array.length_toList]; exact h
  have ht : (data.data.toList.take 8).length = 8 := by rw [List.length_take]; omega
  have hlt : Nat.ofBytes (data.data.toList.take 8) < 2 ^ 64 := by
    have := natOfBytes_lt (data.data.toList.take 8); rw [ht] at this; exact this
  have hroot : (ByteArray.mk (data.data.toList.drop 8).toArray).size = 32 := by
    show (data.data.toList.drop 8).toArray.size = 32
    rw [List.size_toArray, List.length_drop]; omega
  have hrepr : data.data.toList =
      reprCheckpoint (Nat.ofBytes (data.data.toList.take 8)) ⟨(data.data.toList.drop 8).toArray⟩ := by
    rw [reprCheckpoint, reprUint64, Nat.toBytes_ofBytes 8 _ (by omega),
      List.take_of_length_le (by omega)]
    exact (List.take_append_drop 8 _).symm
  refine ⟨Nat.ofBytes (data.data.toList.take 8), ⟨(data.data.toList.drop 8).toArray⟩, hlt,
    hroot, ?_, hrepr⟩
  apply Ssz.roundTrip_of_encoding checkpointT_wellFormed
  rw [serialize_checkpoint hlt hroot]
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_append, Array.toList_append, ← natToBytes_eq_uintBytes]
  exact hrepr.symm

end SszAsm
