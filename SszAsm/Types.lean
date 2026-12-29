import SszAsm.Spec

/-!
# Encodings of the types of any size

For a byte vector, a byte list and an unsigned integer of any width, `Ssz.serialize` returns
the bytes the value is held as.  These are the facts that make `ssz_serialize_bytes`, a copy,
the serialization of these types (`SszAsm.Lib.serialize_byteVector` and following).
-/

open EthLib.Serialization

namespace SszAsm

/-- A byte vector is its own encoding. -/
theorem serialize_byteVector {n : Nat} {data : ByteArray} (h : data.size = n)
    (hn : n < 2 ^ 32) : Ssz.serialize (.byteVector n) (.bytes data) = .ok data := by
  subst h
  have : ¬data.size ≥ 4294967296 := by omega
  simp [Ssz.serialize, Ssz.bytesPerOffset, this]
  try rfl

/-- A byte list within its limit is its own encoding. -/
theorem serialize_byteList {limit : Nat} {data : ByteArray} (h : data.size ≤ limit)
    (hn : data.size < 2 ^ 32) : Ssz.serialize (.byteList limit) (.bytes data) = .ok data := by
  have h1 : ¬data.size > limit := by omega
  have h2 : ¬data.size ≥ 4294967296 := by omega
  simp [Ssz.serialize, Ssz.bytesPerOffset, h1, h2]
  try rfl

end SszAsm

namespace SszAsm

/-! ## Decoding -/

theorem byteVector_wellFormed {n : Nat} (h : 0 < n) :
    (Ssz.Desc.byteVector n).wellFormed = .ok () := by
  simp [Ssz.Desc.wellFormed]
  try omega

theorem uint_wellFormed {w : Nat} (h : w = 16 ∨ w = 32) :
    (Ssz.Desc.uint w).wellFormed = .ok () := by
  rcases h with rfl | rfl <;> rfl

/-- A byte vector accepts every input of its length, as itself. -/
theorem deserialize_byteVector {n : Nat} {data : ByteArray} (h0 : 0 < n) (hn : n < 2 ^ 32)
    (h : data.size = n) : Ssz.deserialize (.byteVector n) data = .ok (.bytes data) :=
  Ssz.roundTrip_of_encoding (byteVector_wellFormed h0) (serialize_byteVector h hn)

/-- An unsigned integer of any width accepts every input of its width, as the number whose
little-endian bytes they are. -/
theorem deserialize_uintN {w : Nat} {data : ByteArray} (hw : (Ssz.Desc.uint w).wellFormed = .ok ())
    (h : data.size = w) :
    ∃ n, n < 2 ^ (8 * w) ∧ Ssz.deserialize (.uint w) data = .ok (.uint n) ∧
      Ssz.uintBytes w n = data := by
  have hl : data.data.toList.length = w := by rw [Array.length_toList]; exact h
  have hlt : Nat.ofBytes data.data.toList < 2 ^ (8 * w) := by
    have := natOfBytes_lt data.data.toList; rw [hl] at this
    rw [Nat.pow_mul]; exact this
  have henc : Ssz.uintBytes w (Nat.ofBytes data.data.toList) = data := by
    apply ByteArray.ext
    apply Array.ext'
    rw [← natToBytes_eq_uintBytes, Nat.toBytes_ofBytes w _ (by omega),
      List.take_of_length_le (by omega)]
  refine ⟨Nat.ofBytes data.data.toList, hlt, ?_, henc⟩
  apply Ssz.roundTrip_of_encoding hw
  rw [serialize_uint hlt, henc]

end SszAsm

namespace SszAsm

/-- A byte list accepts the inputs within its limit, as themselves. -/
theorem deserialize_byteList {limit : Nat} {data : ByteArray} (hn : data.size < 2 ^ 32)
    (h : data.size ≤ limit) : Ssz.deserialize (.byteList limit) data = .ok (.bytes data) := by
  have h1 : ¬ data.size ≥ 2 ^ (8 * Ssz.bytesPerOffset) := by
    simp [Ssz.bytesPerOffset]; omega
  have h2 : ¬ data.size > limit := by omega
  unfold Ssz.deserialize
  simp [h1, h2, bind, Except.bind, pure, Except.pure]
  try rfl

/-- A byte list refuses every input over its limit. -/
theorem deserialize_byteList_error {limit : Nat} {data : ByteArray} (h : limit < data.size) :
    ∃ e, Ssz.deserialize (.byteList limit) data = .error e := by
  unfold Ssz.deserialize
  by_cases h1 : data.size ≥ 2 ^ (8 * Ssz.bytesPerOffset)
  · exact ⟨_, by simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]; rfl⟩
  · exact ⟨_, by simp [h1, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]; rfl⟩

end SszAsm
