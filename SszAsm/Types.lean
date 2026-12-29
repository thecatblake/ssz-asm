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
