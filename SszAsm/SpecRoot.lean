import SszAsm.Spec
import EthLib.Serialization.Proofs.Ssz.Codec.RootKinds
import EthLib.Serialization.Proofs.Ssz.Codec.Summary

/-!
# EthLib's SSZ `hashTreeRoot`, evaluated at the types this library implements

Nothing here restates the specification: each lemma evaluates
`EthLib.Serialization.Ssz.hashTreeRoot` at one concrete type. SHA-256 stays symbolic.
-/

open EthLib.Serialization

namespace SszAsm

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A non-empty byte string no wider than a node packs into one node, zero-padded on the right. -/
theorem packBytes_small {data : ByteArray} (pos : 0 < data.size) (le : data.size ≤ 32) :
    Ssz.packBytes data = #[data ++ zeros (32 - data.size)] := by
  have size : (Ssz.packBytes data).size = 1 := by
    rw [Ssz.packBytes_size]; unfold Nat.ceilDiv Ssz.bytesPerChunk; omega
  have whole : data.extract 0 32 = data := by
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    apply Array.ext
    · simp only [Array.size_extract, ByteArray.size_data]; omega
    · intro i h1 h2
      simp
  apply Array.ext
  · simp [size]
  · intro i inside _
    obtain rfl : i = 0 := by omega
    simp [Ssz.packBytes, whole, zeros]
    unfold Ssz.bytesPerChunk
    omega

/-- The root of the one-node tree over a single node is that node. -/
theorem merkleize_one (chunk : ByteArray) :
    Ssz.merkleizeBoundedUnchecked #[chunk] (some 1) = .ok chunk := by
  have flat : Ssz.depthFor 1 = 0 := Ssz.depthFor_pow 0
  simp only [Ssz.merkleizeBoundedUnchecked_eq, flat, Ssz.subtreeAt_eq, Ssz.padded,
    Array.size_singleton, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- The root of the two-node tree is the hash of the two nodes, left then right. -/
theorem merkleize_two (left right : ByteArray) :
    Ssz.merkleizeBoundedUnchecked #[left, right] (some 2) =
      .ok (EthLib.Cryptography.Hash.sha256 (left ++ right)) := by
  have deep : Ssz.depthFor 2 = 1 := Ssz.depthFor_pow 1
  simp only [Ssz.merkleizeBoundedUnchecked_eq, deep, Ssz.subtreeAt_eq, Ssz.padded,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- A basic value whose encoding fits one node: the root is the encoding, zero-padded. -/
theorem hashTreeRoot_fixedLeaf {shape : Ssz.Desc} {value : Ssz.Value} {bytes : ByteArray}
    (basic : shape.isBasic = true) (encoded : Ssz.serialize shape value = .ok bytes)
    (pos : 0 < bytes.size) (le : bytes.size ≤ 32) :
    Ssz.hashTreeRoot shape value = .ok (bytes ++ zeros (32 - bytes.size)) := by
  have layout : Ssz.merkleLayout shape value = Ssz.fixedLeaf shape value := by
    cases shape <;> first | rfl | simp [Ssz.Desc.isBasic] at basic
  rw [Ssz.hashTreeRoot_unfold, layout]
  simp only [Ssz.fixedLeaf, encoded, packBytes_small pos le, Ssz.MerkleLayout.packing,
    Ssz.leafChunks, Ssz.finishLayout, Array.size_singleton, merkleize_one,
    Bind.bind, Except.bind, pure, Except.pure]

theorem hashTreeRoot_uint {k n : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) (h : n < 2 ^ (8 * k)) :
    Ssz.hashTreeRoot (.uint k) (.uint n) = .ok (Ssz.uintBytes k n ++ zeros (32 - k)) := by
  have size : (Ssz.uintBytes k n).size = k := Ssz.uintBytes_size k n
  have := hashTreeRoot_fixedLeaf (shape := .uint k) (value := .uint n) rfl (serialize_uint h)
    (by omega) (by omega)
  rwa [size] at this

theorem hashTreeRoot_bool (b : Bool) :
    Ssz.hashTreeRoot .bool (.bool b) = .ok (ByteArray.mk #[if b then 1 else 0] ++ zeros 31) :=
  hashTreeRoot_fixedLeaf (shape := .bool) (value := .bool b) rfl (serialize_bool b)
    (by show (0 : Nat) < 1; omega) (by show (1 : Nat) ≤ 32; omega)

theorem hashTreeRoot_bytes32 {data : ByteArray} (h : data.size = 32) :
    Ssz.hashTreeRoot bytes32T (.bytes data) = .ok data :=
  Ssz.hashTreeRoot_chunk h

theorem hashTreeRoot_checkpoint {epoch : Nat} {root : ByteArray}
    (he : epoch < 2 ^ 64) (hr : root.size = 32) :
    Ssz.hashTreeRoot checkpointT (checkpointV epoch root) =
      .ok (EthLib.Cryptography.Hash.sha256 ((Ssz.uintBytes 8 epoch ++ zeros 24) ++ root)) := by
  rw [checkpointT, checkpointV, Ssz.hashTreeRoot_container _ _ _ rfl]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil,
    hashTreeRoot_uint (k := 8) (by decide) he, hashTreeRoot_bytes32 hr,
    Bind.bind, Except.bind, pure, Except.pure, List.length_cons, List.length_nil]
  exact merkleize_two _ _

end SszAsm
