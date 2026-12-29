import SszAsm.Merkle.Walk

/-!
# `ssz_merkleize` against EthLib

The procedure's theorem in the terms of the SSZ specification: called on a buffer holding
`count ≥ 1` nodes, with the depth of the tree, it leaves in the first node the root of the
bounded tree over them, `Ssz.subtreeAt chunks depth 0` — which is what
`Ssz.merkleizeBoundedUnchecked chunks (some capacity)` returns at depth `depthFor capacity`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.SysV
open EthLib.Cryptography.Hash
open EthLib.Serialization
open EthLib.Serialization.Ssz

namespace SszAsm.Merkle

theorem run_length (d : Nat) : ∀ (n : Nat) (buf : List UInt8), 1 ≤ n →
    64 + 32 * (n + 1) ≤ buf.length → (run buf n d).length = buf.length := by
  induction d with
  | zero => intro n buf _ _; rfl
  | succ d ih =>
    intro n buf hn hlen
    have hlv := level_length hn hlen
    rw [run, ih _ _ (by omega) (by rw [hlv]; omega), hlv]

/-- An absent node and a zero node are the same leaf: a tree over no nodes can be computed
as the tree over one zero node. -/
theorem subtreeAt_zeroChunk (depth : Nat) :
    subtreeAt #[zeroChunk] depth 0 = subtreeAt #[] depth 0 := by
  rw [subtreeAt_zero_eq, subtreeAt_zero_eq]
  congr 1
  funext position
  cases position <;> simp [padded]

/-- The bounded tree of the specification, when the nodes fit the capacity. -/
theorem merkleize_some (chunks : Array ByteArray) (cap : Nat) (h : chunks.size ≤ cap) :
    merkleizeBoundedUnchecked chunks (some cap) = .ok (subtreeAt chunks (depthFor cap) 0) := by
  rw [merkleizeBoundedUnchecked_eq]
  simp only [show ¬cap < chunks.size by omega, ↓reduceIte, pure, Except.pure]

/-- Mixing in a length is hashing a pair of nodes. -/
theorem mixIn_eq_combine (root word : ByteArray) : mixIn root word = combine root word := rfl

/-- `void ssz_merkleize(uint8_t *work, size_t count, size_t depth)`: the root of the bounded
tree of the given depth over the `count` nodes at `work + 64`, left at `work + 64`. -/
theorem merkleize_root_spec [WellFormedLayout prog] (W : BitVec 64) (chunks : Array ByteArray)
    (S tail : List UInt8) (depth : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (hS : S.length = 64) (hcs : All32 chunks.toList) (hn : 1 ≤ chunks.size)
    (ht : 32 ≤ tail.length) (hl : 64 + 32 * chunks.size + tail.length < 2 ^ 64) :
    CallSpec prog (some "ssz_merkleize") ra
      (fun t => SysV.Call 48 (Eq ((S ++ (flat chunks.toList ++ tail)).At W) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = W ∧ t.regs.rsi.toNat = chunks.size ∧ t.regs.rdx.toNat = depth)
      (fun t s => ∃ S' tail', S'.length = 64 ∧
        tail'.length = 32 * (chunks.size - 1) + tail.length ∧
        SysV.Ret 48
          (Eq ((S' ++ (toL (subtreeAt chunks depth 0) ++ tail')).At W) ⋆ R) ra t s) := by
  have hfl : (flat chunks.toList).length = 32 * chunks.size := by
    rw [flat_length hcs, Array.length_toList]
  have hlen : (S ++ (flat chunks.toList ++ tail)).length = 64 + 32 * chunks.size + tail.length := by
    simp only [List.length_append, hfl, hS]; omega
  refine callSpec_conseq (merkleize_spec W (S ++ (flat chunks.toList ++ tail)) chunks.size depth
    R ra hn (by rw [hlen]; omega) (by rw [hlen]; exact hl)) (fun _ h => h) ?_
  intro t s _ hret
  have hz : (put (S ++ (flat chunks.toList ++ tail)) 0 (List.replicate 64 0)).length =
      64 + 32 * chunks.size + tail.length := by
    rw [put_length (by rw [List.length_replicate, hlen]; omega), hlen]
  have hrl := run_length depth chunks.size _ hn (by rw [hz]; omega)
  rw [hz] at hrl
  have hroot := run_root chunks S tail depth hS hcs hn ht
  generalize run (put (S ++ (flat chunks.toList ++ tail)) 0 (List.replicate 64 0))
    chunks.size depth = out at hret hrl hroot
  refine ⟨out.take 64, (out.drop 64).drop 32, by rw [List.length_take]; omega,
    by simp only [List.length_drop]; omega, ?_⟩
  rw [← hroot, slice, List.take_append_drop, List.take_append_drop]
  exact hret

end SszAsm.Merkle
