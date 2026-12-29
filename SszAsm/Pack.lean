import SszAsm.Merkle.Spec
import SszAsm.Types
import EthLib.Serialization.Proofs.Ssz.Codec.RootKinds

/-!
# Packing bytes into nodes

`ssz_hash_tree_root_bytes` lays its input out as nodes: the bytes, then zeros up to a multiple
of 32.  These are the nodes `Ssz.packBytes` makes, so the root it writes is the root the
specification gives to a byte vector, a byte list or a wide integer.
-/

open EthLib.Serialization
open EthLib.Serialization.Ssz
open EthLib.Cryptography.Hash

namespace SszAsm.Merkle

/-- Byte `k` of node `j`. -/
theorem flat_get : ∀ (L : List ByteArray), All32 L → ∀ (j k : Nat) (hj : j < L.length),
    k < 32 → (flat L)[32 * j + k]? = (toL L[j])[k]? := by
  intro L
  induction L with
  | nil => intro _ j k hj; exact absurd hj (Nat.not_lt_zero _)
  | cons c cs ih =>
    intro h j k hj hk
    have hc : (toL c).length = 32 := toL_length (h c (List.mem_cons_self ..))
    cases j with
    | zero =>
      rw [flat, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hc]; exact hk)]
      rfl
    | succ j =>
      rw [flat, List.getElem?_append_right (by rw [hc]; omega), hc,
        show 32 * (j + 1) + k - 32 = 32 * j + k by omega,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j k (Nat.lt_of_succ_lt_succ hj) hk]
      rfl

theorem all32_packBytes (data : ByteArray) : All32 (packBytes data).toList := by
  intro c hc
  exact packBytes_mem_size data c (Array.mem_toList_iff.mp hc)

theorem size_le_packBytes (data : ByteArray) : data.size ≤ 32 * (packBytes data).size := by
  rw [packBytes_size, Nat.ceilDiv]
  show data.size ≤ 32 * ((data.size + 32 - 1) / 32)
  omega

/-- The nodes of `Ssz.packBytes` are the bytes followed by zeros. -/
theorem flat_packBytes (data : ByteArray) :
    flat (packBytes data).toList =
      data.data.toList ++ List.replicate (32 * (packBytes data).size - data.size) 0 := by
  have hall := all32_packBytes data
  have hle := size_le_packBytes data
  have hds : data.data.size = data.size := rfl
  have hlen : (flat (packBytes data).toList).length = 32 * (packBytes data).size := by
    rw [flat_length hall, Array.length_toList]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 32 * (packBytes data).size
  · have hj : i / 32 < (packBytes data).size := by omega
    have hk : i % 32 < 32 := Nat.mod_lt _ (by decide)
    have hik : 32 * (i / 32) + i % 32 = i := Nat.div_add_mod i 32
    have hsz := packBytes_chunk_size data (i / 32) hj
    have hsz' : (packBytes data)[i / 32].size = 32 := hsz
    rw [← hik, flat_get _ hall (i / 32) (i % 32) (by rw [Array.length_toList]; exact hj) hk, hik]
    rw [Array.getElem_toList]
    rw [show (toL (packBytes data)[i / 32])[i % 32]? =
      some ((packBytes data)[i / 32][i % 32]'(by rw [hsz']; exact hk)) from
        List.getElem?_eq_getElem (by rw [toL_length hsz']; exact hk)]
    by_cases hp : i < data.size
    · rw [List.getElem?_append_left (by rw [Array.length_toList]; exact hp),
        packBytes_get data (i / 32) (i % 32) hj hk
          (by show i / 32 * 32 + i % 32 < data.size; omega)]
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hp)]
      congr 1
      show data[i / 32 * 32 + i % 32] = data[i]
      congr 1
      omega
    · rw [List.getElem?_append_right (by rw [Array.length_toList]; omega),
        packBytes_padding data (i / 32) (i % 32) hj hk
          (by show data.size ≤ i / 32 * 32 + i % 32; omega)]
      rw [List.getElem?_replicate, if_pos (by rw [Array.length_toList]; omega)]
  · rw [List.getElem?_eq_none (by rw [hlen]; omega),
      List.getElem?_eq_none (by
        rw [List.length_append, List.length_replicate, Array.length_toList]; omega)]

/-- The work buffer once the nodes are laid out: the scratch area, the bytes followed by
zeros, and the rest. -/
theorem put_put (buf src : List UInt8) (cnt : Nat) (hsrc : src.length ≤ 32 * cnt)
    (hbuf : 64 + 32 * cnt ≤ buf.length) :
    put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src =
      buf.take 64 ++ ((src ++ List.replicate (32 * cnt - src.length) 0) ++
        buf.drop (64 + 32 * cnt)) := by
  have hA : (buf.take 64).length = 64 := by rw [List.length_take]; omega
  have h1 : put buf 64 (List.replicate (32 * cnt) 0) =
      buf.take 64 ++ (List.replicate (32 * cnt) 0 ++ buf.drop (64 + 32 * cnt)) := by
    rw [put, List.length_replicate]
  rw [h1, put, List.take_left' hA, List.drop_append,
    List.drop_of_length_le (by rw [hA]; omega), List.nil_append, hA, Nat.add_sub_cancel_left,
    List.drop_append, List.drop_replicate, List.length_replicate, Nat.sub_eq_zero_of_le hsrc,
    List.drop_zero, List.append_assoc]

/-- The root `ssz_merkleize` leaves in the buffer laid out from the bytes of `chunks`. -/
theorem laid_root (buf src : List UInt8) (chunks : Array ByteArray) (dep : Nat)
    (hcs : All32 chunks.toList) (hn : 1 ≤ chunks.size) (hsrc : src.length ≤ 32 * chunks.size)
    (hflat : flat chunks.toList = src ++ List.replicate (32 * chunks.size - src.length) 0)
    (hbuf : 64 + 32 * (chunks.size + 1) ≤ buf.length) :
    slice (run (put (put (put buf 64 (List.replicate (32 * chunks.size) 0)) 64 src) 0
      (List.replicate 64 0)) chunks.size dep) 64 32 = toL (subtreeAt chunks dep 0) := by
  rw [put_put buf src chunks.size hsrc (by omega), ← hflat]
  exact run_root chunks (buf.take 64) (buf.drop (64 + 32 * chunks.size)) dep
    (by rw [List.length_take]; omega) hcs hn (by rw [List.length_drop]; omega)

/-! ## The length word -/

theorem toBytes_zero : ∀ b : Nat, Nat.toBytes b 0 = List.replicate b 0 := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.toBytes, Nat.zero_div, ih, List.replicate_succ]
    rfl

theorem toBytes_add : ∀ (a b n : Nat),
    Nat.toBytes (a + b) n = Nat.toBytes a n ++ Nat.toBytes b (n / 256 ^ a) := by
  intro a
  induction a with
  | zero => intro b n; simp [Nat.toBytes]
  | succ a ih =>
    intro b n
    rw [show a + 1 + b = (a + b) + 1 by omega, Nat.toBytes, Nat.toBytes, ih, List.cons_append,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The 32 bytes written after the root are the length as the specification mixes it in. -/
theorem word_bytes (v : UInt64) :
    Int.toBytes 8 v.toBitVec.toInt ++ List.replicate 24 0 =
      (Ssz.uintBytes 32 v.toNat).data.toList := by
  have h8 := toBytes_toInt_eq_uintBytes (k := 8) v.toBitVec
  rw [h8, ← natToBytes_eq_uintBytes, ← natToBytes_eq_uintBytes,
    show (32 : Nat) = 8 + 24 from rfl, toBytes_add,
    Nat.div_eq_of_lt (by have := v.toBitVec.isLt; exact this), toBytes_zero]
  rfl

theorem lengthWord_ok (n : Nat) (h : n < 2 ^ 64) : lengthWord n = .ok (Ssz.uintBytes 32 n) := by
  have : ¬ 2 ^ bitsPerChunk ≤ n := by
    have : (2 : Nat) ^ 64 ≤ 2 ^ bitsPerChunk := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  simp [lengthWord, this, bytesPerChunk]
  try rfl

/-- The root of a byte list from the two results the procedures give. -/
theorem byteList_root (limit : Nat) (data root : ByteArray) (h : data.size ≤ limit)
    (hn : data.size < 2 ^ 64)
    (hr : merkleizeBoundedUnchecked (packBytes data) (some (chunksForBytes limit)) = .ok root) :
    Ssz.hashTreeRoot (.byteList limit) (.bytes data) =
      .ok (mixIn root (Ssz.uintBytes 32 data.size)) := by
  rw [Ssz.hashTreeRoot_byteList limit data h, lengthWord_ok _ hn, hr]
  rfl

end SszAsm.Merkle
