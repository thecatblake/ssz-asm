import SszAsm.Sha.Pair
import SszAsm.SpecRoot
import SszAsm.CopyRoot

/-!
# `hash_tree_root` for `Bytes32` and `Checkpoint`

    void ssz_hash_tree_root_bytes32(uint8_t out[32], const uint8_t in[32]);
    void ssz_hash_tree_root_checkpoint(uint8_t out[32], const struct checkpoint *in);

A `Bytes32` is one chunk and is its own root.  A `Checkpoint` has two chunks, the epoch padded
with zeros to 32 bytes and the root, and its `hash_tree_root` is the SHA-256 of the two.  The
procedure reads the two chunks straight from the 40-byte value: no padded copy is made.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Serialization
open EthLib.Cryptography.Hash

namespace SszAsm.Root

open SszAsm.Sha

/-! ## `Bytes32` -/

/-- `ssz_hash_tree_root_bytes32` writes `Ssz.hashTreeRoot` of a `Bytes32`. -/
theorem bytes32_spec [WellFormedLayout CopyRoot.ssz_hash_tree_root_bytes32] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec CopyRoot.ssz_hash_tree_root_bytes32 (some "ssz_hash_tree_root_bytes32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ data.size = 32)
      (fun t s => ∃ root,
        Ssz.hashTreeRoot bytes32T (.bytes data) = .ok root ∧
        SysV.Ret 0 (Eq (root.data.toList.At out) ⋆
          (Eq ((reprBytes32 data).At inp) ⋆ R)) ra t s) :=
  callSpec_conseq
    (CopyRoot.ssz_hash_tree_root_bytes32_copy out inp old (reprBytes32 data) R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hold, hdata⟩ =>
      ⟨hcall, hrdi, hrsi, hold, by rw [reprBytes32, Array.length_toList]; exact hdata⟩)
    (fun _ _ ⟨_, _, _, _, hdata⟩ ⟨hret, _⟩ => ⟨data, hashTreeRoot_bytes32 hdata, hret⟩)

/-! ## `Checkpoint` -/

/-- Little-endian zero bytes on top do not change a number. -/
theorem ofBytes_append_zeros (l : List UInt8) (n : Nat) :
    Int.ofBytes (l ++ List.replicate n 0) = Int.ofBytes l := by
  induction l with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.nil_append, List.replicate_succ, Int.ofBytes, List.foldr] at ih ⊢
      rw [ih]; rfl
  | cons b l ih =>
    simp only [List.cons_append, Int.ofBytes, List.foldr] at ih ⊢
    rw [ih]

theorem ofBytes_bounds (l : List UInt8) : 0 ≤ Int.ofBytes l ∧ Int.ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => exact ⟨Int.le_refl _, by decide⟩
  | cons b l ih =>
    have hb := b.toNat_lt
    simp only [Int.ofBytes, List.foldr, List.length_cons] at ih ⊢
    rw [Int.pow_succ]
    omega

/-- A quadword load zero-extended to 128 bits is the load of the eight bytes followed by eight
zero bytes. -/
theorem movq_load (e : List UInt8) (he : e.length = 8) :
    BitVec.setWidth 128 (BitVec.ofInt 64 (Int.ofBytes e)) =
      BitVec.ofInt 128 (Int.ofBytes (e ++ List.replicate 8 0)) := by
  have hb := ofBytes_bounds e
  rw [he] at hb
  rw [ofBytes_append_zeros]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

theorem list8 (l : List UInt8) (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- Sixteen zero bytes are four zero words. -/
theorem zero_chunk :
    (BitVec.ofInt 128 (Int.ofBytes (List.replicate 16 0))).shuffleBytes (w := .W128)
      (kvec maskC0 maskC1) = 0#128 := by
  decide +kernel

/-- `ssz_hash_tree_root_checkpoint`. -/
abbrev checkpoint : Program := .label "ssz_hash_tree_root_checkpoint" :: hashBody loadCheckpoint

set_option maxHeartbeats 1000000 in
/-- The procedure hashes the 64 bytes `e ‖ 0²⁴ ‖ r` given the 40 bytes `e ‖ r`. -/
theorem checkpoint_hash [WellFormedLayout checkpoint] (out inp : BitVec 64)
    (dst e r : List UInt8) (msg : ByteArray) (R : Mem 64 → Prop) (ra : Int64)
    (hmsg : msg.data.toList = e ++ (List.replicate 24 0 ++ r)) :
    CallSpec checkpoint (some "ssz_hash_tree_root_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq ((e ++ r).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        dst.length = 32 ∧ e.length = 8 ∧ r.length = 32)
      (fun t s =>
        SysV.Ret 0 (Eq ((sha256 msg).data.toList.At out) ⋆ (Eq ((e ++ r).At inp) ⋆ R)) ra t s) := by
  by_cases hlen : e.length = 8 ∧ r.length = 32
  rotate_left
  · exact Kraken.CallSpec.with_entry (fun t ht => absurd ht.2.2.2.2 hlen)
  obtain ⟨he, hr⟩ := hlen
  have hsize : msg.size = 64 := by
    have := congrArg List.length hmsg
    rw [Array.length_toList, List.length_append, List.length_append, List.length_replicate,
      he, hr] at this
    exact this
  have hw : 0 + Sha256.BLOCK_SIZE_BYTES ≤ msg.size := by rw [hsize]; decide
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := list8 e he
  have c0 := block_chunk msg hsize 0 (by decide) hw
  have c1 := block_chunk msg hsize 1 (by decide) hw
  have c2 := block_chunk msg hsize 2 (by decide) hw
  have c3 := block_chunk msg hsize 3 (by decide) hw
  rw [hmsg] at c0 c1 c2 c3
  refine Kraken.CallSpec.with_entry (CallSpec.cons_label (fun {_} => ?_)
    (labelClosed_of_usedLabels (hashBody_usedLabels loadCheckpoint_usedLabels)))
  have hb := hashBody_spec loadCheckpoint loadCheckpoint_usedLabels
    (fun s => s.regs.rsi.toBitVec = inp ∧ s.zmms.get (.xmm .mm8) = kvec maskC0 maskC1 ∧
      (∃ F, s.dmem =⋆ Eq ([x0, x1, x2, x3, x4, x5, x6, x7].At inp) ⋆ F) ∧
      Mem.loadInt s.dmem (inp + 8#64) 16 = some (Int.ofBytes (r.take 16)) ∧
      Mem.loadInt s.dmem (inp + 24#64) 16 = some (Int.ofBytes ((r.drop 16).take 16)))
    (fun s => s.regs.rsi.toBitVec = inp ∧
      (∃ F, s.dmem =⋆ Eq ([x0, x1, x2, x3, x4, x5, x6, x7].At inp) ⋆ F) ∧
      Mem.loadInt s.dmem (inp + 8#64) 16 = some (Int.ofBytes (r.take 16)) ∧
      Mem.loadInt s.dmem (inp + 24#64) 16 = some (Int.ofBytes ((r.drop 16).take 16)))
    (Sha256.Window.ofBlock msg 0 hw)
    (by
      rintro L s ⟨hrsi, hm, ⟨F, hF⟩, h2, h3⟩
      have h := loadCheckpoint_spec inp (kvec maskC0 maskC1) [x0, x1, x2, x3, x4, x5, x6, x7]
        (Int.ofBytes (r.take 16)) (Int.ofBytes ((r.drop 16).take 16)) F
      have d0 : (BitVec.ofInt 128 (Int.ofBytes ([x0, x1, x2, x3, x4, x5, x6, x7] ++
          List.replicate 8 0))).shuffleBytes (w := .W128) (kvec maskC0 maskC1) =
          words (Sha256.Window.ofBlock msg 0 hw).w0 (Sha256.Window.ofBlock msg 0 hw).w1
            (Sha256.Window.ofBlock msg 0 hw).w2 (Sha256.Window.ofBlock msg 0 hw).w3 := c0
      have d1 : (BitVec.ofInt 128 (Int.ofBytes (List.replicate 16 0))).shuffleBytes (w := .W128)
          (kvec maskC0 maskC1) =
          words (Sha256.Window.ofBlock msg 0 hw).w4 (Sha256.Window.ofBlock msg 0 hw).w5
            (Sha256.Window.ofBlock msg 0 hw).w6 (Sha256.Window.ofBlock msg 0 hw).w7 := c1
      have d2 : (BitVec.ofInt 128 (Int.ofBytes (r.take 16))).shuffleBytes (w := .W128)
          (kvec maskC0 maskC1) =
          words (Sha256.Window.ofBlock msg 0 hw).w8 (Sha256.Window.ofBlock msg 0 hw).w9
            (Sha256.Window.ofBlock msg 0 hw).w10 (Sha256.Window.ofBlock msg 0 hw).w11 := c2
      have d3 : (BitVec.ofInt 128 (Int.ofBytes ((r.drop 16).take 16))).shuffleBytes (w := .W128)
          (kvec maskC0 maskC1) =
          words (Sha256.Window.ofBlock msg 0 hw).w12 (Sha256.Window.ofBlock msg 0 hw).w13
            (Sha256.Window.ofBlock msg 0 hw).w14 (Sha256.Window.ofBlock msg 0 hw).w15 := c3
      rw [zero_chunk] at d1
      rw [movq_load _ rfl, d0, d1, d2, d3] at h
      exact h L s ⟨hrsi, hm, hF, rfl, h2, h3⟩)
    (fun t s ⟨hrsi, ⟨F, hF⟩, h2, h3⟩ hk hm =>
      ⟨by rw [hk.rsi]; exact hrsi, hm, ⟨F, by rw [hk.dmem]; exact hF⟩,
        by rw [hk.dmem]; exact h2, by rw [hk.dmem]; exact h3⟩)
    out dst (Eq (([x0, x1, x2, x3, x4, x5, x6, x7] ++ r).At inp) ⋆ R) ra
  refine callSpec_conseq hb ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, hdst, -, -⟩
    refine ⟨hcall, hrdi, hdst, hrsi, ?_⟩
    obtain ⟨-, -, hmem⟩ := hcall
    simp only [Owned.zero, emp_sep] at hmem
    have hm := rot3 hmem
    have hl : ([x0, x1, x2, x3, x4, x5, x6, x7] ++ r).length = 40 := by
      rw [List.length_append, hr]; rfl
    have hm2 := hm
    rw [Mem.At_append_sep _ _ inp (by rw [hr, List.length_cons]; simp), sep_assoc] at hm2
    exact ⟨⟨_, hm2⟩, loadInt_slice 8 16 hm (by rw [hl]; decide) (by rw [hl]; decide),
      loadInt_slice 24 16 hm (by rw [hl]; decide) (by rw [hl]; decide)⟩
  · rintro t s - hret
    rw [← hash_of_size_64 msg hsize] at hret
    exact hret

/-- `ssz_hash_tree_root_checkpoint` writes `Ssz.hashTreeRoot` of a `Checkpoint`. -/
theorem checkpoint_spec [WellFormedLayout checkpoint] (out inp : BitVec 64)
    (old : List UInt8) (epoch : Nat) (root : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec checkpoint (some "ssz_hash_tree_root_checkpoint") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        old.length = 32 ∧ epoch < 2 ^ 64 ∧ root.size = 32)
      (fun t s => ∃ node,
        Ssz.hashTreeRoot checkpointT (checkpointV epoch root) = .ok node ∧
        SysV.Ret 0 (Eq (node.data.toList.At out) ⋆
          (Eq ((reprCheckpoint epoch root).At inp) ⋆ R)) ra t s) := by
  have hmsg : ((Ssz.uintBytes 8 epoch ++ zeros 24) ++ root).data.toList =
      reprUint64 epoch ++ (List.replicate 24 0 ++ reprBytes32 root) := by
    rw [ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append,
      ← natToBytes_eq_uintBytes, List.append_assoc]
    rfl
  refine callSpec_conseq
    (checkpoint_hash out inp old (reprUint64 epoch) (reprBytes32 root) _ R ra hmsg)
    (fun _ ⟨hcall, hrdi, hrsi, hold, _, hroot⟩ =>
      ⟨hcall, hrdi, hrsi, hold, Nat.toBytes_length _ _,
        by rw [reprBytes32, Array.length_toList]; exact hroot⟩)
    (fun _ _ ⟨_, _, _, _, hepoch, hroot⟩ hret =>
      ⟨_, hashTreeRoot_checkpoint hepoch hroot, hret⟩)

end SszAsm.Root
