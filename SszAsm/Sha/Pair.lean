import SszAsm.Sha.Hash
import SszAsm.Sha.Message

/-!
# `ssz_hash_pair`: SHA-256 of two 32-byte nodes

    void ssz_hash_pair(uint8_t out[32] /* rdi */, const uint8_t in[64] /* rsi */);

This is the hash of SSZ merkleization, `EthLib.Serialization.Ssz.combine`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Cryptography.Hash

namespace SszAsm.Sha

/-- Reading `n` bytes from the middle of a region. -/
theorem loadInt_slice {m : Mem 64} {a : BitVec 64} {l : List UInt8} {F : Mem 64 → Prop}
    (k n : Nat) (h : m =⋆ Eq (l.At a) ⋆ F) (hk : k + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    Mem.loadInt m (a + BitVec.ofNat 64 k) n = some (Int.ofBytes ((l.drop k).take n)) := by
  have e : l = l.take k ++ ((l.drop k).take n ++ (l.drop k).drop n) := by
    rw [List.take_append_drop, List.take_append_drop]
  have lk : (l.take k).length = k := by rw [List.length_take]; omega
  have ln : ((l.drop k).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  have lr : ((l.drop k).drop n).length = l.length - k - n := by
    rw [List.length_drop, List.length_drop]
  rw [e, Mem.At_append_sep _ _ a (by rw [lk, List.length_append, ln, lr]; omega), lk,
    Mem.At_append_sep _ _ _ (by rw [ln, lr]; omega), sep_assoc, sep_assoc, sep_comm_l] at h
  exact Mem.loadInt_sep _ _ n _ m h ln (by omega)

/-- Sixteen loaded bytes, each dword byte-swapped, are four big-endian words. -/
theorem chunk_words (c : List UInt8) (hc : c.length = 16) :
    (BitVec.ofInt 128 (Int.ofBytes c)).shuffleBytes (w := .W128) (kvec maskC0 maskC1) =
      words (Sha256.big32 c[0] c[1] c[2] c[3]) (Sha256.big32 c[4] c[5] c[6] c[7])
        (Sha256.big32 c[8] c[9] c[10] c[11]) (Sha256.big32 c[12] c[13] c[14] c[15]) := by
  match c, hc with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15], _ =>
    rw [ofInt_ofBytes16, load_shuffle]
    rfl

/-- The body of `ssz_hash_pair`. -/
abbrev hashPairBody : Program := hashBody loadBlock

/-- `ssz_hash_pair`. -/
abbrev hashPair : Program := .label "ssz_hash_pair" :: hashPairBody

/-- The words of a 64-byte message, as the loader finds them in a 16-byte piece. -/
theorem block_chunk (msg : ByteArray) (h : msg.size = 64) (k : Nat) (hk : k < 4)
    (hw : 0 + Sha256.BLOCK_SIZE_BYTES ≤ msg.size) :
    (BitVec.ofInt 128 (Int.ofBytes ((msg.data.toList.drop (16 * k)).take 16))).shuffleBytes
        (w := .W128) (kvec maskC0 maskC1) =
      match k with
      | 0 => words (Sha256.Window.ofBlock msg 0 hw).w0 (Sha256.Window.ofBlock msg 0 hw).w1
          (Sha256.Window.ofBlock msg 0 hw).w2 (Sha256.Window.ofBlock msg 0 hw).w3
      | 1 => words (Sha256.Window.ofBlock msg 0 hw).w4 (Sha256.Window.ofBlock msg 0 hw).w5
          (Sha256.Window.ofBlock msg 0 hw).w6 (Sha256.Window.ofBlock msg 0 hw).w7
      | 2 => words (Sha256.Window.ofBlock msg 0 hw).w8 (Sha256.Window.ofBlock msg 0 hw).w9
          (Sha256.Window.ofBlock msg 0 hw).w10 (Sha256.Window.ofBlock msg 0 hw).w11
      | _ => words (Sha256.Window.ofBlock msg 0 hw).w12 (Sha256.Window.ofBlock msg 0 hw).w13
          (Sha256.Window.ofBlock msg 0 hw).w14 (Sha256.Window.ofBlock msg 0 hw).w15 := by
  have hl : msg.data.toList.length = 64 := by rw [Array.length_toList]; exact h
  rw [chunk_words _ (by rw [List.length_take, List.length_drop, hl]; omega)]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;>
    simp only [Sha256.Window.ofBlock, fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
      List.getElem_take, List.getElem_drop, Array.getElem_toList,
      ByteArray.getElem_eq_getElem_data]

theorem hashBody_usedLabels {load : Program} (hl : load.usedLabels = []) :
    (hashBody load).usedLabels = [] := by
  rw [hashBody, usedLabels_append, usedLabels_append, usedLabels_append, hl, core_step.2,
    storeRet_usedLabels, init_usedLabels]
  rfl

set_option maxHeartbeats 1000000 in
/-- `ssz_hash_pair` writes EthLib's SHA-256 of the 64 input bytes. -/
theorem hashPair_spec [WellFormedLayout hashPair] (out inp : BitVec 64) (dst : List UInt8)
    (msg : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec hashPair (some "ssz_hash_pair") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (msg.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        dst.length = 32 ∧ msg.size = 64)
      (fun t s =>
        SysV.Ret 0 (Eq ((sha256 msg).data.toList.At out) ⋆
          (Eq (msg.data.toList.At inp) ⋆ R)) ra t s) := by
  by_cases hsize : msg.size = 64
  rotate_left
  · exact Kraken.CallSpec.with_entry (fun t ht => absurd ht.2.2.2.2 hsize)
  have hw : 0 + Sha256.BLOCK_SIZE_BYTES ≤ msg.size := by rw [hsize]; decide
  have hl : msg.data.toList.length = 64 := by rw [Array.length_toList]; exact hsize
  refine Kraken.CallSpec.with_entry (CallSpec.cons_label (fun {_} => ?_)
    (labelClosed_of_usedLabels (hashBody_usedLabels loadBlock_usedLabels)))
  have hb := hashBody_spec loadBlock loadBlock_usedLabels
    (fun s => s.regs.rsi.toBitVec = inp ∧ s.zmms.get (.xmm .mm8) = kvec maskC0 maskC1 ∧
      Mem.loadInt s.dmem inp 16 = some (Int.ofBytes ((msg.data.toList.drop (16 * 0)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 16#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 1)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 32#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 2)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 48#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 3)).take 16)))
    (fun s => s.regs.rsi.toBitVec = inp ∧
      Mem.loadInt s.dmem inp 16 = some (Int.ofBytes ((msg.data.toList.drop (16 * 0)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 16#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 1)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 32#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 2)).take 16)) ∧
      Mem.loadInt s.dmem (inp + 48#64) 16 =
        some (Int.ofBytes ((msg.data.toList.drop (16 * 3)).take 16)))
    (Sha256.Window.ofBlock msg 0 hw)
    (by
      have h := loadBlock_spec inp (kvec maskC0 maskC1)
        (Int.ofBytes ((msg.data.toList.drop (16 * 0)).take 16))
        (Int.ofBytes ((msg.data.toList.drop (16 * 1)).take 16))
        (Int.ofBytes ((msg.data.toList.drop (16 * 2)).take 16))
        (Int.ofBytes ((msg.data.toList.drop (16 * 3)).take 16))
      rw [block_chunk msg hsize 0 (by decide) hw, block_chunk msg hsize 1 (by decide) hw,
        block_chunk msg hsize 2 (by decide) hw, block_chunk msg hsize 3 (by decide) hw] at h
      exact h)
    (fun t s ⟨hrsi, h0, h1, h2, h3⟩ hk hm =>
      ⟨by rw [hk.rsi]; exact hrsi, hm, by rw [hk.dmem]; exact h0, by rw [hk.dmem]; exact h1,
        by rw [hk.dmem]; exact h2, by rw [hk.dmem]; exact h3⟩)
    out dst (Eq (msg.data.toList.At inp) ⋆ R) ra
  refine callSpec_conseq hb ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, hdst, -⟩
    refine ⟨hcall, hrdi, hdst, hrsi, ?_⟩
    obtain ⟨-, -, hmem⟩ := hcall
    simp only [Owned.zero, emp_sep] at hmem
    have hm := rot3 hmem
    have a0 := loadInt_slice (16 * 0) 16 hm (by rw [hl]; decide) (by rw [hl]; decide)
    rw [show inp + BitVec.ofNat 64 (16 * 0) = inp from BitVec.add_zero inp] at a0
    exact ⟨a0, loadInt_slice (16 * 1) 16 hm (by rw [hl]; decide) (by rw [hl]; decide),
      loadInt_slice (16 * 2) 16 hm (by rw [hl]; decide) (by rw [hl]; decide),
      loadInt_slice (16 * 3) 16 hm (by rw [hl]; decide) (by rw [hl]; decide)⟩
  · rintro t s - hret
    rw [← hash_of_size_64 msg hsize] at hret
    exact hret

end SszAsm.Sha
