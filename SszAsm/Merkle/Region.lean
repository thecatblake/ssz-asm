import SszAsm.Sha.Pair
import SszAsm.Zero

/-!
# Hashing inside one region of memory

`ssz_hash_pair` reads 64 bytes and writes 32.  Merkleization keeps all its nodes in one
buffer and hashes a pair of nodes into a node of the same buffer, so here the procedure is
restated for a single region: the 64 input bytes at offset `k`, the 32 output bytes at offset
`o`, where the output lies before the input or is its first half.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Cryptography.Hash

namespace SszAsm.Merkle

/-- The bytes of a region as a byte array. -/
abbrev bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- A region of two parts. -/
theorem At2 (a b : List UInt8) (p : BitVec 64) (h : a.length + b.length ≤ 2 ^ 64) :
    Eq ((a ++ b).At p) = Eq (a.At p) ⋆ Eq (b.At (p + BitVec.ofNat 64 a.length)) :=
  Mem.At_append_sep a b p h

/-- A region of three parts. -/
theorem At3 (a b c : List UInt8) (p : BitVec 64)
    (h : a.length + b.length + c.length ≤ 2 ^ 64) :
    Eq ((a ++ (b ++ c)).At p) = Eq (a.At p) ⋆ (Eq (b.At (p + BitVec.ofNat 64 a.length)) ⋆
      Eq (c.At (p + BitVec.ofNat 64 a.length + BitVec.ofNat 64 b.length))) := by
  rw [At2 a (b ++ c) p (by rw [List.length_append]; omega), At2 b c _ (by omega)]

end SszAsm.Merkle

namespace SszAsm.Sha

/-- `ssz_hash_pair` with the output on the first half of the input. -/
theorem hashPair_inplace_spec [WellFormedLayout hashPair] (inp : BitVec 64)
    (msg : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec hashPair (some "ssz_hash_pair") ra
      (fun t =>
        SysV.Call 0 (Eq (msg.data.toList.At inp) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = inp ∧ t.regs.rsi.toBitVec = inp ∧ msg.size = 64)
      (fun t s =>
        SysV.Ret 0 (Eq (((sha256 msg).data.toList ++ msg.data.toList.drop 32).At inp) ⋆ R)
          ra t s) := by
  by_cases hsize : msg.size = 64
  rotate_left
  · exact Kraken.CallSpec.with_entry (fun t ht => absurd ht.2.2.2 hsize)
  have hw : 0 + Sha256.BLOCK_SIZE_BYTES ≤ msg.size := by rw [hsize]; decide
  have hl : msg.data.toList.length = 64 := by rw [Array.length_toList]; exact hsize
  have hsplit : Eq (msg.data.toList.At inp) =
      Eq ((msg.data.toList.take 32).At inp) ⋆ Eq ((msg.data.toList.drop 32).At (inp + 32#64)) := by
    conv => lhs; rw [← List.take_append_drop 32 msg.data.toList]
    rw [SszAsm.Merkle.At2 _ _ _ (by simp; omega)]
    congr 3
    simp [hl]
  have hjoin : Eq (((sha256 msg).data.toList ++ msg.data.toList.drop 32).At inp) =
      Eq ((sha256 msg).data.toList.At inp) ⋆ Eq ((msg.data.toList.drop 32).At (inp + 32#64)) := by
    have hs : (sha256 msg).data.toList.length = 32 := by
      rw [Array.length_toList]; exact Sha256.hash_size msg
    rw [SszAsm.Merkle.At2 _ _ _ (by simp [hs, hl]), hs]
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
    inp (msg.data.toList.take 32) (Eq ((msg.data.toList.drop 32).At (inp + 32#64)) ⋆ R) ra
  refine callSpec_conseq hb ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, -⟩
    have hcall' := hcall
    rw [hsplit, sep_assoc] at hcall'
    refine ⟨hcall', hrdi, by simp [hl], hrsi, ?_⟩
    obtain ⟨-, -, hmem⟩ := hcall
    simp only [Owned.zero, emp_sep] at hmem
    have hm := rot2 hmem
    have a0 := loadInt_slice (16 * 0) 16 hm (by rw [hl]; decide) (by rw [hl]; decide)
    rw [show inp + BitVec.ofNat 64 (16 * 0) = inp from BitVec.add_zero inp] at a0
    exact ⟨a0, loadInt_slice (16 * 1) 16 hm (by rw [hl]; decide) (by rw [hl]; decide),
      loadInt_slice (16 * 2) 16 hm (by rw [hl]; decide) (by rw [hl]; decide),
      loadInt_slice (16 * 3) 16 hm (by rw [hl]; decide) (by rw [hl]; decide)⟩
  · rintro t s - hret
    rw [← hash_of_size_64 msg hsize] at hret
    rw [hjoin, sep_assoc]
    exact hret

end SszAsm.Sha

namespace SszAsm.Merkle

open SszAsm.Sha

/-- The region after hashing the 64 bytes at offset `k` into the 32 bytes at offset `o`. -/
def hashInto (l : List UInt8) (o k : Nat) : List UInt8 :=
  l.take o ++ ((sha256 (bytesOf ((l.drop k).take 64))).data.toList ++ l.drop (o + 32))

theorem sha_length (m : ByteArray) : (sha256 m).data.toList.length = 32 := by
  rw [Array.length_toList]; exact Sha256.hash_size m

theorem ofNat_add3 (W : BitVec 64) (a b c : Nat) :
    W + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c =
      W + BitVec.ofNat 64 (a + b + c) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

theorem ofNat_add2 (W : BitVec 64) (a b : Nat) :
    W + BitVec.ofNat 64 a + BitVec.ofNat 64 b = W + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `ssz_hash_pair` on one region: 64 bytes at offset `k` hashed into the 32 bytes at offset
`o`, the output before the input or on its first half. -/
theorem hashAt_spec [WellFormedLayout hashPair] (W : BitVec 64) (l : List UInt8) (o k : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (hk : k + 64 ≤ l.length) (hl : l.length ≤ 2 ^ 64)
    (hok : o + 32 ≤ k ∨ o = k) :
    CallSpec hashPair (some "ssz_hash_pair") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧
        t.regs.rsi.toBitVec = W + BitVec.ofNat 64 k)
      (fun t s => SysV.Ret 0 (Eq ((hashInto l o k).At W) ⋆ R) ra t s) := by
  have hM : ((l.drop k).take 64).length = 64 := by rw [List.length_take, List.length_drop]; omega
  have hH := sha_length (bytesOf ((l.drop k).take 64))
  rcases hok with hlt | rfl
  · -- the output lies before the input
    have hdec : l = l.take o ++ ((l.drop o).take 32 ++
        ((l.drop (o + 32)).take (k - (o + 32)) ++ ((l.drop k).take 64 ++ l.drop (k + 64)))) := by
      conv => lhs; rw [← List.take_append_drop o l, ← List.take_append_drop 32 (l.drop o),
        List.drop_drop, ← List.take_append_drop (k - (o + 32)) (l.drop (o + 32)), List.drop_drop,
        show o + 32 + (k - (o + 32)) = k by omega, ← List.take_append_drop 64 (l.drop k),
        List.drop_drop]
    have hA : (l.take o).length = o := by rw [List.length_take]; omega
    have hD : ((l.drop o).take 32).length = 32 := by
      rw [List.length_take, List.length_drop]; omega
    have hB : ((l.drop (o + 32)).take (k - (o + 32))).length = k - (o + 32) := by
      rw [List.length_take, List.length_drop]; omega
    have hC : (l.drop (k + 64)).length = l.length - (k + 64) := List.length_drop
    have hrest : l.drop (o + 32) = (l.drop (o + 32)).take (k - (o + 32)) ++
        ((l.drop k).take 64 ++ l.drop (k + 64)) := by
      conv => lhs; rw [← List.take_append_drop (k - (o + 32)) (l.drop (o + 32)), List.drop_drop,
        show o + 32 + (k - (o + 32)) = k by omega, ← List.take_append_drop 64 (l.drop k),
        List.drop_drop]
    have e1 : ∀ D : List UInt8, D.length = 32 →
        (Eq ((l.take o ++ (D ++ ((l.drop (o + 32)).take (k - (o + 32)) ++
          ((l.drop k).take 64 ++ l.drop (k + 64))))).At W) ⋆ R) =
        (Eq (D.At (W + BitVec.ofNat 64 o)) ⋆ (Eq (((l.drop k).take 64).At (W + BitVec.ofNat 64 k)) ⋆
          (Eq ((l.take o).At W) ⋆ (Eq (((l.drop (o + 32)).take (k - (o + 32))).At
            (W + BitVec.ofNat 64 (o + 32))) ⋆
            (Eq ((l.drop (k + 64)).At (W + BitVec.ofNat 64 (k + 64))) ⋆ R))))) := by
      intro D hD'
      rw [At3 _ _ _ _ (by simp only [List.length_append, hA, hD', hB, hM, hC]; omega),
        At3 _ _ _ _ (by simp only [hB, hM, hC]; omega),
        hA, hD', hB, hM]
      simp only [ofNat_add2]
      rw [show o + 32 + (k - (o + 32)) = k by omega]
      ac_rfl
    refine callSpec_conseq (hashPair_spec (W + BitVec.ofNat 64 o) (W + BitVec.ofNat 64 k)
      ((l.drop o).take 32) (bytesOf ((l.drop k).take 64))
      (Eq ((l.take o).At W) ⋆ (Eq (((l.drop (o + 32)).take (k - (o + 32))).At
            (W + BitVec.ofNat 64 (o + 32))) ⋆
            (Eq ((l.drop (k + 64)).At (W + BitVec.ofNat 64 (k + 64))) ⋆ R))) ra) ?_ ?_
    · rintro t ⟨hcall, hrdi, hrsi⟩
      rw [hdec, e1 _ hD] at hcall
      exact ⟨hcall, hrdi, hrsi, hD, hM⟩
    · rintro t s - hret
      rw [hashInto, hrest, e1 _ hH]
      exact hret
  · -- the output is the first half of the input
    have hdec : l = l.take o ++ ((l.drop o).take 64 ++ l.drop (o + 64)) := by
      conv => lhs; rw [← List.take_append_drop o l, ← List.take_append_drop 64 (l.drop o),
        List.drop_drop]
    have hA : (l.take o).length = o := by rw [List.length_take]; omega
    have hC : (l.drop (o + 64)).length = l.length - (o + 64) := List.length_drop
    have hrest : l.drop (o + 32) = ((l.drop o).take 64).drop 32 ++ l.drop (o + 64) := by
      have h1 : ((l.drop o).take 64).drop 32 = (l.drop (o + 32)).take 32 := by
        rw [List.drop_take, List.drop_drop]
      rw [h1]
      conv => lhs; rw [← List.take_append_drop 32 (l.drop (o + 32)), List.drop_drop]
    have e1 : ∀ D : List UInt8, D.length = 64 →
        (Eq ((l.take o ++ (D ++ l.drop (o + 64))).At W) ⋆ R) =
        (Eq (D.At (W + BitVec.ofNat 64 o)) ⋆ (Eq ((l.take o).At W) ⋆
          (Eq ((l.drop (o + 64)).At (W + BitVec.ofNat 64 (o + 64))) ⋆ R))) := by
      intro D hD'
      rw [At3 _ _ _ _ (by simp only [hA, hD', hC]; omega), hA, hD', ofNat_add2]
      ac_rfl
    refine callSpec_conseq (hashPair_inplace_spec (W + BitVec.ofNat 64 o)
      (bytesOf ((l.drop o).take 64))
      (Eq ((l.take o).At W) ⋆
          (Eq ((l.drop (o + 64)).At (W + BitVec.ofNat 64 (o + 64))) ⋆ R)) ra) ?_ ?_
    · rintro t ⟨hcall, hrdi, hrsi⟩
      rw [hdec, e1 _ hM] at hcall
      exact ⟨hcall, hrdi, hrsi, hM⟩
    · rintro t s - hret
      rw [hashInto, hrest, ← List.append_assoc (sha256 _).data.toList,
        e1 _ (by rw [List.length_append, hH, List.length_drop, hM])]
      exact hret

end SszAsm.Merkle

namespace SszAsm.Merkle

/-- `x` written over the bytes of `l` at offset `o`. -/
def put (l : List UInt8) (o : Nat) (x : List UInt8) : List UInt8 :=
  l.take o ++ (x ++ l.drop (o + x.length))

/-- The `n` bytes of `l` at offset `k`. -/
abbrev slice (l : List UInt8) (k n : Nat) : List UInt8 := (l.drop k).take n

theorem put_length {l x : List UInt8} {o : Nat} (h : o + x.length ≤ l.length) :
    (put l o x).length = l.length := by
  simp only [put, List.length_append, List.length_take, List.length_drop]; omega

theorem slice_length {l : List UInt8} {k n : Nat} (h : k + n ≤ l.length) :
    (slice l k n).length = n := by
  simp only [List.length_take, List.length_drop]; omega

theorem hashInto_eq_put (l : List UInt8) (o k : Nat) :
    hashInto l o k = put l o (sha256 (bytesOf (slice l k 64))).data.toList := by
  rw [hashInto, put, sha_length]

/-- A region with the `n` bytes at offset `o` set apart. -/
theorem At_hole (l : List UInt8) (W : BitVec 64) (o n : Nat) (R : Mem 64 → Prop)
    (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) (x : List UInt8) (hx : x.length = n) :
    (Eq ((put l o x).At W) ⋆ R) =
      (Eq (x.At (W + BitVec.ofNat 64 o)) ⋆ (Eq ((l.take o).At W) ⋆
        (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ R))) := by
  have hA : (l.take o).length = o := by rw [List.length_take]; omega
  have hC : (l.drop (o + n)).length = l.length - (o + n) := List.length_drop
  rw [put, hx, At3 _ _ _ _ (by simp only [hA, hx, hC]; omega), hA, hx, ofNat_add2]
  ac_rfl

theorem put_slice_self (l : List UInt8) (o n : Nat) (ho : o + n ≤ l.length) :
    put l o (slice l o n) = l := by
  rw [put, slice_length ho]
  conv => rhs; rw [← List.take_append_drop o l, ← List.take_append_drop n (l.drop o),
    List.drop_drop]

/-- `ssz_zero` on one region. -/
theorem zeroAt_spec [WellFormedLayout Zero.zero] (W : BitVec 64) (l : List UInt8) (o n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    CallSpec Zero.zero (some "ssz_zero") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧ t.regs.rsi.toNat = n)
      (fun t s => SysV.Ret 0 (Eq ((put l o (List.replicate n 0)).At W) ⋆ R) ra t s) := by
  refine callSpec_conseq (Zero.zero_spec (W + BitVec.ofNat 64 o) (slice l o n) n
    (Eq ((l.take o).At W) ⋆ (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ R)) ra)
    ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi⟩
    rw [← put_slice_self l o n ho, At_hole l W o n R ho hl _ (slice_length ho)] at hcall
    exact ⟨hcall, hrdi, hrsi, slice_length ho⟩
  · rintro t s - hret
    rw [At_hole l W o n R ho hl _ List.length_replicate]
    exact hret

/-- `ssz_serialize_bytes` on one region, the source before the destination. -/
theorem copyAt_spec [WellFormedLayout Bytes.copy] (W : BitVec 64) (l : List UInt8) (o k n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (hk : k + n ≤ o) (ho : o + n ≤ l.length)
    (hl : l.length ≤ 2 ^ 64) :
    CallSpec Bytes.copy (some "ssz_serialize_bytes") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧
        t.regs.rsi.toBitVec = W + BitVec.ofNat 64 k ∧ t.regs.rdx.toNat = n)
      (fun t s => SysV.Ret 0 (Eq ((put l o (slice l k n)).At W) ⋆ R) ra t s) := by
  -- l = A ++ S ++ B ++ D ++ C with S the source and D the destination
  have hS : (slice l k n).length = n := slice_length (by omega)
  have hD : (slice l o n).length = n := slice_length ho
  have hA : (l.take k).length = k := by rw [List.length_take]; omega
  have hB : ((l.drop (k + n)).take (o - (k + n))).length = o - (k + n) := by
    rw [List.length_take, List.length_drop]; omega
  have hC : (l.drop (o + n)).length = l.length - (o + n) := List.length_drop
  have hpre : l.take o = l.take k ++ (slice l k n ++ (l.drop (k + n)).take (o - (k + n))) := by
    have : l.take o = (l.take k ++ (slice l k n ++ ((l.drop (k + n)).take (o - (k + n)) ++
        l.drop o))).take o := by
      congr 1
      conv => lhs; rw [← List.take_append_drop k l, ← List.take_append_drop n (l.drop k),
        List.drop_drop, ← List.take_append_drop (o - (k + n)) (l.drop (k + n)), List.drop_drop,
        show k + n + (o - (k + n)) = o by omega]
    rw [this, ← List.append_assoc, ← List.append_assoc, List.take_append_of_le_length
      (by simp only [List.length_append, hA, hS, hB]; omega),
      List.take_of_length_le (by simp only [List.length_append, hA, hS, hB]; omega),
      List.append_assoc]
  have e1 : ∀ D : List UInt8, D.length = n →
      (Eq ((put l o D).At W) ⋆ R) =
      (Eq (D.At (W + BitVec.ofNat 64 o)) ⋆ (Eq ((slice l k n).At (W + BitVec.ofNat 64 k)) ⋆
        (Eq ((l.take k).At W) ⋆ (Eq (((l.drop (k + n)).take (o - (k + n))).At
          (W + BitVec.ofNat 64 (k + n))) ⋆
          (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ R))))) := by
    intro D hD'
    rw [At_hole l W o n R ho hl D hD', hpre,
      At3 _ _ _ _ (by simp only [hA, hS, hB]; omega), hA, hS, ofNat_add2]
    ac_rfl
  refine callSpec_conseq (Bytes.copy_spec (W + BitVec.ofNat 64 o) (W + BitVec.ofNat 64 k)
    (slice l o n) (slice l k n) n
    (Eq ((l.take k).At W) ⋆ (Eq (((l.drop (k + n)).take (o - (k + n))).At
          (W + BitVec.ofNat 64 (k + n))) ⋆
          (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ R))) ra) ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, hrdx⟩
    rw [← put_slice_self l o n ho, e1 _ hD] at hcall
    refine ⟨?_, hrdi, hrsi, hrdx, hD, hS⟩
    rw [sep_assoc]; exact hcall
  · rintro t s - ⟨hret, -⟩
    rw [e1 _ hS]
    rw [sep_assoc] at hret; exact hret

end SszAsm.Merkle
