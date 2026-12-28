import SszAsm.Serialize
import SszAsm.SpecRoot

/-!
# `hash_tree_root` for the basic SSZ types

Each procedure follows the System V AMD64 ABI:

    void ssz_hash_tree_root_T(uint8_t out[32] /* rdi */, T value /* rsi */);

The root of a basic value is its SSZ encoding, zero-padded on the right to one 32-byte node.
Each theorem states that the 32 bytes written are exactly
`EthLib.Serialization.Ssz.hashTreeRoot`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Serialization

namespace SszAsm.RootLeaf

def uint8 : Program := ⸨prog|
ssz_hash_tree_root_uint8:
  movq $0, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  movb %sil, (%rdi)
  ret
⸩

def uint16 : Program := ⸨prog|
ssz_hash_tree_root_uint16:
  movq $0, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  movw %si, (%rdi)
  ret
⸩

def uint32 : Program := ⸨prog|
ssz_hash_tree_root_uint32:
  movq $0, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  movl %esi, (%rdi)
  ret
⸩

def uint64 : Program := ⸨prog|
ssz_hash_tree_root_uint64:
  movq %rsi, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  ret
⸩

def bool : Program := ⸨prog|
ssz_hash_tree_root_bool:
  movq $0, (%rdi)
  movq $0, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  movb %sil, (%rdi)
  ret
⸩

/-- Eight zero bytes. -/
abbrev Z8 : List UInt8 := List.replicate 8 0

/-- Storing the 64-bit constant zero writes eight zero bytes. -/
theorem store_zero {m : Mem 64} {a : BitVec 64} {d : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (d.At a) ⋆ F) (hd : d.length = 8) :
    Mem.storeInt m a 8 0 =⋆ Eq (Z8.At a) ⋆ F :=
  Mem.storeInt_sep a 8 d F m ⟨h, hd⟩ 0

/-- The first `k` bytes of a zeroed node, as a cell of their own. -/
theorem split_low {m : Mem 64} {a : BitVec 64} {F : Mem 64 → Prop} (k : Nat)
    (hk : k ≤ 32) (h : m =⋆ Eq ((List.replicate 32 (0 : UInt8)).At a) ⋆ F) :
    m =⋆ Eq ((List.replicate k (0 : UInt8)).At a) ⋆
      (Eq ((List.replicate (32 - k) (0 : UInt8)).At (a + BitVec.ofNat 64 k)) ⋆ F) := by
  have e : List.replicate 32 (0 : UInt8) = List.replicate k 0 ++ List.replicate (32 - k) 0 := by
    rw [List.replicate_append_replicate]; congr 1; omega
  rw [e, Mem.At_append_sep _ _ _ (by rw [List.length_replicate, List.length_replicate]; omega),
    sep_assoc, List.length_replicate] at h
  exact h

/-- Storing a `k`-byte value at the start of a zeroed node leaves the value zero-padded. -/
theorem store_low {m : Mem 64} {a : BitVec 64} {F : Mem 64 → Prop} (k : Nat) (x : Int)
    (hk : k ≤ 32) (h : m =⋆ Eq ((List.replicate 32 (0 : UInt8)).At a) ⋆ F) :
    Mem.storeInt m a k x =⋆ Eq ((Int.toBytes k x ++ List.replicate (32 - k) 0).At a) ⋆ F := by
  have := Mem.storeInt_sep a k _ _ m ⟨split_low k hk h, List.length_replicate⟩ x
  rw [Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length, List.length_replicate]; omega),
    sep_assoc, Int.toBytes_length]
  exact this

/-- The bytes of a padded root, as the list the memory holds. -/
theorem padded_toList (b : ByteArray) (n : Nat) :
    (b ++ zeros n).data.toList = b.data.toList ++ List.replicate n 0 := by
  rw [ByteArray.data_append, Array.toList_append]; rfl

macro "root_small" k:num v:term : tactic => `(tactic| (
  intro out old n R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hlen⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi
  obtain ⟨d0, old1, he0, hd0, hl1⟩ := split8 old (n := 24) hlen
  subst he0
  obtain ⟨d1, old2, he1, hd1, hl2⟩ := split8 old1 (n := 16) hl1
  subst he1
  obtain ⟨d2, d3, he2, hd2, hd3⟩ := split8 old2 (n := 8) hl2
  subst he2
  have g0 := rot2 hmem
  rw [Copy.At4 _ _ _ _ _ _ hd0 hd1 hd2 hd3] at g0
  have g1 := cyc4 (store_zero g0 hd0)
  have g2 := cyc4 (store_zero g1 hd1)
  have g3 := cyc4 (store_zero g2 hd2)
  have g4 := cyc4 (store_zero g3 hd3)
  have g5 := g4
  rw [← Copy.At4 Z8 Z8 Z8 Z8 _ _ rfl rfl rfl rfl] at g5
  have g6 := store_low $k (($v : UInt64 → BitVec (8 * $k)) t.regs.rsi).toInt (by decide) g5
  rw [toBytes_toInt_eq_uintBytes] at g6
  have hv : (($v : UInt64 → BitVec (8 * $k)) t.regs.rsi).toNat = t.regs.rsi.toNat % 2 ^ (8 * $k) := by
    simp
  rw [hv, hrsi] at g6
  have gret := rot2 g6
  sym =>
  kstep 1
  case h_mem => tactic => kmem g0
  case h_len => exact hd0
  kstep 1
  case h_mem => tactic => kmem g1
  case h_len => exact hd1
  kstep 1
  case h_mem => tactic => kmem g2
  case h_len => exact hd2
  kstep 1
  case h_mem => tactic => kmem g3
  case h_len => exact hd3
  kstep 1
  case h_mem => tactic => kmem (split_low $k (by decide) g5)
  case h_len => exact List.length_replicate
  kstep
  case h_mem => tactic => kmem gret
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp only [Owned.zero, emp_sep]
    knorm
    exact Owned.intro gret (Int.toBytes_length _ _)))


/-- Byte-level behaviour shared by the roots: the node holds the `k` low bytes of `rsi`,
zero-padded. -/
abbrev BytesSpec (p : Program) [WellFormedLayout p] (entry : Label) (k : Nat)
    (h : entry ∈ Kraken.Program.labels p) : Prop :=
  ∀ (out : BitVec 64) (old : List UInt8) (n : Nat) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p (some entry) ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        t.regs.rsi.toNat % 2 ^ (8 * k) = n ∧ old.length = 32)
      (fun t s =>
        SysV.Ret 0 (Eq (((Ssz.uintBytes k n).data.toList ++ List.replicate (32 - k) 0).At out) ⋆ R)
          ra t s) h

theorem uint8_bytes [WellFormedLayout uint8] :
    BytesSpec uint8 "ssz_hash_tree_root_uint8" 1 (by decide) := by
  root_small 1 (fun r => BitVec.ofNat 8 r.toNat)

theorem uint16_bytes [WellFormedLayout uint16] :
    BytesSpec uint16 "ssz_hash_tree_root_uint16" 2 (by decide) := by
  root_small 2 (fun r => BitVec.ofNat 16 r.toNat)

theorem uint32_bytes [WellFormedLayout uint32] :
    BytesSpec uint32 "ssz_hash_tree_root_uint32" 4 (by decide) := by
  root_small 4 (fun r => BitVec.ofNat 32 r.toNat)

theorem bool_bytes [WellFormedLayout bool] :
    BytesSpec bool "ssz_hash_tree_root_bool" 1 (by decide) := by
  root_small 1 (fun r => BitVec.ofNat 8 r.toNat)

theorem uint64_bytes [WellFormedLayout uint64] :
    BytesSpec uint64 "ssz_hash_tree_root_uint64" 8 (by decide) := by
  intro out old n R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hlen⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi
  obtain ⟨d0, old, rfl, hd0, hlen⟩ := split8 old (n := 24) hlen
  obtain ⟨d1, old, rfl, hd1, hlen⟩ := split8 old (n := 16) hlen
  obtain ⟨d2, d3, rfl, hd2, hd3⟩ := split8 old (n := 8) hlen
  have g0 := rot2 hmem
  rw [Copy.At4 _ _ _ _ _ _ hd0 hd1 hd2 hd3] at g0
  have g1 := cyc4 (Mem.storeInt_sep _ 8 d0 _ _ ⟨g0, hd0⟩ t.regs.rsi.toBitVec.toInt)
  have g2 := cyc4 (store_zero g1 hd1)
  have g3 := cyc4 (store_zero g2 hd2)
  have g4 := cyc4 (store_zero g3 hd3)
  have g5 := g4
  rw [← Copy.At4 _ Z8 Z8 Z8 _ _ (Int.toBytes_length _ _) rfl rfl rfl,
    toBytes_toInt_eq_uintBytes (k := 8)] at g5
  have hv : t.regs.rsi.toBitVec.toNat = n := by
    rw [← hrsi]; exact (Nat.mod_eq_of_lt t.regs.rsi.toBitVec.isLt).symm
  rw [hv] at g5
  have gret := rot2 g5
  sym =>
  kstep 1
  case h_mem => tactic => kmem g0
  case h_len => exact hd0
  kstep 1
  case h_mem => tactic => kmem g1
  case h_len => exact hd1
  kstep 1
  case h_mem => tactic => kmem g2
  case h_len => exact hd2
  kstep 1
  case h_mem => tactic => kmem g3
  case h_len => exact hd3
  kstep
  case h_mem => tactic => kmem gret
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp only [Owned.zero, emp_sep]
    knorm
    exact Owned.intro gret (Int.toBytes_length _ _)

/-- The specification shared by the `uintN` roots: `k` is the byte width `N / 8`. -/
abbrev UintSpec (p : Program) [WellFormedLayout p] (entry : Label) (k : Nat)
    (h : entry ∈ Kraken.Program.labels p) : Prop :=
  ∀ (out : BitVec 64) (old : List UInt8) (n : Nat) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p (some entry) ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        -- The value is the low `8k` bits of `rsi`; the ABI leaves the bits above unspecified.
        t.regs.rsi.toNat % 2 ^ (8 * k) = n ∧ old.length = 32)
      (fun t s => ∃ root,
        Ssz.hashTreeRoot (.uint k) (.uint n) = .ok root ∧
        SysV.Ret 0 (Eq (root.data.toList.At out) ⋆ R) ra t s) h

/-- Proof script shared by the roots that zero the node and then store the value. -/
theorem UintSpec.of_bytes {p : Program} [WellFormedLayout p] {entry : Label} {k : Nat}
    {h : entry ∈ Kraken.Program.labels p} (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (spec : BytesSpec p entry k h) : UintSpec p entry k h := fun out old n R ra =>
  callSpec_conseq (spec out old n R ra) (fun _ hpre => hpre)
    (fun _ _ ⟨_, _, hrsi, _⟩ hret =>
      ⟨_, hashTreeRoot_uint hk (by rw [← hrsi]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by simp))),
        by rw [padded_toList]; exact hret⟩)

/-- `ssz_hash_tree_root_uint8` writes `Ssz.hashTreeRoot (.uint 1)`. -/
theorem uint8_spec [WellFormedLayout uint8] :
    UintSpec uint8 "ssz_hash_tree_root_uint8" 1 (by decide) :=
  .of_bytes (by decide) uint8_bytes

/-- `ssz_hash_tree_root_uint16` writes `Ssz.hashTreeRoot (.uint 2)`. -/
theorem uint16_spec [WellFormedLayout uint16] :
    UintSpec uint16 "ssz_hash_tree_root_uint16" 2 (by decide) :=
  .of_bytes (by decide) uint16_bytes

/-- `ssz_hash_tree_root_uint32` writes `Ssz.hashTreeRoot (.uint 4)`. -/
theorem uint32_spec [WellFormedLayout uint32] :
    UintSpec uint32 "ssz_hash_tree_root_uint32" 4 (by decide) :=
  .of_bytes (by decide) uint32_bytes

/-- `ssz_hash_tree_root_uint64` writes `Ssz.hashTreeRoot (.uint 8)`. -/
theorem uint64_spec [WellFormedLayout uint64] :
    UintSpec uint64 "ssz_hash_tree_root_uint64" 8 (by decide) :=
  .of_bytes (by decide) uint64_bytes

/-- `ssz_hash_tree_root_bool` writes `Ssz.hashTreeRoot .bool`.

The System V ABI passes a `bool` as 0 or 1 in the low byte of its register. -/
theorem bool_spec [WellFormedLayout bool] (out : BitVec 64) (old : List UInt8) (b : Bool)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec bool (some "ssz_hash_tree_root_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = out ∧
        t.regs.rsi.toNat % 2 ^ 8 = (if b then 1 else 0) ∧ old.length = 32)
      (fun t s => ∃ root,
        Ssz.hashTreeRoot .bool (.bool b) = .ok root ∧
        SysV.Ret 0 (Eq (root.data.toList.At out) ⋆ R) ra t s) :=
  callSpec_conseq (bool_bytes out old (if b then 1 else 0) R ra) (fun _ hpre => hpre)
    (fun _ _ _ hret =>
      ⟨_, hashTreeRoot_bool b, by
        rw [padded_toList]
        have hbytes : (ByteArray.mk #[if b then 1 else 0]).data.toList =
            (Ssz.uintBytes 1 (if b then 1 else 0)).data.toList := by
          cases b <;> rfl
        rw [hbytes]; exact hret⟩)

end SszAsm.RootLeaf
