import SszAsm.Common
import SszAsm.Spec

/-!
# `deserialize` for `uint8`, `uint16`, `uint32` and `boolean`

Each procedure follows the System V AMD64 ABI:

    int ssz_deserialize_T(T *out /* rdi */, const uint8_t *in /* rsi */, size_t len /* rdx */);

It returns 0 and writes the decoded value to `out` exactly when
`EthLib.Serialization.Ssz.deserialize` accepts the `len` input bytes; otherwise it returns 1
and leaves `out` untouched.  Both directions are part of each theorem: the postcondition is a
`match` on the result of the specification.

The file has three layers: what the specification says at these types, what each procedure
does to bytes (`*_checked`), and the two put together (`*_spec`).
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Serialization

namespace SszAsm.DeserializeSmall

/-! ## Machine representations -/

/-- A `k`-byte unsigned integer: `k` bytes, least significant first. -/
abbrev reprUint (k n : Nat) : List UInt8 := Nat.toBytes k n

/-- A `uint8_t`. -/
abbrev reprUint8 (n : Nat) : List UInt8 := reprUint 1 n

/-- A `uint16_t`. -/
abbrev reprUint16 (n : Nat) : List UInt8 := reprUint 2 n

/-- A `uint32_t`. -/
abbrev reprUint32 (n : Nat) : List UInt8 := reprUint 4 n

/-- A C `bool`: one byte, 0 or 1. -/
abbrev reprBool (b : Bool) : List UInt8 := [if b then 1 else 0]

/-! ## The specification at these types -/

theorem uint8T_wellFormed : (Ssz.Desc.uint 1).wellFormed = .ok () := by rfl
theorem uint16T_wellFormed : (Ssz.Desc.uint 2).wellFormed = .ok () := by rfl
theorem uint32T_wellFormed : (Ssz.Desc.uint 4).wellFormed = .ok () := by rfl
theorem boolT_wellFormed : Ssz.Desc.bool.wellFormed = .ok () := by rfl

/-- Every input of the right width decodes, to the number its bytes spell. -/
theorem deserialize_uint {k : Nat} (legal : (Ssz.Desc.uint k).wellFormed = .ok ())
    {data : ByteArray} (h : data.size = k) :
    ∃ n, n < 2 ^ (8 * k) ∧ Ssz.deserialize (.uint k) data = .ok (.uint n) ∧
      data.data.toList = reprUint k n := by
  have hl : data.data.toList.length = k := by rw [Array.length_toList]; exact h
  have hlt : Nat.ofBytes data.data.toList < 2 ^ (8 * k) := by
    have := natOfBytes_lt data.data.toList
    rw [hl] at this
    rw [Nat.pow_mul]; exact this
  refine ⟨Nat.ofBytes data.data.toList, hlt, ?_, ?_⟩
  · apply Ssz.roundTrip_of_encoding legal
    rw [serialize_uint hlt]
    congr 1
    apply ByteArray.ext
    apply Array.ext'
    rw [← natToBytes_eq_uintBytes, Nat.toBytes_ofBytes k _ (by omega),
      List.take_of_length_le (by omega)]
  · rw [reprUint, Nat.toBytes_ofBytes k _ (by omega), List.take_of_length_le (by omega)]

/-- The byte 0 decodes to `false` and the byte 1 to `true`. -/
theorem deserialize_bool_ok {data : ByteArray} (b : Bool)
    (h : data.data.toList = reprBool b) : Ssz.deserialize .bool data = .ok (.bool b) := by
  apply Ssz.roundTrip_of_encoding boolT_wellFormed
  rw [serialize_bool]
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  exact h.symm

/-- Every other input is refused: a wrong length, or a byte that is neither 0 nor 1. -/
theorem deserialize_bool_error {data : ByteArray}
    (h : ¬ (data.data.toList = [0] ∨ data.data.toList = [1])) :
    ∃ e, Ssz.deserialize .bool data = .error e := by
  cases read : Ssz.deserialize .bool data with
  | error e => exact ⟨e, rfl⟩
  | ok value =>
    exfalso
    have wrote := (Ssz.serialize_iff_deserialize boolT_wellFormed).mpr read
    cases value <;> simp [Ssz.serialize] at wrote
    rename_i b
    subst wrote
    cases b <;> simp at h

/-! ## Byte-level facts about the instructions used -/

/-- A byte loaded with `movzbl` and read back through `%al`. -/
theorem low8 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = x := by
  ext i hi; simp

/-- A word loaded with `movzwl` and read back through `%ax`. -/
theorem low16 (x : BitVec 16) :
    BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = x := by
  ext i hi; simp

/-- A doubleword loaded with `movl` and read back through `%eax`. -/
theorem low32 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  ext i hi; simp

/-- Storing a 8-bit value loaded from the bytes `s` writes back exactly `s`. -/
theorem store1 {m : Mem 64} {a : BitVec 64} {d s : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (d.At a) ⋆ F) (hd : d.length = 1) (hs : s.length = 1) :
    Mem.storeInt m a 1 (BitVec.ofInt 8 (Int.ofBytes s)).toInt =⋆ Eq (s.At a) ⋆ F := by
  have e : (BitVec.ofInt 8 (Int.ofBytes s)).toInt = (Int.ofBytes s).bmod (256 ^ 1) :=
    BitVec.toInt_ofInt _
  have := Mem.storeInt_sep a 1 d F m ⟨h, hd⟩ ((Int.ofBytes s).bmod (256 ^ 1))
  rw [Int.toBytes_bmod_ofBytes 1 s hs] at this
  rw [e]; exact this

/-- Storing a 16-bit value loaded from the bytes `s` writes back exactly `s`. -/
theorem store2 {m : Mem 64} {a : BitVec 64} {d s : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (d.At a) ⋆ F) (hd : d.length = 2) (hs : s.length = 2) :
    Mem.storeInt m a 2 (BitVec.ofInt 16 (Int.ofBytes s)).toInt =⋆ Eq (s.At a) ⋆ F := by
  have e : (BitVec.ofInt 16 (Int.ofBytes s)).toInt = (Int.ofBytes s).bmod (256 ^ 2) :=
    BitVec.toInt_ofInt _
  have := Mem.storeInt_sep a 2 d F m ⟨h, hd⟩ ((Int.ofBytes s).bmod (256 ^ 2))
  rw [Int.toBytes_bmod_ofBytes 2 s hs] at this
  rw [e]; exact this

/-- Storing a 32-bit value loaded from the bytes `s` writes back exactly `s`. -/
theorem store4 {m : Mem 64} {a : BitVec 64} {d s : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (d.At a) ⋆ F) (hd : d.length = 4) (hs : s.length = 4) :
    Mem.storeInt m a 4 (BitVec.ofInt 32 (Int.ofBytes s)).toInt =⋆ Eq (s.At a) ⋆ F := by
  have e : (BitVec.ofInt 32 (Int.ofBytes s)).toInt = (Int.ofBytes s).bmod (256 ^ 4) :=
    BitVec.toInt_ofInt _
  have := Mem.storeInt_sep a 4 d F m ⟨h, hd⟩ ((Int.ofBytes s).bmod (256 ^ 4))
  rw [Int.toBytes_bmod_ofBytes 4 s hs] at this
  rw [e]; exact this

/-- `cmpb $1, %al` followed by `ja` jumps exactly when the byte is above 1. -/
theorem ja_cond (x : BitVec 8) :
    (!((x - 1#8).unsigned != x.unsigned - (1#8).unsigned) && !(x - 1#8 == BitVec.zero 8)) =
      decide (1 < x.toNat) := by
  have hx := x.isLt
  rw [Bool.eq_iff_iff]
  simp [BitVec.unsigned, BitVec.toNat_sub, ← BitVec.toNat_inj]
  omega

/-- A single byte is 0 or 1 exactly when, loaded as a number, it is at most 1. -/
theorem bit_iff {src : List UInt8} (h : src.length = 1) :
    (src = [0] ∨ src = [1]) ↔ (BitVec.ofInt 8 (Int.ofBytes src)).toNat ≤ 1 := by
  match src, h with
  | [b], _ =>
    have hb := b.toNat_lt
    have e : (BitVec.ofInt 8 (Int.ofBytes [b])).toNat = b.toNat := by
      simp [Int.ofBytes]
    rw [e]
    simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj]
    simp
    omega

/-! ## The procedures -/

def ssz_deserialize_uint8 : Program := ⸨prog|
ssz_deserialize_uint8:
  cmpq $1, %rdx
  jne ssz_deserialize_uint8_fail
  movzbl (%rsi), %eax
  movb %al, (%rdi)
  xorl %eax, %eax
  ret
ssz_deserialize_uint8_fail:
  movl $1, %eax
  ret
⸩

/-- `ssz_deserialize_uint8` copies 1 byte when `rdx = 1` and returns 0;
otherwise it returns 1 and writes nothing. -/
theorem ssz_deserialize_uint8_checked [WellFormedLayout ssz_deserialize_uint8] (out inp : BitVec 64)
    (dst src : List UInt8) (len : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint8 (some "ssz_deserialize_uint8") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = len ∧ dst.length = 1 ∧ src.length = len)
      (fun t s =>
        SysV.Ret 0 (Eq ((if len = 1 then src else dst).At out) ⋆
          (Eq (src.At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = if len = 1 then 0 else 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst, hsrc⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi hrsi
  by_cases hlen : len = 1
  · subst hlen
    have hrdx' : t.regs.rdx.toBitVec = 1#64 := by
      apply BitVec.eq_of_toNat_eq; exact hrdx
    simp only [↓reduceIte]
    have h0 := rot3 hmem
    have g0 := rot2 hmem
    have g1 := cyc1 (store1 g0 hdst hsrc)
    have gret := rot2 g1
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']
    simp only [hv, BitVec.zero]
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic => kmem h0
    case h_len => exact hsrc
    kstep 1
    case h_mem => tactic => kmem g0
    case h_len => exact hdst
    kstep 1
    kstep
    case h_mem => tactic => knorm; simp only [low8]; exact gret
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      knorm
      simp only [low8]
      exact Owned.intro gret (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true })
  · have gret := hmem
    have hne : t.regs.rdx.toBitVec ≠ 1#64 := by
      intro h; apply hlen; rw [← hrdx]; exact congrArg BitVec.toNat h
    simp only [hlen, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : (v == BitVec.zero 64) = false := by
      simp (config := { zetaDelta := true }) only [beq_eq_false_iff_ne, BitVec.zero]
      intro h
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact hne (eq_of_sub_eq_zero _ _ h)
    simp only [hv, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    -- `kstep` finds the return address by itself here: memory is untouched.
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro gret (Int.toBytes_length _ _)

def ssz_deserialize_uint16 : Program := ⸨prog|
ssz_deserialize_uint16:
  cmpq $2, %rdx
  jne ssz_deserialize_uint16_fail
  movzwl (%rsi), %eax
  movw %ax, (%rdi)
  xorl %eax, %eax
  ret
ssz_deserialize_uint16_fail:
  movl $1, %eax
  ret
⸩

/-- `ssz_deserialize_uint16` copies 2 bytes when `rdx = 2` and returns 0;
otherwise it returns 1 and writes nothing. -/
theorem ssz_deserialize_uint16_checked [WellFormedLayout ssz_deserialize_uint16] (out inp : BitVec 64)
    (dst src : List UInt8) (len : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint16 (some "ssz_deserialize_uint16") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = len ∧ dst.length = 2 ∧ src.length = len)
      (fun t s =>
        SysV.Ret 0 (Eq ((if len = 2 then src else dst).At out) ⋆
          (Eq (src.At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = if len = 2 then 0 else 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst, hsrc⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi hrsi
  by_cases hlen : len = 2
  · subst hlen
    have hrdx' : t.regs.rdx.toBitVec = 2#64 := by
      apply BitVec.eq_of_toNat_eq; exact hrdx
    simp only [↓reduceIte]
    have h0 := rot3 hmem
    have g0 := rot2 hmem
    have g1 := cyc1 (store2 g0 hdst hsrc)
    have gret := rot2 g1
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']
    simp only [hv, BitVec.zero]
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic => kmem h0
    case h_len => exact hsrc
    kstep 1
    case h_mem => tactic => kmem g0
    case h_len => exact hdst
    kstep 1
    kstep
    case h_mem => tactic => knorm; simp only [low16]; exact gret
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      knorm
      simp only [low16]
      exact Owned.intro gret (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true })
  · have gret := hmem
    have hne : t.regs.rdx.toBitVec ≠ 2#64 := by
      intro h; apply hlen; rw [← hrdx]; exact congrArg BitVec.toNat h
    simp only [hlen, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : (v == BitVec.zero 64) = false := by
      simp (config := { zetaDelta := true }) only [beq_eq_false_iff_ne, BitVec.zero]
      intro h
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact hne (eq_of_sub_eq_zero _ _ h)
    simp only [hv, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    -- `kstep` finds the return address by itself here: memory is untouched.
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro gret (Int.toBytes_length _ _)

def ssz_deserialize_uint32 : Program := ⸨prog|
ssz_deserialize_uint32:
  cmpq $4, %rdx
  jne ssz_deserialize_uint32_fail
  movl (%rsi), %eax
  movl %eax, (%rdi)
  xorl %eax, %eax
  ret
ssz_deserialize_uint32_fail:
  movl $1, %eax
  ret
⸩

/-- `ssz_deserialize_uint32` copies 4 bytes when `rdx = 4` and returns 0;
otherwise it returns 1 and writes nothing. -/
theorem ssz_deserialize_uint32_checked [WellFormedLayout ssz_deserialize_uint32] (out inp : BitVec 64)
    (dst src : List UInt8) (len : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint32 (some "ssz_deserialize_uint32") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = len ∧ dst.length = 4 ∧ src.length = len)
      (fun t s =>
        SysV.Ret 0 (Eq ((if len = 4 then src else dst).At out) ⋆
          (Eq (src.At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = if len = 4 then 0 else 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst, hsrc⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi hrsi
  by_cases hlen : len = 4
  · subst hlen
    have hrdx' : t.regs.rdx.toBitVec = 4#64 := by
      apply BitVec.eq_of_toNat_eq; exact hrdx
    simp only [↓reduceIte]
    have h0 := rot3 hmem
    have g0 := rot2 hmem
    have g1 := cyc1 (store4 g0 hdst hsrc)
    have gret := rot2 g1
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']
    simp only [hv, BitVec.zero]
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic => kmem h0
    case h_len => exact hsrc
    kstep 1
    case h_mem => tactic => kmem g0
    case h_len => exact hdst
    kstep 1
    kstep
    case h_mem => tactic => knorm; simp only [low32]; exact gret
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      knorm
      simp only [low32]
      exact Owned.intro gret (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true })
  · have gret := hmem
    have hne : t.regs.rdx.toBitVec ≠ 4#64 := by
      intro h; apply hlen; rw [← hrdx]; exact congrArg BitVec.toNat h
    simp only [hlen, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : (v == BitVec.zero 64) = false := by
      simp (config := { zetaDelta := true }) only [beq_eq_false_iff_ne, BitVec.zero]
      intro h
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact hne (eq_of_sub_eq_zero _ _ h)
    simp only [hv, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    -- `kstep` finds the return address by itself here: memory is untouched.
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro gret (Int.toBytes_length _ _)

def ssz_deserialize_bool : Program := ⸨prog|
ssz_deserialize_bool:
  cmpq $1, %rdx
  jne ssz_deserialize_bool_fail
  movzbl (%rsi), %eax
  cmpb $1, %al
  ja ssz_deserialize_bool_fail
  movb %al, (%rdi)
  xorl %eax, %eax
  ret
ssz_deserialize_bool_fail:
  movl $1, %eax
  ret
⸩

/-- `ssz_deserialize_bool` copies the input byte when `rdx = 1` and the byte is 0 or 1, and returns 0;
otherwise it returns 1 and writes nothing. -/
theorem ssz_deserialize_bool_checked [WellFormedLayout ssz_deserialize_bool] (out inp : BitVec 64)
    (dst src : List UInt8) (len : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_bool (some "ssz_deserialize_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = len ∧ dst.length = 1 ∧ src.length = len)
      (fun t s =>
        SysV.Ret 0 (Eq ((if src = [0] ∨ src = [1] then src else dst).At out) ⋆
          (Eq (src.At inp) ⋆ R)) ra t s ∧
        s.regs.rax.toNat = if src = [0] ∨ src = [1] then 0 else 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst, hsrc⟩
  simp only [Owned.zero, emp_sep] at hmem
  subst hrdi hrsi
  by_cases hlen : len = 1
  · subst hlen
    have hrdx' : t.regs.rdx.toBitVec = 1#64 := by
      apply BitVec.eq_of_toNat_eq; exact hrdx
    have h0 := rot3 hmem
    have g0 := rot2 hmem
    by_cases hbit : src = [0] ∨ src = [1]
    · have hle := (bit_iff hsrc).mp hbit
      have g1 := cyc1 (store1 g0 hdst hsrc)
      have gret := rot2 g1
      simp only [hbit, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      rename_i v status
      have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']
      simp only [hv, BitVec.zero]
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic => kmem h0
      case h_len => exact hsrc
      kstep 2
      tactic =>
      rename_i v2 status2
      have hv2 : (!v2.unsigned != (BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes src)))).toNat).toNat).unsigned - (1#8).unsigned &&
          !v2 == BitVec.zero 8) = false := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, low8]
        rw [ja_cond]
        exact decide_eq_false (by omega)
      simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic => kmem g0
      case h_len => exact hdst
      kstep 1
      kstep
      case h_mem => tactic => knorm; simp only [low8]; exact gret
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · simp only [Owned.zero, emp_sep]
        knorm
        simp only [low8]
        exact Owned.intro gret (Int.toBytes_length _ _)
      · simp (config := { zetaDelta := true })
    · have hgt : ¬ (BitVec.ofInt 8 (Int.ofBytes src)).toNat ≤ 1 := fun h =>
        hbit ((bit_iff hsrc).mpr h)
      have gret := hmem
      simp only [hbit, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      rename_i v status
      have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']
      simp only [hv, BitVec.zero]
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic => kmem h0
      case h_len => exact hsrc
      kstep 2
      tactic =>
      rename_i v2 status2
      have hv2 : (!v2.unsigned != (BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.ofInt 8 (Int.ofBytes src)))).toNat).toNat).unsigned - (1#8).unsigned &&
          !v2 == BitVec.zero 8) = true := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, low8]
        rw [ja_cond]
        exact decide_eq_true (by omega)
      simp only [hv2, ↓reduceIte]
      sym =>
      kstep 0
      kstep 1
      -- `kstep` finds the return address by itself here: memory is untouched.
      kstep
      tactic =>
      refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · simp only [Owned.zero, emp_sep]
        exact Owned.intro gret (Int.toBytes_length _ _)
  · have gret := hmem
    have hne : t.regs.rdx.toBitVec ≠ 1#64 := by
      intro h; apply hlen; rw [← hrdx]; exact congrArg BitVec.toNat h
    have hbit : ¬ (src = [0] ∨ src = [1]) := by
      rintro (h | h) <;> (rw [h] at hsrc; exact hlen hsrc.symm)
    simp only [hbit, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i v status
    have hv : (v == BitVec.zero 64) = false := by
      simp (config := { zetaDelta := true }) only [beq_eq_false_iff_ne, BitVec.zero]
      intro h
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact hne (eq_of_sub_eq_zero _ _ h)
    simp only [hv, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    -- `kstep` finds the return address by itself here: memory is untouched.
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro gret (Int.toBytes_length _ _)

/-! ## Refinement of `Ssz.deserialize` -/

/-- `ssz_deserialize_uint8` decides and computes `Ssz.deserialize (uint8)`. -/
theorem uint8_spec [WellFormedLayout ssz_deserialize_uint8] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint8 (some "ssz_deserialize_uint8") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 1)
      (fun t s =>
        match Ssz.deserialize (.uint 1) data with
        | .ok value => ∃ n, value = .uint n ∧
            SysV.Ret 0 (Eq ((reprUint8 n).At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (ssz_deserialize_uint8_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 1
  · obtain ⟨n, -, hread, hrepr⟩ := deserialize_uint uint8T_wellFormed hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨n, rfl, by rw [show reprUint8 n = data.data.toList from hrepr.symm]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size uint8T_wellFormed rfl hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨hret, hrax⟩

/-- `ssz_deserialize_uint16` decides and computes `Ssz.deserialize (uint16)`. -/
theorem uint16_spec [WellFormedLayout ssz_deserialize_uint16] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint16 (some "ssz_deserialize_uint16") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 2)
      (fun t s =>
        match Ssz.deserialize (.uint 2) data with
        | .ok value => ∃ n, value = .uint n ∧
            SysV.Ret 0 (Eq ((reprUint16 n).At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (ssz_deserialize_uint16_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 2
  · obtain ⟨n, -, hread, hrepr⟩ := deserialize_uint uint16T_wellFormed hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨n, rfl, by rw [show reprUint16 n = data.data.toList from hrepr.symm]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size uint16T_wellFormed rfl hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨hret, hrax⟩

/-- `ssz_deserialize_uint32` decides and computes `Ssz.deserialize (uint32)`. -/
theorem uint32_spec [WellFormedLayout ssz_deserialize_uint32] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_uint32 (some "ssz_deserialize_uint32") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 4)
      (fun t s =>
        match Ssz.deserialize (.uint 4) data with
        | .ok value => ∃ n, value = .uint n ∧
            SysV.Ret 0 (Eq ((reprUint32 n).At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (ssz_deserialize_uint32_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hsize : data.size = 4
  · obtain ⟨n, -, hread, hrepr⟩ := deserialize_uint uint32T_wellFormed hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨n, rfl, by rw [show reprUint32 n = data.data.toList from hrepr.symm]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_error_of_size uint32T_wellFormed rfl hsize
    rw [hread]
    simp only [hsize, ↓reduceIte] at hret hrax
    exact ⟨hret, hrax⟩

/-- `ssz_deserialize_bool` decides and computes `Ssz.deserialize (boolean)`. -/
theorem bool_spec [WellFormedLayout ssz_deserialize_bool] (out inp : BitVec 64)
    (old : List UInt8) (data : ByteArray) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec ssz_deserialize_bool (some "ssz_deserialize_bool") ra
      (fun t =>
        SysV.Call 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = data.size ∧ old.length = 1)
      (fun t s =>
        match Ssz.deserialize .bool data with
        | .ok value => ∃ b, value = .bool b ∧
            SysV.Ret 0 (Eq ((reprBool b).At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 0
        | .error _ =>
            SysV.Ret 0 (Eq (old.At out) ⋆ (Eq (data.data.toList.At inp) ⋆ R)) ra t s ∧
            s.regs.rax.toNat = 1) := by
  refine callSpec_conseq
    (ssz_deserialize_bool_checked out inp old data.data.toList data.size R ra)
    (fun _ ⟨hcall, hrdi, hrsi, hrdx, hold⟩ =>
      ⟨hcall, hrdi, hrsi, hrdx, hold, Array.length_toList⟩)
    (fun _ _ _ ⟨hret, hrax⟩ => ?_)
  by_cases hbit : data.data.toList = [0] ∨ data.data.toList = [1]
  · simp only [hbit, ↓reduceIte] at hret hrax
    have hrepr : ∃ b, data.data.toList = reprBool b := by
      rcases hbit with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := hrepr
    rw [deserialize_bool_ok b hb]
    exact ⟨b, rfl, by rw [← hb]; exact hret, hrax⟩
  · obtain ⟨e, hread⟩ := deserialize_bool_error hbit
    rw [hread]
    simp only [hbit, ↓reduceIte] at hret hrax
    exact ⟨hret, hrax⟩

end SszAsm.DeserializeSmall
