import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import EthLib.Serialization.Ssz.Codec.Serialize

/-!
# Bridge lemmas between Kraken's byte-level memory model and EthLib's byte encodings
-/

open EthLib.Serialization
open Std.ExtHashMap

namespace SszAsm

/-- Kraken's little-endian bytes of a natural number are EthLib's `toLE`. -/
theorem toBytes_natCast_eq_toLE (k n : Nat) :
    Int.toBytes k (n : Int) = (EthLib.Base.ByteOrder.toLE k n).toList := by
  induction k generalizing n with
  | zero => simp [Int.toBytes, EthLib.Base.ByteOrder.toLE]
  | succ k ih =>
    have ih' := ih (n / 256)
    simp only [EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn] at ih' ⊢
    rw [Int.toBytes, List.ofFn_succ]
    congr 1
    · simp only [Int.take, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · rw [show ((n : Int) / 256) = ((n / 256 : Nat) : Int) by omega, ih']
      congr 1
      funext i
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The bytes Kraken stores for a `k`-byte value are EthLib's `uintBytes k` of that value. -/
theorem toBytes_toInt_eq_uintBytes {k : Nat} (v : BitVec (8 * k)) :
    Int.toBytes k v.toInt = (Ssz.uintBytes k v.toNat).data.toList := by
  have h : v.toInt.take (8 * k) = (v.toNat : Int) := by
    have hlt := v.isLt
    rw [Int.take, BitVec.toInt_eq_toNat_bmod,
      show ((2 : Int) ^ (8 * k)) = ((2 ^ (8 * k) : Nat) : Int) by push_cast; rfl, Int.bmod_emod]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
  rw [← Int.toBytes_emod, h, toBytes_natCast_eq_toLE]
  simp [Ssz.uintBytes, Vector.toList]

/-- The effective address `0(%r)` that Kraken's semantics computes is the register itself. -/
theorem addr_base_disp (r : UInt64) (d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 d.toInt) = r.toBitVec + d.toBitVec := by
  simp

/-- The same address, as it appears once `BitVec.setWidth_eq` has fired. -/
theorem addr_norm (r : UInt64) (d : Int64) :
    BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 d.toInt = r.toBitVec + d.toBitVec := by
  simp

/-- A zero difference means equal operands: the `zf` test after `cmp`. -/
theorem eq_of_sub_eq_zero (x y : BitVec 64) (h : x - y = BitVec.zero 64) : x = y := by
  have h' : x - y = 0#64 := h
  bv_omega

theorem bv_add_zero_lit (x : BitVec 64) : x + (0 : BitVec 64) = x := by simp

theorem int64_zero_toBitVec : (0 : Int64).toBitVec = (0 : BitVec 64) := rfl

/-- Close a memory side condition of `kstep` with the separation fact `h`.

Only the effective address and the register plumbing are normalised: the value stored is left
exactly as the semantics produced it. -/
macro "knorm" : tactic => `(tactic|
  simp (config := { zetaDelta := true }) only [addr_norm, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Int64.toBitVec_ofNat, int64_zero_toBitVec, BitVec.add_zero, bv_add_zero_lit])

/-- `knorm`, then close the goal with the separation fact `h`. -/
macro "kmem" h:term : tactic => `(tactic| (knorm; exact $h))

/-- The rule of consequence for procedure specifications. -/
theorem callSpec_conseq {p : Kraken.X64.Program} [Kraken.WellFormedLayout p]
    {entry : Option Kraken.Label} {ra : Int64}
    {Pre Pre' : Kraken.X64.MachineData → Prop}
    {Post Post' : Kraken.X64.MachineData → Kraken.X64.MachineData → Prop}
    {h : match entry with | none => True | some e => e ∈ Kraken.Program.labels p}
    (spec : Kraken.X64.CallSpec p entry ra Pre Post h)
    (hpre : ∀ s, Pre' s → Pre s)
    (hpost : ∀ s s', Pre' s → Post s s' → Post' s s') :
    Kraken.X64.CallSpec p entry ra Pre' Post' h :=
  fun s hs => eventually_weaken _ _ _ _ (fun _ hst => ⟨hst.1, hpost _ _ hs hst.2⟩)
    (spec s (hpre s hs))

/-! ## Separation-logic plumbing -/

section Sep

variable {a b c d e f g r : Mem 64 → Prop} {m : Mem 64}

theorem rot2 (h : m =⋆ a ⋆ (b ⋆ r)) : m =⋆ b ⋆ (a ⋆ r) := by
  rwa [sep_comm_l] at h

theorem rot3 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ r))) : m =⋆ c ⋆ (a ⋆ (b ⋆ r)) := by
  rwa [sep_comm_l b c r, sep_comm_l a c] at h

theorem rot4 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ r)))) : m =⋆ d ⋆ (a ⋆ (b ⋆ (c ⋆ r))) :=
  by rw [sep_comm_l c d r, sep_comm_l b d, sep_comm_l a d] at h; exact h

theorem rot5 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ r))))) :
    m =⋆ e ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ r)))) := by
  rw [sep_comm_l d e r, sep_comm_l c e, sep_comm_l b e, sep_comm_l a e] at h; exact h

theorem rot6 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ r)))))) :
    m =⋆ f ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ r))))) := by
  rw [sep_comm_l e f r, sep_comm_l d f, sep_comm_l c f, sep_comm_l b f, sep_comm_l a f] at h
  exact h

theorem cyc1 (h : m =⋆ a ⋆ r) : m =⋆ a ⋆ r := h

theorem cyc4 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ r)))) : m =⋆ b ⋆ (c ⋆ (d ⋆ (a ⋆ r))) := by
  rw [sep_comm_l a b, sep_comm_l a c, sep_comm_l a d] at h; exact h

theorem cyc5 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ r))))) :
    m =⋆ b ⋆ (c ⋆ (d ⋆ (e ⋆ (a ⋆ r)))) := by
  rw [sep_comm_l a b, sep_comm_l a c, sep_comm_l a d, sep_comm_l a e] at h; exact h

end Sep

/-- A list of at least eight bytes starts with an eight-byte word. -/
theorem split8 (l : List UInt8) {n : Nat} (h : l.length = 8 + n) :
    ∃ w rest, l = w ++ rest ∧ w.length = 8 ∧ rest.length = n :=
  ⟨l.take 8, l.drop 8, (List.take_append_drop 8 l).symm, by simp; omega, by simp; omega⟩

/-- A word in front of other bytes occupies the first eight addresses. -/
theorem At_cons_word (w rest : List UInt8) (a : BitVec 64) (X : Mem 64 → Prop)
    (hw : w.length = 8) (hr : rest.length + 8 ≤ 2 ^ 64) :
    Eq ((w ++ rest).At a) ⋆ X = Eq (w.At a) ⋆ (Eq (rest.At (a + 8)) ⋆ X) := by
  rw [Mem.At_append_sep w rest a (by omega), hw, sep_assoc]
  rfl

/-- Storing a 64-bit value loaded from the bytes `s` writes back exactly `s`. -/
theorem store_word {m : Mem 64} {a : BitVec 64} {d s : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (d.At a) ⋆ F) (hd : d.length = 8) (hs : s.length = 8) :
    Mem.storeInt m a 8 (BitVec.ofInt 64 (Int.ofBytes s)).toInt =⋆ Eq (s.At a) ⋆ F := by
  have e : (BitVec.ofInt 64 (Int.ofBytes s)).toInt = (Int.ofBytes s).bmod (256 ^ 8) :=
    BitVec.toInt_ofInt _
  have := Mem.storeInt_sep a 8 d F m ⟨h, hd⟩ ((Int.ofBytes s).bmod (256 ^ 8))
  rw [Int.toBytes_bmod_ofBytes 8 s hs] at this
  rw [e]; exact this

end SszAsm
