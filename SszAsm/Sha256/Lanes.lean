module

public import Kraken.X64.Semantics

/-!
# Lanes of a 128-bit vector

Kraken describes the SSE and SHA instructions with `BitVec.lane` and `BitVec.ofLanes`. This file
gives those two a calculus on XMM-sized vectors: how the bits of `ofLanes` are laid out, and how
byte, word and dword lanes relate, so that the shuffles used by `ssz_hash_pair` can be computed
lane by lane.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

namespace SszAsm.Lanes

open BitVec

/-- The dwords `a`, `b`, `c`, `d` as one vector, `a` in the lowest lane. -/
def pack4 (a b c d : BitVec 32) : BitVec 128 :=
  ofLanes 128 32 fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private theorem foldl_getLsbD_8 (f : Nat → BitVec 8) (n j : Nat) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (8 * i))) 0#128).getLsbD j =
      (decide (j < 128) && decide (j / 8 < n) && (f (j / 8)).getLsbD (j % 8)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getLsbD_or, ih,
      getLsbD_shiftLeft, getLsbD_setWidth]
    by_cases h1 : j / 8 < n
    · have h2 : j < 8 * n := by omega
      have h3 : j / 8 < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j / 8 = n
      · have h3 : ¬ j < 8 * n := by omega
        have h4 : j - 8 * n = j % 8 := by omega
        have h5 : j % 8 < 128 := by omega
        subst h2
        simp [h3, h4, h5]
      · have h3 : ¬ j / 8 < n + 1 := by omega
        have h4 : 8 ≤ j - 8 * n := by omega
        simp [h1, h3, getLsbD_of_ge _ _ h4]

theorem getLsbD_ofLanes8 (f : Nat → BitVec 8) (j : Nat) :
    (ofLanes 128 8 f).getLsbD j = (decide (j < 128) && (f (j / 8)).getLsbD (j % 8)) := by
  rw [ofLanes, foldl_getLsbD_8]
  by_cases h : j < 128
  · have : j / 8 < 128 / 8 := by omega
    simp [h, this]
  · simp [h]

private theorem foldl_getLsbD_16 (f : Nat → BitVec 16) (n j : Nat) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (16 * i))) 0#128).getLsbD j =
      (decide (j < 128) && decide (j / 16 < n) && (f (j / 16)).getLsbD (j % 16)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getLsbD_or, ih,
      getLsbD_shiftLeft, getLsbD_setWidth]
    by_cases h1 : j / 16 < n
    · have h2 : j < 16 * n := by omega
      have h3 : j / 16 < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j / 16 = n
      · have h3 : ¬ j < 16 * n := by omega
        have h4 : j - 16 * n = j % 16 := by omega
        have h5 : j % 16 < 128 := by omega
        subst h2
        simp [h3, h4, h5]
      · have h3 : ¬ j / 16 < n + 1 := by omega
        have h4 : 16 ≤ j - 16 * n := by omega
        simp [h1, h3, getLsbD_of_ge _ _ h4]

theorem getLsbD_ofLanes16 (f : Nat → BitVec 16) (j : Nat) :
    (ofLanes 128 16 f).getLsbD j = (decide (j < 128) && (f (j / 16)).getLsbD (j % 16)) := by
  rw [ofLanes, foldl_getLsbD_16]
  by_cases h : j < 128
  · have : j / 16 < 128 / 16 := by omega
    simp [h, this]
  · simp [h]

private theorem foldl_getLsbD_32 (f : Nat → BitVec 32) (n j : Nat) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (32 * i))) 0#128).getLsbD j =
      (decide (j < 128) && decide (j / 32 < n) && (f (j / 32)).getLsbD (j % 32)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getLsbD_or, ih,
      getLsbD_shiftLeft, getLsbD_setWidth]
    by_cases h1 : j / 32 < n
    · have h2 : j < 32 * n := by omega
      have h3 : j / 32 < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j / 32 = n
      · have h3 : ¬ j < 32 * n := by omega
        have h4 : j - 32 * n = j % 32 := by omega
        have h5 : j % 32 < 128 := by omega
        subst h2
        simp [h3, h4, h5]
      · have h3 : ¬ j / 32 < n + 1 := by omega
        have h4 : 32 ≤ j - 32 * n := by omega
        simp [h1, h3, getLsbD_of_ge _ _ h4]

theorem getLsbD_ofLanes32 (f : Nat → BitVec 32) (j : Nat) :
    (ofLanes 128 32 f).getLsbD j = (decide (j < 128) && (f (j / 32)).getLsbD (j % 32)) := by
  rw [ofLanes, foldl_getLsbD_32]
  by_cases h : j < 128
  · have : j / 32 < 128 / 32 := by omega
    simp [h, this]
  · simp [h]

theorem ext_getLsbD {w : Nat} {x y : BitVec w} (h : ∀ i, i < w → x.getLsbD i = y.getLsbD i) :
    x = y := by
  apply eq_of_getLsbD_eq
  intro i hi
  simpa [getLsbD_eq_getElem hi] using h i hi

theorem getLsbD_lane {w : Nat} (c i : Nat) (v : BitVec w) (k : Nat) :
    (v.lane c i).getLsbD k = (decide (k < c) && v.getLsbD (c * i + k)) := by
  rw [lane, getLsbD_extractLsb']

/-! ## Byte lanes as the common currency -/

theorem eq_of_lane8 {x y : BitVec 128} (h : ∀ i, i < 16 → x.lane 8 i = y.lane 8 i) : x = y := by
  apply ext_getLsbD
  intro j hj
  have := congrArg (fun v : BitVec 8 => v.getLsbD (j % 8)) (h (j / 8) (by omega))
  simp only [getLsbD_lane] at this
  have h1 : j % 8 < 8 := by omega
  have h2 : 8 * (j / 8) + j % 8 = j := by omega
  simpa [h1, h2] using this

theorem forall_lt_16 {p : Nat → Prop}
    (h : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧
      p 14 ∧ p 15) : ∀ i, i < 16 → p i := by
  intro i hi
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | n + 16, h => exact absurd h (by omega)

theorem lane8_ofLanes8 (f : Nat → BitVec 8) (i : Nat) (hi : i < 16) :
    (ofLanes 128 8 f).lane 8 i = f i := by
  apply ext_getLsbD
  intro k hk
  have h1 : 8 * i + k < 128 := by omega
  have h2 : (8 * i + k) / 8 = i := by omega
  have h3 : (8 * i + k) % 8 = k := by omega
  simp only [getLsbD_lane, getLsbD_ofLanes8, hk, h1, h2, h3, decide_true, Bool.true_and]

theorem lane8_ofLanes16 (f : Nat → BitVec 16) (i : Nat) (hi : i < 16) :
    (ofLanes 128 16 f).lane 8 i = (f (i / 2)).lane 8 (i % 2) := by
  apply ext_getLsbD
  intro k hk
  have h1 : 8 * i + k < 128 := by omega
  have h2 : (8 * i + k) / 16 = i / 2 := by omega
  have h3 : (8 * i + k) % 16 = 8 * (i % 2) + k := by omega
  simp only [getLsbD_lane, getLsbD_ofLanes16, hk, h1, h2, h3, decide_true, Bool.true_and]

theorem lane8_ofLanes32 (f : Nat → BitVec 32) (i : Nat) (hi : i < 16) :
    (ofLanes 128 32 f).lane 8 i = (f (i / 4)).lane 8 (i % 4) := by
  apply ext_getLsbD
  intro k hk
  have h1 : 8 * i + k < 128 := by omega
  have h2 : (8 * i + k) / 32 = i / 4 := by omega
  have h3 : (8 * i + k) % 32 = 8 * (i % 4) + k := by omega
  simp only [getLsbD_lane, getLsbD_ofLanes32, hk, h1, h2, h3, decide_true, Bool.true_and]

theorem lane32_ofLanes32 (f : Nat → BitVec 32) (i : Nat) (hi : i < 4) :
    (ofLanes 128 32 f).lane 32 i = f i := by
  apply ext_getLsbD
  intro k hk
  have h1 : 32 * i + k < 128 := by omega
  have h2 : (32 * i + k) / 32 = i := by omega
  have h3 : (32 * i + k) % 32 = k := by omega
  simp only [getLsbD_lane, getLsbD_ofLanes32, hk, h1, h2, h3, decide_true, Bool.true_and]

theorem lane16_ofLanes16 (f : Nat → BitVec 16) (i : Nat) (hi : i < 8) :
    (ofLanes 128 16 f).lane 16 i = f i := by
  apply ext_getLsbD
  intro k hk
  have h1 : 16 * i + k < 128 := by omega
  have h2 : (16 * i + k) / 16 = i := by omega
  have h3 : (16 * i + k) % 16 = k := by omega
  simp only [getLsbD_lane, getLsbD_ofLanes16, hk, h1, h2, h3, decide_true, Bool.true_and]

theorem lane8_lane32 {w : Nat} (x : BitVec w) (i k : Nat) (hk : k < 4) :
    (x.lane 32 i).lane 8 k = x.lane 8 (4 * i + k) := by
  apply ext_getLsbD
  intro b hb
  have h1 : 8 * k + b < 32 := by omega
  have h2 : 32 * i + (8 * k + b) = 8 * (4 * i + k) + b := by omega
  simp only [getLsbD_lane, hb, h1, h2, decide_true, Bool.true_and]

theorem lane8_lane16 {w : Nat} (x : BitVec w) (i k : Nat) (hk : k < 2) :
    (x.lane 16 i).lane 8 k = x.lane 8 (2 * i + k) := by
  apply ext_getLsbD
  intro b hb
  have h1 : 8 * k + b < 16 := by omega
  have h2 : 16 * i + (8 * k + b) = 8 * (2 * i + k) + b := by omega
  simp only [getLsbD_lane, hb, h1, h2, decide_true, Bool.true_and]

/-- A dword of a 128-bit vector is determined by its four bytes. -/
theorem eq_of_lane8_32 {x y : BitVec 32} (h : x.lane 8 0 = y.lane 8 0 ∧ x.lane 8 1 = y.lane 8 1 ∧
    x.lane 8 2 = y.lane 8 2 ∧ x.lane 8 3 = y.lane 8 3) : x = y := by
  apply ext_getLsbD
  intro j hj
  have hall : ∀ i, i < 4 → x.lane 8 i = y.lane 8 i := by
    intro i hi
    obtain ⟨h0, h1, h2, h3⟩ := h
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | n + 4, h => exact absurd h (by omega)
  have := congrArg (fun v : BitVec 8 => v.getLsbD (j % 8)) (hall (j / 8) (by omega))
  simp only [getLsbD_lane] at this
  have h1 : j % 8 < 8 := by omega
  have h2 : 8 * (j / 8) + j % 8 = j := by omega
  simpa [h1, h2] using this

/-! ## Dword lanes -/

theorem eq_of_lane32 {x y : BitVec 128} (h : x.lane 32 0 = y.lane 32 0 ∧ x.lane 32 1 = y.lane 32 1 ∧
    x.lane 32 2 = y.lane 32 2 ∧ x.lane 32 3 = y.lane 32 3) : x = y := by
  apply ext_getLsbD
  intro j hj
  have hall : ∀ i, i < 4 → x.lane 32 i = y.lane 32 i := by
    intro i hi
    obtain ⟨h0, h1, h2, h3⟩ := h
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | n + 4, h => exact absurd h (by omega)
  have := congrArg (fun v : BitVec 32 => v.getLsbD (j % 32)) (hall (j / 32) (by omega))
  simp only [getLsbD_lane] at this
  have h1 : j % 32 < 32 := by omega
  have h2 : 32 * (j / 32) + j % 32 = j := by omega
  simpa [h1, h2] using this

@[simp] theorem lane32_pack4_0 (a b c d : BitVec 32) : (pack4 a b c d).lane 32 0 = a := by
  rw [pack4, lane32_ofLanes32 _ _ (by omega)]; rfl
@[simp] theorem lane32_pack4_1 (a b c d : BitVec 32) : (pack4 a b c d).lane 32 1 = b := by
  rw [pack4, lane32_ofLanes32 _ _ (by omega)]; rfl
@[simp] theorem lane32_pack4_2 (a b c d : BitVec 32) : (pack4 a b c d).lane 32 2 = c := by
  rw [pack4, lane32_ofLanes32 _ _ (by omega)]; rfl
@[simp] theorem lane32_pack4_3 (a b c d : BitVec 32) : (pack4 a b c d).lane 32 3 = d := by
  rw [pack4, lane32_ofLanes32 _ _ (by omega)]; rfl

theorem ofLanes32_eq_pack4 (f : Nat → BitVec 32) :
    ofLanes 128 32 f = pack4 (f 0) (f 1) (f 2) (f 3) := by
  apply eq_of_lane32
  simp [lane32_ofLanes32]

theorem pack4_lanes (x : BitVec 128) :
    pack4 (x.lane 32 0) (x.lane 32 1) (x.lane 32 2) (x.lane 32 3) = x := by
  apply eq_of_lane32
  simp

private theorem getLsbD_packedBinOp_step {w : Nat} (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec w)
    (hw : 32 ≤ w) (j : Nat) :
    (packedBinOp 32 op a b).getLsbD j =
      if j < 32 then (op (a.take 32) (b.take 32)).getLsbD j
      else (decide (j < w) && (packedBinOp 32 op (a.drop 32) (b.drop 32)).getLsbD (j - 32)) := by
  rw [packedBinOp.eq_def, dif_neg (by omega : ¬ (32 = 0 ∨ w < 32))]
  simp only [getLsbD_setWidth]
  rw [show ∀ (x : BitVec (w - 32)) (y : BitVec 32), x.append y = x ++ y from fun _ _ => rfl,
    getLsbD_append]
  by_cases h : j < 32
  · have : j < w := by omega
    simp [h, this]
  · simp [h]

private theorem getLsbD_packedBinOp_zero (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 0) (j : Nat) :
    (packedBinOp 32 op a b).getLsbD j = false := by
  simp [BitVec.eq_nil (packedBinOp 32 op a b)]

theorem lane32_packedBinOp (op : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec 128) (i : Nat)
    (hi : i < 4) : (packedBinOp 32 op x y).lane 32 i = op (x.lane 32 i) (y.lane 32 i) := by
  have e0 : ∀ v : BitVec 128, v.take 32 = v.lane 32 0 := fun v => rfl
  have e1 : ∀ v : BitVec 128, (v.drop 32).take 32 = v.lane 32 1 := fun v => by
    apply ext_getLsbD; intro k hk; simp only [take, drop, lane, getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    have h1 : k < 128 - 32 - 32 - 32 := by omega
    have h2 : 32 + k < 128 - 32 - 32 := by omega
    have h3 : 32 + (32 + k) < 128 - 32 := by omega
    have h4 : k < 128 - 32 - 32 := by omega
    have h5 : 32 + k < 128 - 32 := by omega
    have h6 : k < 128 - 32 := by omega
    simp only [h1, h2, h3, h4, h5, h6, decide_true, Bool.true_and]
    try (first | rfl | (congr 1; omega))
  have e2 : ∀ v : BitVec 128, ((v.drop 32).drop 32).take 32 = v.lane 32 2 := fun v => by
    apply ext_getLsbD; intro k hk; simp only [take, drop, lane, getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    have h1 : k < 128 - 32 - 32 - 32 := by omega
    have h2 : 32 + k < 128 - 32 - 32 := by omega
    have h3 : 32 + (32 + k) < 128 - 32 := by omega
    have h4 : k < 128 - 32 - 32 := by omega
    have h5 : 32 + k < 128 - 32 := by omega
    have h6 : k < 128 - 32 := by omega
    simp only [h1, h2, h3, h4, h5, h6, decide_true, Bool.true_and]
    try (first | rfl | (congr 1; omega))
  have e3 : ∀ v : BitVec 128, (((v.drop 32).drop 32).drop 32).take 32 = v.lane 32 3 := fun v => by
    apply ext_getLsbD; intro k hk; simp only [take, drop, lane, getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    have h1 : k < 128 - 32 - 32 - 32 := by omega
    have h2 : 32 + k < 128 - 32 - 32 := by omega
    have h3 : 32 + (32 + k) < 128 - 32 := by omega
    have h4 : k < 128 - 32 - 32 := by omega
    have h5 : 32 + k < 128 - 32 := by omega
    have h6 : k < 128 - 32 := by omega
    simp only [h1, h2, h3, h4, h5, h6, decide_true, Bool.true_and]
    try (first | rfl | (congr 1; omega))
  apply ext_getLsbD
  intro k hk
  rw [getLsbD_lane, getLsbD_packedBinOp_step op x y (by omega),
    getLsbD_packedBinOp_step op _ _ (by omega), getLsbD_packedBinOp_step op _ _ (by omega),
    getLsbD_packedBinOp_step op _ _ (by omega), e0, e0, e1, e1, e2, e2, e3, e3]
  have a1 : ∀ n : Nat, ¬ (32 + n < 32) := fun n => by omega
  have a2 : ∀ n : Nat, 32 + n - 32 = n := fun n => by omega
  have a3 : k < 128 - 32 - 32 - 32 := by omega
  have a4 : 32 + k < 128 - 32 - 32 := by omega
  have a5 : 32 + (32 + k) < 128 - 32 := by omega
  have a6 : 32 + (32 + (32 + k)) < 128 := by omega
  have a7 : k < 128 - 32 - 32 := by omega
  have a8 : 32 + k < 128 - 32 := by omega
  have a9 : 32 + (32 + k) < 128 := by omega
  have a10 : k < 128 - 32 := by omega
  have a11 : 32 + k < 128 := by omega
  have a12 : k < 128 := by omega
  match i, hi with
  | 0, _ => simp only [Nat.mul_zero, Nat.zero_add, hk, a12, ↓reduceIte, decide_true, Bool.true_and]
  | 1, _ =>
    rw [show 32 * 1 + k = 32 + k from by omega]
    simp only [a1, a2, hk, a10, a11, ↓reduceIte, decide_true, Bool.true_and]
  | 2, _ =>
    rw [show 32 * 2 + k = 32 + (32 + k) from by omega]
    simp only [a1, a2, hk, a7, a8, a9, ↓reduceIte, decide_true, Bool.true_and]
  | 3, _ =>
    rw [show 32 * 3 + k = 32 + (32 + (32 + k)) from by omega]
    simp only [a1, a2, hk, a3, a4, a5, a6, ↓reduceIte, decide_true, Bool.true_and]
  | n + 4, h => exact absurd h (by omega)

theorem packedAdd_pack4 (a b c d a' b' c' d' : BitVec 32) :
    packedBinOp 32 (· + ·) (pack4 a b c d) (pack4 a' b' c' d') =
      pack4 (a + a') (b + b') (c + c') (d + d') := by
  apply eq_of_lane32
  simp [lane32_packedBinOp]

theorem shuffleDwords_0E (x : BitVec 128) :
    x.shuffleDwords 0x0E#8 = pack4 (x.lane 32 2) (x.lane 32 3) (x.lane 32 0) (x.lane 32 0) := by
  rw [shuffleDwords, ofLanes32_eq_pack4]; rfl

theorem shuffleDwords_1B (x : BitVec 128) :
    x.shuffleDwords 0x1B#8 = pack4 (x.lane 32 3) (x.lane 32 2) (x.lane 32 1) (x.lane 32 0) := by
  rw [shuffleDwords, ofLanes32_eq_pack4]; rfl

theorem shuffleDwords_B1 (x : BitVec 128) :
    x.shuffleDwords 0xB1#8 = pack4 (x.lane 32 1) (x.lane 32 0) (x.lane 32 3) (x.lane 32 2) := by
  rw [shuffleDwords, ofLanes32_eq_pack4]; rfl

/-! ## Bytes of a dword -/

/-- The dword with bytes `b0` (lowest) to `b3` (highest). -/
def bytes4 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b3 ++ b2 ++ b1 ++ b0

theorem getLsbD_bytes4 (b0 b1 b2 b3 : BitVec 8) (j : Nat) :
    (bytes4 b0 b1 b2 b3).getLsbD j =
      if j < 8 then b0.getLsbD j else if j < 16 then b1.getLsbD (j - 8)
      else if j < 24 then b2.getLsbD (j - 16) else b3.getLsbD (j - 24) := by
  simp only [bytes4, getLsbD_append]
  by_cases h1 : j < 8
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : j < 16
    · simp only [h1, h2, show j - 8 < 8 from by omega, ↓reduceIte]
    · by_cases h3 : j < 24
      · simp only [h1, h2, h3, show ¬ j - 8 < 8 from by omega, show j - 8 - 8 < 8 from by omega,
          show j - 8 - 8 = j - 16 from by omega, show j - 16 < 8 from by omega, ↓reduceIte]
      · simp only [h1, h2, h3, show ¬ j - 8 < 8 from by omega, show ¬ j - 8 - 8 < 8 from by omega,
          show j - 8 - 8 = j - 16 from by omega, show ¬ j - 16 < 8 from by omega,
          show j - 16 - 8 = j - 24 from by omega, ↓reduceIte]

@[simp] theorem lane8_bytes4_0 (b0 b1 b2 b3 : BitVec 8) : (bytes4 b0 b1 b2 b3).lane 8 0 = b0 := by
  apply ext_getLsbD; intro k hk
  simp only [getLsbD_lane, getLsbD_bytes4, hk, decide_true, Bool.true_and, ↓reduceIte, Nat.mul_zero,
    Nat.zero_add]
@[simp] theorem lane8_bytes4_1 (b0 b1 b2 b3 : BitVec 8) : (bytes4 b0 b1 b2 b3).lane 8 1 = b1 := by
  apply ext_getLsbD; intro k hk
  simp only [getLsbD_lane, getLsbD_bytes4, hk, decide_true, Bool.true_and, ↓reduceIte,
    show ¬ 8 * 1 + k < 8 from by omega, show 8 * 1 + k < 16 from by omega,
    show 8 * 1 + k - 8 = k from by omega]
@[simp] theorem lane8_bytes4_2 (b0 b1 b2 b3 : BitVec 8) : (bytes4 b0 b1 b2 b3).lane 8 2 = b2 := by
  apply ext_getLsbD; intro k hk
  simp only [getLsbD_lane, getLsbD_bytes4, hk, decide_true, Bool.true_and, ↓reduceIte,
    show ¬ 8 * 2 + k < 8 from by omega, show ¬ 8 * 2 + k < 16 from by omega,
    show 8 * 2 + k < 24 from by omega, show 8 * 2 + k - 16 = k from by omega]
@[simp] theorem lane8_bytes4_3 (b0 b1 b2 b3 : BitVec 8) : (bytes4 b0 b1 b2 b3).lane 8 3 = b3 := by
  apply ext_getLsbD; intro k hk
  simp only [getLsbD_lane, getLsbD_bytes4, hk, decide_true, Bool.true_and, ↓reduceIte,
    show ¬ 8 * 3 + k < 8 from by omega, show ¬ 8 * 3 + k < 16 from by omega,
    show ¬ 8 * 3 + k < 24 from by omega, show 8 * 3 + k - 24 = k from by omega]

theorem bytes4_lanes (w : BitVec 32) : bytes4 (w.lane 8 0) (w.lane 8 1) (w.lane 8 2) (w.lane 8 3) = w := by
  apply eq_of_lane8_32
  simp

/-- A dword with its bytes in the opposite order. -/
def bswap32 (w : BitVec 32) : BitVec 32 := bytes4 (w.lane 8 3) (w.lane 8 2) (w.lane 8 1) (w.lane 8 0)

/-! ## The shuffles of `ssz_hash_pair` -/

/-- The `pshufb` mask that reverses the bytes of each dword. -/
def bswapMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203#128

theorem lane8_bswapMask (i : Nat) (hi : i < 16) :
    bswapMask.lane 8 i = BitVec.ofNat 8 (4 * (i / 4) + 3 - i % 4) := by
  revert i
  apply forall_lt_16
  decide

/-- Normalise byte lanes of shuffles down to byte lanes of their inputs. -/
local macro "lane8_norm" : tactic => `(tactic|
  (apply eq_of_lane8
   apply forall_lt_16
   simp [shuffleBytes, alignBytes, blendWords, pack4, bswap32, lane8_bswapMask, lane8_ofLanes8,
     lane8_ofLanes16, lane8_ofLanes32, lane8_lane32, lane8_lane16, msb_eq_decide]))

theorem shuffleBytes_bswapMask (x : BitVec 128) :
    x.shuffleBytes bswapMask = pack4 (bswap32 (x.lane 32 0)) (bswap32 (x.lane 32 1))
      (bswap32 (x.lane 32 2)) (bswap32 (x.lane 32 3)) := by
  lane8_norm

theorem alignBytes_4 (hi lo : BitVec 128) :
    hi.alignBytes lo 4#8 = pack4 (lo.lane 32 1) (lo.lane 32 2) (lo.lane 32 3) (hi.lane 32 0) := by
  lane8_norm

theorem alignBytes_8 (hi lo : BitVec 128) :
    hi.alignBytes lo 8#8 = pack4 (lo.lane 32 2) (lo.lane 32 3) (hi.lane 32 0) (hi.lane 32 1) := by
  lane8_norm

theorem blendWords_F0 (a b : BitVec 128) :
    a.blendWords b 0xF0#8 = pack4 (a.lane 32 0) (a.lane 32 1) (b.lane 32 2) (b.lane 32 3) := by
  lane8_norm

end SszAsm.Lanes
