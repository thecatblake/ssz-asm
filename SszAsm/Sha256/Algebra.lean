module

public import SszAsm.Sha256.Spec
public import SszAsm.Sha256.Lanes

/-!
# From the SHA instructions to the specification

Kraken gives `sha256rnds2`, `sha256msg1` and `sha256msg2` their own semantics (`_root_.Sha256`).
This file relates those, on vectors laid out the way `ssz_hash_pair` keeps them, to the rounds and
the message schedule of the FIPS 180-4 transcription in `SszAsm.Sha256`.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

namespace SszAsm.Sha256

open BitVec SszAsm.Lanes

/-! ## The message schedule, one word at a time -/

/-- The schedule after `n` more words. -/
private def extend (n : Nat) (m : List Word) : List Word :=
  (List.range n).foldl (fun w _ =>
    let t := w.length
    w ++ [smallSigma1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 + smallSigma0 (w.getD (t - 15) 0)
      + w.getD (t - 16) 0]) m

private theorem extend_succ (n : Nat) (m : List Word) :
    extend (n + 1) m = extend n m ++
      [smallSigma1 ((extend n m).getD ((extend n m).length - 2) 0)
        + (extend n m).getD ((extend n m).length - 7) 0
        + smallSigma0 ((extend n m).getD ((extend n m).length - 15) 0)
        + (extend n m).getD ((extend n m).length - 16) 0] := by
  simp [extend, List.range_succ, List.foldl_append]

private theorem extend_length (n : Nat) (m : List Word) : (extend n m).length = m.length + n := by
  induction n with
  | zero => simp [extend]
  | succ n ih => rw [extend_succ, List.length_append, ih]; simp; omega

private theorem getD_append_left (l l' : List Word) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_length (l : List Word) (x : Word) : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem extend_getD_stable (n k : Nat) (m : List Word) (hk : k ≤ n) (i : Nat)
    (hi : i < m.length + k) : (extend n m).getD i 0 = (extend k m).getD i 0 := by
  induction n with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h; rfl
    · rw [extend_succ, getD_append_left _ _ _ (by rw [extend_length]; omega), ih (by omega)]

/-- The first sixteen words of the schedule are the block. -/
theorem schedule_getD_lt (m : List Word) (t : Nat) (ht : t < 16) (hm : m.length = 16) :
    (schedule m).getD t 0 = m.getD t 0 := by
  have := extend_getD_stable 48 0 m (by omega) t (by omega)
  simpa [schedule, extend] using this

/-- `Wₜ = σ₁(Wₜ₋₂) + Wₜ₋₇ + σ₀(Wₜ₋₁₅) + Wₜ₋₁₆` for `16 ≤ t < 64`. -/
theorem schedule_getD_ge (m : List Word) (t : Nat) (ht : 16 ≤ t) (ht' : t < 64) (hm : m.length = 16) :
    (schedule m).getD t 0 =
      smallSigma1 ((schedule m).getD (t - 2) 0) + (schedule m).getD (t - 7) 0
        + smallSigma0 ((schedule m).getD (t - 15) 0) + (schedule m).getD (t - 16) 0 := by
  have hs : schedule m = extend 48 m := rfl
  have hlen : (extend (t - 16) m).length = t := by rw [extend_length]; omega
  rw [hs, extend_getD_stable 48 (t - 16 + 1) m (by omega) t (by omega), extend_succ]
  conv => lhs; arg 2; rw [← hlen]
  rw [getD_append_length, hlen]
  rw [extend_getD_stable 48 (t - 16) m (by omega) (t - 2) (by omega),
    extend_getD_stable 48 (t - 16) m (by omega) (t - 7) (by omega),
    extend_getD_stable 48 (t - 16) m (by omega) (t - 15) (by omega),
    extend_getD_stable 48 (t - 16) m (by omega) (t - 16) (by omega)]

theorem rounds_succ (w : List Word) (s : Hash) (n : Nat) :
    rounds w s (n + 1) = round (rounds w s n) (K.getD n 0) (w.getD n 0) := by
  simp [rounds, List.range_succ, List.foldl_append]

/-- The recurrence, written forwards. -/
theorem schedule_getD_add16 (m : List Word) (hm : m.length = 16) (a : Nat) (ha : a + 16 < 64) :
    (schedule m).getD (a + 16) 0 =
      smallSigma1 ((schedule m).getD (a + 14) 0) + (schedule m).getD (a + 9) 0
        + smallSigma0 ((schedule m).getD (a + 1) 0) + (schedule m).getD a 0 := by
  have := schedule_getD_ge m (a + 16) (by omega) ha hm
  rwa [show a + 16 - 2 = a + 14 from by omega, show a + 16 - 7 = a + 9 from by omega,
    show a + 16 - 15 = a + 1 from by omega, show a + 16 - 16 = a from by omega] at this

/-! ## Vectors of the computation -/

/-- The working variables A, B, E, F, from the top dword down, as `sha256rnds2` reads them. -/
def packABEF (s : Hash) : BitVec 128 := pack4 s.f s.e s.b s.a

/-- The working variables C, D, G, H, from the top dword down. -/
def packCDGH (s : Hash) : BitVec 128 := pack4 s.h s.g s.d s.c

/-- Four consecutive words of a list, the first in the lowest lane. -/
def w4 (w : List Word) (t : Nat) : BitVec 128 :=
  pack4 (w.getD t 0) (w.getD (t + 1) 0) (w.getD (t + 2) 0) (w.getD (t + 3) 0)

/-! ## What the instructions of one group of four rounds compute -/

/-- `paddd`: message words plus round constants. -/
def wkOf (k cur : BitVec 128) : BitVec 128 := packedBinOp 32 (fun x1 x2 => x1 + x2) k cur

/-- `sha256rnds2`, `pshufd $0x0E`, `sha256rnds2`: the new `xmm1` and `xmm2`. -/
def rnd4 (x1 x2 wk : BitVec 128) : BitVec 128 × BitVec 128 :=
  (_root_.Sha256.rounds2 x1 (_root_.Sha256.rounds2 x2 x1 wk) (wk.shuffleDwords 14#8),
    _root_.Sha256.rounds2 x2 x1 wk)

/-- `movdqa`, `palignr $4`, `paddd`, `sha256msg2`: the next four schedule words. -/
def schedOf (cur nxt prev : BitVec 128) : BitVec 128 :=
  _root_.Sha256.msg2 (packedBinOp 32 (fun x1 x2 => x1 + x2) nxt (cur.alignBytes prev 4#8)) cur

private theorem add_left_comm' {n : Nat} (a b c : BitVec n) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

theorem msg1_eq (x y : BitVec 128) :
    _root_.Sha256.msg1 x y = pack4 (x.lane 32 0 + _root_.Sha256.σ₀ (x.lane 32 1))
      (x.lane 32 1 + _root_.Sha256.σ₀ (x.lane 32 2)) (x.lane 32 2 + _root_.Sha256.σ₀ (x.lane 32 3))
      (x.lane 32 3 + _root_.Sha256.σ₀ (y.lane 32 0)) := by
  rw [_root_.Sha256.msg1, ofLanes32_eq_pack4]; rfl

theorem msg2_eq (sums w : BitVec 128) :
    _root_.Sha256.msg2 sums w =
      pack4 (sums.lane 32 0 + _root_.Sha256.σ₁ (w.lane 32 2))
        (sums.lane 32 1 + _root_.Sha256.σ₁ (w.lane 32 3))
        (sums.lane 32 2 + _root_.Sha256.σ₁ (sums.lane 32 0 + _root_.Sha256.σ₁ (w.lane 32 2)))
        (sums.lane 32 3 + _root_.Sha256.σ₁ (sums.lane 32 1 + _root_.Sha256.σ₁ (w.lane 32 3))) := by
  rw [_root_.Sha256.msg2, ofLanes32_eq_pack4]; rfl

private theorem round_eq (s : Hash) (k w : Word) :
    (⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩ : _root_.Sha256.State).round (k + w) =
      (let r := round s k w; ⟨r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h⟩) := by
  simp only [_root_.Sha256.State.round, round, _root_.Sha256.ch, _root_.Sha256.maj,
    _root_.Sha256.«Σ₀», _root_.Sha256.«Σ₁», ch, maj, bigSigma0, bigSigma1]
  congr 1 <;> simp only [BitVec.add_assoc, BitVec.add_comm, add_left_comm']

theorem rounds2_pack (s : Hash) (wk : BitVec 128) (k0 w0 k1 w1 : Word)
    (h0 : wk.lane 32 0 = k0 + w0) (h1 : wk.lane 32 1 = k1 + w1) :
    _root_.Sha256.rounds2 (packCDGH s) (packABEF s) wk = packABEF (round (round s k0 w0) k1 w1) ∧
      packABEF s = packCDGH (round (round s k0 w0) k1 w1) := by
  constructor
  · rw [_root_.Sha256.rounds2, ofLanes32_eq_pack4]
    simp only [packABEF, packCDGH, lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3,
      h0, h1, round_eq]
    rfl
  · simp [packABEF, packCDGH, round]

theorem rnd4_spec (w : List Word) (h : Hash) (t : Nat) :
    rnd4 (packABEF (rounds w h t)) (packCDGH (rounds w h t)) (wkOf (w4 K t) (w4 w t)) =
      (packABEF (rounds w h (t + 4)), packCDGH (rounds w h (t + 4))) := by
  have e : wkOf (w4 K t) (w4 w t) = pack4 (K.getD t 0 + w.getD t 0)
      (K.getD (t + 1) 0 + w.getD (t + 1) 0) (K.getD (t + 2) 0 + w.getD (t + 2) 0)
      (K.getD (t + 3) 0 + w.getD (t + 3) 0) := by
    rw [wkOf, w4, w4]; exact packedAdd_pack4 ..
  obtain ⟨a1, a2⟩ := rounds2_pack (rounds w h t) (wkOf (w4 K t) (w4 w t)) _ _ _ _
    (by rw [e, lane32_pack4_0]) (by rw [e, lane32_pack4_1])
  rw [← rounds_succ, ← rounds_succ] at a1 a2
  obtain ⟨b1, b2⟩ := rounds2_pack (rounds w h (t + 1 + 1))
    ((wkOf (w4 K t) (w4 w t)).shuffleDwords 14#8) (K.getD (t + 2) 0) (w.getD (t + 2) 0)
    (K.getD (t + 3) 0) (w.getD (t + 3) 0)
    (by rw [shuffleDwords_0E, e]; simp) (by rw [shuffleDwords_0E, e]; simp)
  rw [← rounds_succ, ← rounds_succ] at b1 b2
  rw [rnd4, a1, a2, b1, ← b2]

theorem schedOf_spec (m : List Word) (hm : m.length = 16) (a : Nat) (ha : a + 19 < 64) :
    schedOf (w4 (schedule m) (a + 12))
        (_root_.Sha256.msg1 (w4 (schedule m) a) (w4 (schedule m) (a + 4))) (w4 (schedule m) (a + 8)) =
      w4 (schedule m) (a + 16) := by
  have r0 := schedule_getD_add16 m hm a (by omega)
  have r1 := schedule_getD_add16 m hm (a + 1) (by omega)
  have r2 := schedule_getD_add16 m hm (a + 2) (by omega)
  have r3 := schedule_getD_add16 m hm (a + 3) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at r0 r1 r2 r3
  generalize schedule m = W at r0 r1 r2 r3 ⊢
  rw [schedOf, msg1_eq, msg2_eq, alignBytes_4]
  simp only [w4, lane32_pack4_0, lane32_pack4_1, lane32_pack4_2, lane32_pack4_3, packedAdd_pack4,
    Nat.add_assoc, Nat.reduceAdd]
  rw [r3, r2, r1, r0]
  rw [show _root_.Sha256.σ₀ = smallSigma0 from rfl, show _root_.Sha256.σ₁ = smallSigma1 from rfl]
  congr 1 <;> simp only [BitVec.add_assoc, BitVec.add_comm, add_left_comm']

/-! ## The registers of `ssz_hash_pair` across one block -/

/-- The XMM registers `ssz_hash_pair` computes with. `xmm0` and `xmm7` are scratch. -/
structure View where
  (x1 x2 x3 x4 x5 x6 x8 x9 x10 : BitVec 128)

/-- The message register that group `i` of four rounds reads its words from: `xmm3` to `xmm6`,
in rotation. -/
def View.msg (v : View) (i : Nat) : BitVec 128 :=
  if i % 4 = 0 then v.x3 else if i % 4 = 1 then v.x4 else if i % 4 = 2 then v.x5 else v.x6

def View.setMsg (v : View) (i : Nat) (x : BitVec 128) : View :=
  if i % 4 = 0 then { v with x3 := x } else if i % 4 = 1 then { v with x4 := x }
  else if i % 4 = 2 then { v with x5 := x } else { v with x6 := x }

/-- What the instructions of group `g` (rounds `4g` to `4g + 3`) do to the registers, given the
round constants `k` they load. Groups 3 to 14 also finish the next four schedule words, and
groups 1 to 12 start the four after those. -/
def groupFn (g : Nat) (k : BitVec 128) (v : View) : View :=
  let r := rnd4 v.x1 v.x2 (wkOf k (v.msg g))
  let v1 := if 3 ≤ g ∧ g ≤ 14 then
      v.setMsg (g + 1) (schedOf (v.msg g) (v.msg (g + 1)) (v.msg (g + 3))) else v
  let v2 := if 1 ≤ g ∧ g ≤ 12 then
      v1.setMsg (g + 3) (_root_.Sha256.msg1 (v.msg (g + 3)) (v.msg g)) else v1
  { v2 with x1 := r.1, x2 := r.2 }

/-- The registers before group `g`, for schedule `w` and chaining value `h`. -/
structure PInv (w : List Word) (h : Hash) (g : Nat) (v : View) : Prop where
  x1 : v.x1 = packABEF (rounds w h (4 * g))
  x2 : v.x2 = packCDGH (rounds w h (4 * g))
  x8 : v.x8 = bswapMask
  x9 : v.x9 = packABEF h
  x10 : v.x10 = packCDGH h
  cur : g ≤ 15 → v.msg g = w4 w (4 * g)
  prev : 1 ≤ g → g ≤ 15 → v.msg (g + 3) = w4 w (4 * g - 4)
  prev0 : g = 0 → v.msg 3 = w4 w 12
  nn : (2 ≤ g → g ≤ 13 →
      v.msg (g + 2) = _root_.Sha256.msg1 (w4 w (4 * g - 8)) (w4 w (4 * g - 4))) ∧
    (g ≤ 1 → v.msg (g + 2) = w4 w (4 * g + 8))
  nxt : (3 ≤ g → g ≤ 14 →
      v.msg (g + 1) = _root_.Sha256.msg1 (w4 w (4 * g - 12)) (w4 w (4 * g - 8))) ∧
    (g ≤ 2 → v.msg (g + 1) = w4 w (4 * g + 4))

theorem PInv.step (w : List Word) (h : Hash) (v : View)
    (hsched : ∀ a, a + 19 < 64 → schedOf (w4 w (a + 12))
      (_root_.Sha256.msg1 (w4 w a) (w4 w (a + 4))) (w4 w (a + 8)) = w4 w (a + 16)) :
    ∀ g, g < 16 → PInv w h g v → PInv w h (g + 1) (groupFn g (w4 K (4 * g)) v) := by
  apply forall_lt_16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨h1, h2, h8, h9, h10, hc, hp, hp0, hnn, hnx⟩
    simp [View.msg] at hc hp hp0 hnn hnx
    constructor <;>
      simp [groupFn, View.msg, View.setMsg, rnd4_spec, *]

/-- The sixteen big-endian words of a block held in four vectors as loaded from memory. -/
def msgWords (d0 d1 d2 d3 : BitVec 128) : List Word :=
  [bswap32 (d0.lane 32 0), bswap32 (d0.lane 32 1), bswap32 (d0.lane 32 2), bswap32 (d0.lane 32 3),
   bswap32 (d1.lane 32 0), bswap32 (d1.lane 32 1), bswap32 (d1.lane 32 2), bswap32 (d1.lane 32 3),
   bswap32 (d2.lane 32 0), bswap32 (d2.lane 32 1), bswap32 (d2.lane 32 2), bswap32 (d2.lane 32 3),
   bswap32 (d3.lane 32 0), bswap32 (d3.lane 32 1), bswap32 (d3.lane 32 2), bswap32 (d3.lane 32 3)]

/-- The start of a block: save the chaining value, then load and byte-swap the message. -/
def loadFn (d0 d1 d2 d3 : BitVec 128) (v : View) : View :=
  { v with x9 := v.x1, x10 := v.x2, x3 := d0.shuffleBytes v.x8, x4 := d1.shuffleBytes v.x8,
           x5 := d2.shuffleBytes v.x8, x6 := d3.shuffleBytes v.x8 }

/-- The end of a block: add the saved chaining value. -/
def finalFn (v : View) : View :=
  { v with x1 := packedBinOp 32 (fun x1 x2 => x1 + x2) v.x1 v.x9,
           x2 := packedBinOp 32 (fun x1 x2 => x1 + x2) v.x2 v.x10 }

theorem PInv.init (h : Hash) (d0 d1 d2 d3 : BitVec 128) (v : View)
    (h1 : v.x1 = packABEF h) (h2 : v.x2 = packCDGH h) (h8 : v.x8 = bswapMask) :
    PInv (schedule (msgWords d0 d1 d2 d3)) h 0 (loadFn d0 d1 d2 d3 v) := by
  have hm : (msgWords d0 d1 d2 d3).length = 16 := rfl
  have hw : ∀ t, t < 16 → (schedule (msgWords d0 d1 d2 d3)).getD t 0 = (msgWords d0 d1 d2 d3).getD t 0 :=
    fun t ht => schedule_getD_lt _ t ht hm
  have e0 : w4 (schedule (msgWords d0 d1 d2 d3)) 0 = d0.shuffleBytes bswapMask := by
    rw [w4, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
      shuffleBytes_bswapMask]; rfl
  have e1 : w4 (schedule (msgWords d0 d1 d2 d3)) 4 = d1.shuffleBytes bswapMask := by
    rw [w4, hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega),
      shuffleBytes_bswapMask]; rfl
  have e2 : w4 (schedule (msgWords d0 d1 d2 d3)) 8 = d2.shuffleBytes bswapMask := by
    rw [w4, hw 8 (by omega), hw 9 (by omega), hw 10 (by omega), hw 11 (by omega),
      shuffleBytes_bswapMask]; rfl
  have e3 : w4 (schedule (msgWords d0 d1 d2 d3)) 12 = d3.shuffleBytes bswapMask := by
    rw [w4, hw 12 (by omega), hw 13 (by omega), hw 14 (by omega), hw 15 (by omega),
      shuffleBytes_bswapMask]; rfl
  generalize schedule (msgWords d0 d1 d2 d3) = W at e0 e1 e2 e3 ⊢
  constructor <;> simp [loadFn, View.msg, rounds, *]

theorem PInv.final (w : List Word) (h : Hash) (v : View) (hinv : PInv w h 16 v) :
    (finalFn v).x1 = packABEF ((rounds w h 64).add h) ∧
      (finalFn v).x2 = packCDGH ((rounds w h 64).add h) ∧ (finalFn v).x8 = bswapMask := by
  obtain ⟨h1, h2, h8, h9, h10, -, -, -, -, -⟩ := hinv
  simp [finalFn, h1, h2, h8, h9, h10, packABEF, packCDGH, packedAdd_pack4, Hash.add]

/-- All sixteen groups, from the invariant before the first to the invariant after the last. -/
theorem PInv.schedule_step (m : List Word) (hm : m.length = 16) (h : Hash) (v : View) (g : Nat)
    (hg : g < 16) (hinv : PInv (schedule m) h g v) :
    PInv (schedule m) h (g + 1) (groupFn g (w4 K (4 * g)) v) :=
  PInv.step (schedule m) h v (fun a ha => schedOf_spec m hm a ha) g hg hinv

end SszAsm.Sha256
