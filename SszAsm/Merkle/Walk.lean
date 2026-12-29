import SszAsm.Merkle.Proc
import EthLib.Serialization.Proofs.Ssz.Flat.Bounded

/-!
# What `ssz_merkleize` computes

`SszAsm.Merkle.Proc` proves that the procedure applies `run` to the bytes of its buffer.
Here `run` is read against EthLib: on a buffer holding nodes, it leaves in the first node the
root of the bounded tree over them, `Ssz.subtreeAt chunks depth 0`.

The buffer is read as `Z ‖ Z ‖ nodes ‖ rest`, with `Z` the root of the all-zero subtree of the
level reached.  One level of the procedure is one `pairLevel` of EthLib's upward walk
`foldUpTo`, which EthLib proves equal to the tree its specification defines.
-/

open EthLib.Cryptography.Hash
open EthLib.Serialization
open EthLib.Serialization.Ssz

namespace SszAsm.Merkle

/-- The bytes of a node. -/
abbrev toL (b : ByteArray) : List UInt8 := b.data.toList

/-- The bytes of a sequence of nodes. -/
def flat : List ByteArray → List UInt8
  | [] => []
  | c :: cs => toL c ++ flat cs

/-- Every node is 32 bytes wide. -/
def All32 (cs : List ByteArray) : Prop := ∀ c ∈ cs, c.size = 32

theorem flat_append (a b : List ByteArray) : flat (a ++ b) = flat a ++ flat b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, flat, ih, List.append_assoc]

theorem flat_length {cs : List ByteArray} (h : All32 cs) : (flat cs).length = 32 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : (toL c).length = 32 := by
      rw [Array.length_toList]; exact h c (List.mem_cons_self ..)
    rw [flat, List.length_append, hc, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.length_cons]
    omega

theorem combine_size (a b : ByteArray) : (combine a b).size = 32 := Sha256.hash_size _

theorem toL_length {c : ByteArray} (h : c.size = 32) : (toL c).length = 32 := by
  rw [Array.length_toList]; exact h

/-- The hash the procedure writes is the parent of the two nodes it read. -/
theorem sha_pair (a b : ByteArray) :
    (sha256 (bytesOf (toL a ++ toL b))).data.toList = toL (combine a b) := by
  have : bytesOf (toL a ++ toL b) = a ++ b := by
    apply ByteArray.ext
    simp [bytesOf, ByteArray.data_append]
  rw [this]; rfl

theorem all32_pairLevel (fill : ByteArray) (cs : List ByteArray) :
    All32 (pairLevel combine fill cs) := by
  induction cs using pairLevel.induct with
  | case1 => intro c hc; simp [pairLevel] at hc
  | case2 node =>
    intro c hc; simp only [pairLevel, List.mem_singleton] at hc; rw [hc]; exact combine_size ..
  | case3 l r rest ih =>
    intro c hc
    simp only [pairLevel, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact combine_size ..
    · exact ih c hc

/-- One pair hashed into its parent, in the middle of the buffer. -/
theorem hashInto_pair (S Pf G rest : List UInt8) (a b : ByteArray) (i : Nat)
    (hS : S.length = 64) (hP : Pf.length = 32 * i) (hG : G.length = 32 * i)
    (ha : a.size = 32) (hb : b.size = 32) :
    hashInto (S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest))))) (64 + 32 * i) (64 + 64 * i) =
      S ++ ((Pf ++ toL (combine a b)) ++ ((G ++ (toL a ++ toL b)).drop 32 ++ rest)) := by
  have la := toL_length ha
  have lb := toL_length hb
  have e1 : S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest)))) =
      (S ++ Pf) ++ ((G ++ (toL a ++ toL b)) ++ rest) := by simp only [List.append_assoc]
  have e2 : S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest)))) =
      (S ++ (Pf ++ G)) ++ ((toL a ++ toL b) ++ rest) := by simp only [List.append_assoc]
  have h1 : (S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest))))).take (64 + 32 * i) = S ++ Pf := by
    rw [e1, List.take_left' (by rw [List.length_append]; omega)]
  have h64 : ((S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest))))).drop (64 + 64 * i)).take 64 =
      toL a ++ toL b := by
    rw [e2, List.drop_left' (by simp only [List.length_append]; omega),
      List.take_left' (by rw [List.length_append]; omega)]
  have h3 : (S ++ (Pf ++ (G ++ (toL a ++ (toL b ++ rest))))).drop (64 + 32 * i + 32) =
      (G ++ (toL a ++ toL b)).drop 32 ++ rest := by
    rw [e1, ← List.drop_drop, List.drop_left' (by rw [List.length_append]; omega),
      List.drop_append_of_le_length (by simp only [List.length_append]; omega)]
  rw [hashInto, h1, h64, sha_pair, h3]
  simp only [List.append_assoc]

/-- The pair loop is one `pairLevel`, on a level of even length. -/
theorem pairs_img (fill : ByteArray) (S rest : List UInt8) (hS : S.length = 64) (j : Nat) :
    ∀ (i : Nat) (P Q : List ByteArray) (G : List UInt8), P.length = i → All32 P →
      G.length = 32 * i → Q.length = 2 * j → All32 Q →
      ∃ G', G'.length = 32 * (i + j) ∧
        pairs (S ++ (flat P ++ (G ++ (flat Q ++ rest)))) i j =
          S ++ (flat (P ++ pairLevel combine fill Q) ++ (G' ++ rest)) := by
  induction j with
  | zero =>
    intro i P Q G _ _ hG hQ _
    obtain rfl : Q = [] := List.eq_nil_of_length_eq_zero hQ
    exact ⟨G, hG, by simp [pairs, pairLevel, flat]⟩
  | succ j ih =>
    intro i P Q G hP hP32 hG hQ hQ32
    match Q, hQ with
    | a :: b :: Q', hQ =>
      have ha : a.size = 32 := hQ32 a (by simp)
      have hb : b.size = 32 := hQ32 b (by simp)
      have hc := combine_size a b
      have hP' : All32 (P ++ [combine a b]) := by
        intro c hcm
        rcases List.mem_append.1 hcm with h | h
        · exact hP32 c h
        · rw [List.mem_singleton.1 h]; exact hc
      obtain ⟨G', hG', hrec⟩ := ih (i + 1) (P ++ [combine a b]) Q'
        ((G ++ (toL a ++ toL b)).drop 32)
        (by rw [List.length_append, hP]; rfl) hP'
        (by simp only [List.length_drop, List.length_append, hG, toL_length ha, toL_length hb]
            omega)
        (by simp only [List.length_cons] at hQ; omega)
        (fun c hcm => hQ32 c (by simp [hcm]))
      refine ⟨G', by rw [hG']; omega, ?_⟩
      rw [pairs, show flat (a :: b :: Q') = toL a ++ (toL b ++ flat Q') from rfl,
        List.append_assoc (toL a), List.append_assoc (toL b), hashInto_pair S (flat P) G _ a b i hS
        (by rw [flat_length hP32, hP]) hG ha hb]
      have e : flat P ++ toL (combine a b) = flat (P ++ [combine a b]) := by
        rw [flat_append]; simp [flat]
      rw [e, hrec]
      simp only [pairLevel, List.append_assoc, List.singleton_append]

/-- The buffer: the zero-subtree root twice, the nodes, and the rest. -/
def img (z : ByteArray) (cs : List ByteArray) (tail : List UInt8) : List UInt8 :=
  toL z ++ (toL z ++ (flat cs ++ tail))

theorem pad_img (z : ByteArray) (cs : List ByteArray) (tail : List UInt8) (hz : z.size = 32)
    (hcs : All32 cs) (ht : 32 ≤ tail.length) :
    pad (img z cs tail) cs.length =
      if cs.length % 2 = 0 then img z cs tail else img z (cs ++ [z]) (tail.drop 32) := by
  have lz := toL_length hz
  unfold pad
  split
  · rfl
  · have hs : slice (img z cs tail) 0 32 = toL z := by
      simp only [slice, img, List.drop_zero]
      exact List.take_left' lz
    have e1 : img z cs tail = (toL z ++ (toL z ++ flat cs)) ++ tail := by
      simp only [img, List.append_assoc]
    rw [hs, put, lz]
    conv => lhs; rw [e1]
    rw [List.take_left' (by simp only [List.length_append, lz, flat_length hcs]; omega),
      ← List.drop_drop,
      List.drop_left' (by simp only [List.length_append, lz, flat_length hcs]; omega)]
    simp only [img, flat_append, flat, List.append_assoc, List.append_nil]

theorem zup_img (z : ByteArray) (X : List UInt8) (hz : z.size = 32) :
    zup (toL z ++ (toL z ++ X)) = toL (combine z z) ++ (toL (combine z z) ++ X) := by
  have lz := toL_length hz
  have lc := toL_length (combine_size z z)
  have h1 : hashInto (toL z ++ (toL z ++ X)) 0 0 = toL (combine z z) ++ (toL z ++ X) := by
    rw [hashInto]
    have : ((toL z ++ (toL z ++ X)).drop 0).take 64 = toL z ++ toL z := by
      rw [List.drop_zero, ← List.append_assoc]
      exact List.take_left' (by rw [List.length_append]; omega)
    rw [this, sha_pair, List.take_zero, List.nil_append, Nat.zero_add, List.drop_left' lz]
  unfold zup
  rw [h1]
  have hs : slice (toL (combine z z) ++ (toL z ++ X)) 0 32 = toL (combine z z) := by
    simp only [slice, List.drop_zero]
    exact List.take_left' lc
  rw [hs, put, lc, List.take_left' lc, ← List.drop_drop, List.drop_left' lc, List.drop_left' lz]

/-- One level of the procedure is one level of the upward walk. -/
theorem level_img (z : ByteArray) (cs : List ByteArray) (tail : List UInt8) (hz : z.size = 32)
    (hcs : All32 cs) (hn : 1 ≤ cs.length) (ht : 32 ≤ tail.length) :
    ∃ tail', 32 ≤ tail'.length ∧
      level (img z cs tail) cs.length =
        img (combine z z) (pairLevel combine z cs) tail' := by
  have lz := toL_length hz
  have key : ∀ (Q : List ByteArray) (t : List UInt8), All32 Q →
      Q.length = 2 * ((cs.length + 1) / 2) →
      ∃ tail', 32 ≤ tail'.length ∧
        zup (pairs (img z Q t) 0 ((cs.length + 1) / 2)) =
          img (combine z z) (pairLevel combine z Q) tail' := by
    intro Q t hQ hlen
    obtain ⟨G', hG', hp⟩ := pairs_img z (toL z ++ toL z) t
      (by rw [List.length_append]; omega) ((cs.length + 1) / 2) 0 [] Q [] rfl
      (fun c hc => by simp at hc) rfl hlen hQ
    refine ⟨G' ++ t, by rw [List.length_append, hG']; omega, ?_⟩
    have e : img z Q t = (toL z ++ toL z) ++ (flat [] ++ ([] ++ (flat Q ++ t))) := by
      simp only [img, flat, List.nil_append, List.append_assoc]
    rw [e, hp]
    simp only [List.nil_append, List.append_assoc]
    rw [zup_img z _ hz]
    simp only [img, List.append_assoc]
  unfold level
  rw [pad_img z cs tail hz hcs ht]
  split
  · exact key cs tail hcs (by omega)
  · rename_i hodd
    have hodd' : cs.length % 2 = 1 := by omega
    obtain ⟨tail', h1, h2⟩ := key (cs ++ [z]) (tail.drop 32)
      (by
        intro c hc
        rcases List.mem_append.1 hc with h | h
        · exact hcs c h
        · rw [List.mem_singleton.1 h]; exact hz)
      (by rw [List.length_append, List.length_singleton]; omega)
    exact ⟨tail', h1, by rw [h2, pairLevel_append_fill combine z cs hodd']⟩

theorem zeroRoot_size (f : Nat) : (zeroRoot combine zeroChunk f).size = 32 := by
  cases f with
  | zero => rfl
  | succ f => rw [zeroRoot_succ]; exact combine_size ..

/-- `d` levels of the procedure are `d` levels of the upward walk. -/
theorem run_img (d : Nat) : ∀ (f : Nat) (cs : List ByteArray) (tail : List UInt8), All32 cs →
    1 ≤ cs.length → 32 ≤ tail.length →
    ∃ tail', run (img (zeroRoot combine zeroChunk f) cs tail) cs.length d =
        img (zeroRoot combine zeroChunk (f + d)) (foldUpTo combine zeroChunk d f cs) tail' ∧
      All32 (foldUpTo combine zeroChunk d f cs) ∧
      1 ≤ (foldUpTo combine zeroChunk d f cs).length := by
  induction d with
  | zero => intro f cs tail hcs hn _; exact ⟨tail, rfl, hcs, hn⟩
  | succ d ih =>
    intro f cs tail hcs hn ht
    obtain ⟨t1, ht1, hlv⟩ := level_img _ cs tail (zeroRoot_size f) hcs hn ht
    have hlen := pairLevel_length combine (zeroRoot combine zeroChunk f) cs
    obtain ⟨t2, hrun, h32, hne⟩ := ih (f + 1) (pairLevel combine (zeroRoot combine zeroChunk f) cs)
      t1 (all32_pairLevel _ _) (by rw [hlen]; omega) ht1
    refine ⟨t2, ?_, h32, hne⟩
    rw [run, hlv, ← hlen, ← zeroRoot_succ combine zeroChunk f, hrun, show f + 1 + d = f + (d + 1) by omega]
    rfl

/-- The root is where the procedure leaves it: in the first node of the buffer. -/
theorem run_root (chunks : Array ByteArray) (S tail : List UInt8) (d : Nat)
    (hS : S.length = 64) (hcs : All32 chunks.toList) (hn : 1 ≤ chunks.size)
    (ht : 32 ≤ tail.length) :
    slice (run (put (S ++ (flat chunks.toList ++ tail)) 0 (List.replicate 64 0)) chunks.size d)
      64 32 = toL (subtreeAt chunks d 0) := by
  have hput : put (S ++ (flat chunks.toList ++ tail)) 0 (List.replicate 64 0) =
      img (zeroRoot combine zeroChunk 0) chunks.toList tail := by
    rw [put, List.take_zero, List.nil_append, Nat.zero_add, List.length_replicate,
      List.drop_left' hS]
    rfl
  obtain ⟨t', hrun, h32, hne⟩ := run_img d 0 chunks.toList tail hcs
    (by rw [Array.length_toList]; exact hn) ht
  rw [← merkleizeFlat_eq_subtreeAt, merkleizeFlat, hput, ← Array.length_toList, hrun]
  match hf : foldUpTo combine zeroChunk d 0 chunks.toList, hne with
  | h :: rest, _ =>
    have lh : (toL h).length = 32 := toL_length (by rw [hf] at h32; exact h32 h (by simp))
    have lz : (toL (zeroRoot combine zeroChunk (0 + d))).length = 32 :=
      toL_length (zeroRoot_size _)
    simp only [List.headD_cons, img, flat, slice]
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append]; omega),
      List.append_assoc]
    exact List.take_left' lh

end SszAsm.Merkle
