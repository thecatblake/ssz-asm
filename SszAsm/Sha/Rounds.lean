import SszAsm.Sha.Quad
import SszAsm.Sha.Round

/-!
# Sixteen quads are the 64 rounds of one block

The pure function `quadV` that the machine code computes, against EthLib's `rounds` and
`Window.next`.
-/

open Kraken.X64
open EthLib.Cryptography.Hash

namespace SszAsm.Sha

/-- Four words as a register value, the first in the low lane. -/
def words (a b c d : UInt32) : BitVec 128 := pack4 a.toBitVec b.toBitVec c.toBitVec d.toBitVec

/-- The register holding (f, e, b, a). -/
def stA (s : Sha256.State) : BitVec 128 := words s.f s.e s.b s.a

/-- The register holding (h, g, d, c). -/
def stC (s : Sha256.State) : BitVec 128 := words s.h s.g s.d s.c

/-- The registers that hold a state and a schedule window. -/
def ofSW (s : Sha256.State) (w : Sha256.Window) : V :=
  ⟨stA s, stC s, words w.w0 w.w1 w.w2 w.w3, words w.w4 w.w5 w.w6 w.w7,
   words w.w8 w.w9 w.w10 w.w11, words w.w12 w.w13 w.w14 w.w15⟩

theorem rounds2_words (s : Sha256.State) (k0 k1 w0 w1 : UInt32) (x y : BitVec 32) :
    Kraken.X64.Sha256.rounds2 (stC s) (stA s)
        (pack4 (k0.toBitVec + w0.toBitVec) (k1.toBitVec + w1.toBitVec) x y) =
      stA (Sha256.round (Sha256.round s k0 w0) k1 w1) := by
  have h := vars_round (Sha256.round s k0 w0) k1 w1
  rw [vars_round s k0 w0] at h
  simp only [stC, stA, words, rounds2_pack4]
  have e : (⟨s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec,
      s.f.toBitVec, s.g.toBitVec, s.h.toBitVec⟩ : Kraken.X64.Sha256.WorkingVars) = vars s := rfl
  rw [e, ← h]
  rfl

theorem stC_round2 (s : Sha256.State) (k0 k1 w0 w1 : UInt32) :
    stC (Sha256.round (Sha256.round s k0 w0) k1 w1) = stA s := rfl

/-- One quad: four rounds, and the next four words of the schedule. -/
theorem quadV_words (s : Sha256.State) (k0 k1 k2 k3 : UInt32)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) :
    quadV (words k0 k1 k2 k3)
        ⟨stA s, stC s, words w0 w1 w2 w3, words w4 w5 w6 w7, words w8 w9 w10 w11,
          words w12 w13 w14 w15⟩ =
      (let s' := Sha256.round (Sha256.round (Sha256.round (Sha256.round s k0 w0) k1 w1) k2 w2) k3 w3
       let n0 := w0 + Sha256.smallSigma0 w1 + w9 + Sha256.smallSigma1 w14
       let n1 := w1 + Sha256.smallSigma0 w2 + w10 + Sha256.smallSigma1 w15
       let n2 := w2 + Sha256.smallSigma0 w3 + w11 + Sha256.smallSigma1 n0
       let n3 := w3 + Sha256.smallSigma0 w4 + w12 + Sha256.smallSigma1 n1
       ⟨stA s', stC s', words w4 w5 w6 w7, words w8 w9 w10 w11, words w12 w13 w14 w15,
         words n0 n1 n2 n3⟩) := by
  simp only [quadV]
  rw [show words k0 k1 k2 k3 = pack4 k0.toBitVec k1.toBitVec k2.toBitVec k3.toBitVec from rfl,
    show words w0 w1 w2 w3 = pack4 w0.toBitVec w1.toBitVec w2.toBitVec w3.toBitVec from rfl,
    padd_pack4, rounds2_words, shuffle0E_pack4]
  rw [← stC_round2 s k0 k1 w0 w1, rounds2_words, stC_round2]
  simp only [words, msg1_pack4, align4_pack4, UInt32.toBitVec_add,
    smallSigma0_toBitVec, smallSigma1_toBitVec]
  rw [padd_pack4, msg2_pack4]

/-- Four quads: sixteen rounds, and the next window of the schedule. -/
theorem quadV4_words (s : Sha256.State) (w : Sha256.Window)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 : UInt32) :
    quadV (words k12 k13 k14 k15) (quadV (words k8 k9 k10 k11)
        (quadV (words k4 k5 k6 k7) (quadV (words k0 k1 k2 k3) (ofSW s w)))) =
      ofSW
        (Sha256.round (Sha256.round (Sha256.round (Sha256.round (Sha256.round (Sha256.round
          (Sha256.round (Sha256.round (Sha256.round (Sha256.round (Sha256.round (Sha256.round
            (Sha256.round (Sha256.round (Sha256.round (Sha256.round s
              k0 w.w0) k1 w.w1) k2 w.w2) k3 w.w3) k4 w.w4) k5 w.w5) k6 w.w6) k7 w.w7)
              k8 w.w8) k9 w.w9) k10 w.w10) k11 w.w11) k12 w.w12) k13 w.w13) k14 w.w14) k15 w.w15)
        w.next := by
  simp only [ofSW, quadV_words]
  rfl

/-! ## The round constants, taken from EthLib's table -/

/-- The four round constants of quad `i`, as a register value. -/
def kq (i : Fin 16) : BitVec 128 :=
  words Sha256.K[4 * i.val] Sha256.K[4 * i.val + 1] Sha256.K[4 * i.val + 2] Sha256.K[4 * i.val + 3]

/-- The low immediate of quad `i`: `K[4i+1] ‖ K[4i]`. -/
def c0 (i : Fin 16) : Int64 :=
  .ofBitVec (Sha256.K[4 * i.val + 1].toBitVec ++ Sha256.K[4 * i.val].toBitVec)

/-- The high immediate of quad `i`: `K[4i+3] ‖ K[4i+2]`. -/
def c1 (i : Fin 16) : Int64 :=
  .ofBitVec (Sha256.K[4 * i.val + 3].toBitVec ++ Sha256.K[4 * i.val + 2].toBitVec)

theorem kvec_c : ∀ i : Fin 16, kvec (c0 i) (c1 i) = kq i := by decide +kernel

/-- All sixteen quads of one block, on register values. -/
def blockV (v : V) : V := (List.finRange 16).foldl (fun v i => quadV (kq i) v) v

/-- The sixteen quads compute the 64 rounds of FIPS 180-4 §6.2.2, step 3. -/
theorem blockV_ofSW (H : Sha256.State) (w : Sha256.Window) :
    blockV (ofSW H w) =
      ofSW (Sha256.rounds (Sha256.rounds (Sha256.rounds (Sha256.rounds H w 0 (by omega))
        w.next 16 (by omega)) w.next.next 32 (by omega)) w.next.next.next 48 (by omega))
        w.next.next.next.next := by
  simp only [blockV, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.foldl, kq]
  rw [quadV4_words, quadV4_words, quadV4_words, quadV4_words]
  rfl

end SszAsm.Sha
