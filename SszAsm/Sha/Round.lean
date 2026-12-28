import SszAsm.Sha.Lanes
import EthLib.Cryptography.Hash.Sha256

/-!
# One SHA-256 round: Kraken's SHA-NI model against EthLib's FIPS 180-4 definitions
-/

open Kraken.X64
open EthLib.Cryptography.Hash

namespace SszAsm.Sha

theorem smallSigma0_toBitVec (x : UInt32) :
    (Sha256.smallSigma0 x).toBitVec = Kraken.X64.Sha256.sigma0 x.toBitVec := by
  simp [Sha256.smallSigma0, Sha256.rotr, Sha256.WORD_BITS, Sha256.shr, Kraken.X64.Sha256.sigma0,
    BitVec.rotateRight_def]

theorem smallSigma1_toBitVec (x : UInt32) :
    (Sha256.smallSigma1 x).toBitVec = Kraken.X64.Sha256.sigma1 x.toBitVec := by
  simp [Sha256.smallSigma1, Sha256.rotr, Sha256.WORD_BITS, Sha256.shr, Kraken.X64.Sha256.sigma1,
    BitVec.rotateRight_def]

theorem bigSigma0_toBitVec (x : UInt32) :
    (Sha256.bigSigma0 x).toBitVec = Kraken.X64.Sha256.Sigma0 x.toBitVec := by
  simp [Sha256.bigSigma0, Sha256.rotr, Sha256.WORD_BITS, Kraken.X64.Sha256.Sigma0,
    BitVec.rotateRight_def]

theorem bigSigma1_toBitVec (x : UInt32) :
    (Sha256.bigSigma1 x).toBitVec = Kraken.X64.Sha256.Sigma1 x.toBitVec := by
  simp [Sha256.bigSigma1, Sha256.rotr, Sha256.WORD_BITS, Kraken.X64.Sha256.Sigma1,
    BitVec.rotateRight_def]

theorem ch_toBitVec (x y z : UInt32) :
    (EthLib.Cryptography.Hash.Sha256.ch x y z).toBitVec =
      Kraken.X64.Sha256.ch x.toBitVec y.toBitVec z.toBitVec := by
  simp [EthLib.Cryptography.Hash.Sha256.ch, Kraken.X64.Sha256.ch]

theorem maj_toBitVec (x y z : UInt32) :
    (EthLib.Cryptography.Hash.Sha256.maj x y z).toBitVec =
      Kraken.X64.Sha256.maj x.toBitVec y.toBitVec z.toBitVec := by
  simp [EthLib.Cryptography.Hash.Sha256.maj, Kraken.X64.Sha256.maj]

/-- The working variables of an EthLib state, as Kraken holds them. -/
def vars (s : Sha256.State) : Kraken.X64.Sha256.WorkingVars :=
  ⟨s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
   s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec⟩

/-- EthLib's round is Kraken's iteration, the constant folded into the message word. -/
theorem vars_round (s : Sha256.State) (k w : UInt32) :
    vars (Sha256.round s k w) =
      Kraken.X64.Sha256.WorkingVars.iteration 0 (k.toBitVec + w.toBitVec) (vars s) := by
  rcases s with ⟨a, b, c, d, e, f, g, h⟩
  have z : ∀ x : BitVec 32, 0 + x = x := fun x => BitVec.zero_add x
  simp only [vars, Sha256.round, Kraken.X64.Sha256.WorkingVars.iteration,
    Kraken.X64.Sha256.WorkingVars.mk.injEq, UInt32.toBitVec_add, bigSigma0_toBitVec,
    bigSigma1_toBitVec, ch_toBitVec, maj_toBitVec, z, BitVec.add_assoc,
    and_self, and_true, true_and]

end SszAsm.Sha
