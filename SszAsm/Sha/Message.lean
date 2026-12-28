import SszAsm.Sha.Core
import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# SHA-256 of a 64-byte message

EthLib's `Sha256.hash`, specialised to the only message size SSZ merkleization hashes:
two 32-byte nodes.  The padded message is two blocks, and the second one is constant.
-/

open EthLib.Cryptography.Hash

namespace SszAsm.Sha

/-- The padding of a 64-byte message: one whole block. -/
def padBlock : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]⟩

theorem pad_of_size_64 (message : ByteArray) (h : message.size = 64) :
    Sha256.pad message = message ++ padBlock := by
  apply ByteArray.ext
  simp only [Sha256.pad, Padding.pad, Padding.paddingZeros, h, Sha256.BLOCK_SIZE_BYTES,
    Sha256.lengthBytes_eq_ofFn, ByteArray.data_append, ByteArray.data_push, padBlock]
  rw [Array.append_assoc, Array.push_eq_append, Array.append_assoc]
  refine congrArg (message.data ++ ·) ?_
  decide +kernel

theorem chain_two (bytes : ByteArray) (n : Nat) (hn : n = 2)
    (whole : 0 + Sha256.BLOCK_SIZE_BYTES * n ≤ bytes.size) (H : Sha256.State) :
    Sha256.chain Sha256.compress bytes n 0 whole H =
      Sha256.compress (Sha256.compress H bytes 0 (by subst hn; unfold Sha256.BLOCK_SIZE_BYTES at *; omega))
        bytes 64 (by subst hn; unfold Sha256.BLOCK_SIZE_BYTES at *; omega) := by
  subst hn
  rfl

theorem padBlock_size : padBlock.size = 64 := rfl

/-- The first block of the padded message is the message. -/
theorem ofBlock_left (message : ByteArray) (h : message.size = 64)
    (w1 : 0 + Sha256.BLOCK_SIZE_BYTES ≤ (message ++ padBlock).size)
    (w2 : 0 + Sha256.BLOCK_SIZE_BYTES ≤ message.size) :
    Sha256.Window.ofBlock (message ++ padBlock) 0 w1 = Sha256.Window.ofBlock message 0 w2 := by
  have e (i : Nat) (hi : i < 64) :
      (message ++ padBlock)[i]'(by rw [ByteArray.size_append, h]; omega) = message[i]'(by omega) :=
    ByteArray.getElem_append_left (by omega)
  simp only [Sha256.Window.ofBlock, fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  simp (disch := decide) only [e]

/-- The second block of the padded message is the constant padding block. -/
theorem ofBlock_right (message : ByteArray) (h : message.size = 64)
    (w1 : 64 + Sha256.BLOCK_SIZE_BYTES ≤ (message ++ padBlock).size) :
    Sha256.Window.ofBlock (message ++ padBlock) 64 w1 = padWindow := by
  have e (i : Nat) (hi : 64 ≤ i ∧ i < 128) :
      (message ++ padBlock)[i]'(by rw [ByteArray.size_append, h, padBlock_size]; omega) =
        padBlock[i - 64]! := by
    have hb : i - 64 < padBlock.size := by rw [padBlock_size]; omega
    rw [ByteArray.getElem_append_right (by rw [h]; omega), getElem!_pos padBlock (i - 64) hb]
    congr 1
    rw [h]
  simp only [Sha256.Window.ofBlock, fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5, fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11, fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, Nat.reduceMul, Nat.reduceAdd]
  simp (disch := decide) only [e, Nat.reduceSub]
  simp only [padWindow, Sha256.Window.mk.injEq]
  decide +kernel

/-- SHA-256 of a 64-byte message is two compressions: the message, then the padding block. -/
theorem hash_of_size_64 (message : ByteArray) (h : message.size = 64) :
    Sha256.hash message = Sha256.digest (compressW (compressW Sha256.initial
      (Sha256.Window.ofBlock message 0 (by rw [h]; decide))) padWindow) := by
  have key : ∀ (bytes : ByteArray) (hb : bytes = message ++ padBlock)
      (whole : 0 + Sha256.BLOCK_SIZE_BYTES * (bytes.size / Sha256.BLOCK_SIZE_BYTES) ≤ bytes.size),
      Sha256.chain Sha256.compress bytes (bytes.size / Sha256.BLOCK_SIZE_BYTES) 0 whole
          Sha256.initial =
        compressW (compressW Sha256.initial
          (Sha256.Window.ofBlock message 0 (by rw [h]; decide))) padWindow := by
    intro bytes hb whole
    subst hb
    rw [chain_two _ _ (by rw [ByteArray.size_append, h, padBlock_size]; rfl),
      compress_eq_compressW, compress_eq_compressW, ofBlock_right message h,
      ofBlock_left message h]
  unfold Sha256.hash
  exact congrArg Sha256.digest (key _ (pad_of_size_64 message h) _)

end SszAsm.Sha
