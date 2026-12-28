import SszAsm.Sha.Bytes
import SszAsm.Sha.Store

/-!
# Two blocks of SHA-256, on registers

The part of the hash procedure between loading the first block and writing the digest:
the compression of the loaded block, then the compression of the padding block of a
64-byte message.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open EthLib.Cryptography.Hash

namespace SszAsm.Sha

/-! ## Constants, taken from EthLib -/

/-- The immediates for the initial hash value: (f, e) and (b, a), (h, g) and (d, c). -/
def ivA0 : Int64 := .ofBitVec (Sha256.IV[4].toBitVec ++ Sha256.IV[5].toBitVec)
def ivA1 : Int64 := .ofBitVec (Sha256.IV[0].toBitVec ++ Sha256.IV[1].toBitVec)
def ivC0 : Int64 := .ofBitVec (Sha256.IV[6].toBitVec ++ Sha256.IV[7].toBitVec)
def ivC1 : Int64 := .ofBitVec (Sha256.IV[2].toBitVec ++ Sha256.IV[3].toBitVec)

theorem kvec_ivA : kvec ivA0 ivA1 = stA Sha256.initial := by decide
theorem kvec_ivC : kvec ivC0 ivC1 = stC Sha256.initial := by decide

/-- The second block of a 64-byte message: the byte `0x80`, zeros, and the length 512 bits. -/
def padWindow : Sha256.Window :=
  ⟨0x80000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200⟩

theorem kvec_pad0 : kvec 0x80000000 0 = words padWindow.w0 padWindow.w1 padWindow.w2 padWindow.w3 := by
  decide
theorem kvec_zero : kvec 0 0 = words 0 0 0 0 := by decide
theorem kvec_pad3 :
    kvec 0 0x20000000000 = words padWindow.w12 padWindow.w13 padWindow.w14 padWindow.w15 := by
  decide

/-! ## The code -/

/-- The sixteen quads of one block. -/
def block : Program := (List.finRange 16).flatMap (fun i => quad (c0 i) (c1 i))

theorem block_step :
    Step block (fun x => { x with v := blockV x.v }) ∧ block.usedLabels = [] := by
  have h := Step.flatMap (fun i : Fin 16 => quad (c0 i) (c1 i))
    (fun i x => { x with v := quadV (kq i) x.v })
    (fun i => by rw [← kvec_c]; exact quad_step (c0 i) (c1 i))
    (fun i => quad_usedLabels _ _) (List.finRange 16)
  refine ⟨?_, h.2⟩
  have e : (fun x : X => (List.finRange 16).foldl (fun x i => { x with v := quadV (kq i) x.v }) x)
      = (fun x => { x with v := blockV x.v }) := by
    funext x
    simp only [blockV, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.foldl]
  rw [← e]
  exact h.1

/-- Everything between the load of the first block and the store of the digest. -/
def core : Program :=
  save ++ (block ++ (feed ++ (message 0x80000000 0 0 0 0 0 0 0x20000000000 ++
    (save ++ (block ++ feed)))))

/-- `save` on register values. -/
def saveV (x : X) : X := { x with sa := x.v.abef, sc := x.v.cdgh }

/-- `block` on register values. -/
def blockX (x : X) : X := { x with v := blockV x.v }

/-- Loading the padding block, on register values. -/
def padV (x : X) : X :=
  { x with v := ⟨x.v.abef, x.v.cdgh, kvec 0x80000000 0, kvec 0 0, kvec 0 0,
                 kvec 0 0x20000000000⟩ }

/-- `core` on register values. -/
def coreV (x : X) : X := feedV (blockX (saveV (padV (feedV (blockX (saveV x))))))

theorem core_step : Step core coreV ∧ core.usedLabels = [] := by
  have b : Step block blockX ∧ block.usedLabels = [] := block_step
  have sv : Step save saveV := save_step
  have ms : Step (message 0x80000000 0 0 0 0 0 0 0x20000000000) padV :=
    message_step 0x80000000 0 0 0 0 0 0 0x20000000000
  have l5 : (block ++ feed).usedLabels = [] := by rw [usedLabels_append, b.2, feed_usedLabels]; rfl
  have s5 := Step.append b.1 feed_step b.2 feed_usedLabels
  have l4 : (save ++ (block ++ feed)).usedLabels = [] := by
    rw [usedLabels_append, l5, save_usedLabels]; rfl
  have s4 := Step.append sv s5 save_usedLabels l5
  have l3 : (message 0x80000000 0 0 0 0 0 0 0x20000000000 ++ (save ++ (block ++ feed))).usedLabels
      = [] := by rw [usedLabels_append, l4, message_usedLabels]; rfl
  have s3 := Step.append ms s4 (message_usedLabels _ _ _ _ _ _ _ _) l4
  have l2 : (feed ++ (message 0x80000000 0 0 0 0 0 0 0x20000000000 ++
      (save ++ (block ++ feed)))).usedLabels = [] := by
    rw [usedLabels_append, l3, feed_usedLabels]; rfl
  have s2 := Step.append feed_step s3 feed_usedLabels l3
  have l1 : (block ++ (feed ++ (message 0x80000000 0 0 0 0 0 0 0x20000000000 ++
      (save ++ (block ++ feed))))).usedLabels = [] := by
    rw [usedLabels_append, l2, b.2]; rfl
  have s1 := Step.append b.1 s2 b.2 l2
  have l0 : core.usedLabels = [] := by
    rw [core, usedLabels_append, l1, save_usedLabels]; rfl
  have s0 := Step.append sv s1 save_usedLabels l1
  exact ⟨s0, l0⟩

/-! ## What the two blocks compute -/

/-- The compression function of FIPS 180-4 §6.2.2 on a window of sixteen words. -/
def compressW (H : Sha256.State) (w : Sha256.Window) : Sha256.State :=
  let r := Sha256.rounds (Sha256.rounds (Sha256.rounds (Sha256.rounds H w 0 (by omega))
    w.next 16 (by omega)) w.next.next 32 (by omega)) w.next.next.next 48 (by omega)
  { a := r.a + H.a, b := r.b + H.b, c := r.c + H.c, d := r.d + H.d,
    e := r.e + H.e, f := r.f + H.f, g := r.g + H.g, h := r.h + H.h }

theorem compress_eq_compressW (H : Sha256.State) (bytes : ByteArray) (start : Nat)
    (whole : start + Sha256.BLOCK_SIZE_BYTES ≤ bytes.size) :
    Sha256.compress H bytes start whole = compressW H (Sha256.Window.ofBlock bytes start whole) :=
  rfl

theorem feed_stA (r H : Sha256.State) (hw) :
    BitVec.packedBinOp (simdW := .W128) .W32 (fun x y => x + y) (stA r) (stA H) hw =
      stA { a := r.a + H.a, b := r.b + H.b, c := r.c + H.c, d := r.d + H.d,
            e := r.e + H.e, f := r.f + H.f, g := r.g + H.g, h := r.h + H.h } := by
  simp only [stA, words]
  rw [padd_pack4]
  rfl

theorem feed_stC (r H : Sha256.State) (hw) :
    BitVec.packedBinOp (simdW := .W128) .W32 (fun x y => x + y) (stC r) (stC H) hw =
      stC { a := r.a + H.a, b := r.b + H.b, c := r.c + H.c, d := r.d + H.d,
            e := r.e + H.e, f := r.f + H.f, g := r.g + H.g, h := r.h + H.h } := by
  simp only [stC, words]
  rw [padd_pack4]
  rfl

/-- One block: save, sixteen quads, add back. -/
theorem feed_block_save (H : Sha256.State) (w : Sha256.Window) (y : X) (hy : y.v = ofSW H w) :
    (feedV (blockX (saveV y))).v.abef = stA (compressW H w) ∧
    (feedV (blockX (saveV y))).v.cdgh = stC (compressW H w) ∧
    (feedV (blockX (saveV y))).rev = y.rev := by
  simp only [feedV, blockX, saveV, hy, blockV_ofSW]
  simp only [ofSW]
  exact ⟨feed_stA _ _ _, feed_stC _ _ _, True.intro⟩

/-- From a hash value and a loaded block, `core` leaves the hash value after that block and
the padding block. -/
theorem coreV_spec (x : X) (H : Sha256.State) (w : Sha256.Window)
    (hx : x.v = ofSW H w) :
    (coreV x).v.abef = stA (compressW (compressW H w) padWindow) ∧
    (coreV x).v.cdgh = stC (compressW (compressW H w) padWindow) ∧
    (coreV x).rev = x.rev := by
  obtain ⟨a1, c1, r1⟩ := feed_block_save H w x hx
  have h2 := feed_block_save (compressW H w) padWindow (padV (feedV (blockX (saveV x))))
    (by simp only [padV, ofSW, a1, c1, kvec_pad0, kvec_zero, kvec_pad3]; rfl)
  exact ⟨h2.1, h2.2.1, h2.2.2.trans r1⟩

end SszAsm.Sha
