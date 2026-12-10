module

import Kraken.Tactics
import Kraken.X64.Parser
public import SszAsm.Sha256.Stretches

/-!
# `ssz_hash_pair`: one pass through the block loop computes the compression function

Chaining the stretches of `SszAsm.Sha256.Stretches` along the invariant `PInv` shows that the
loop body, entered with a chaining value `h` in `xmm1`/`xmm2` and the byte-swap mask in `xmm8`,
leaves `compress h m` in `xmm1`/`xmm2`, where `m` is the block at `(%rsi)` read as sixteen
big-endian words. The round constants must be readable at `(%rax)`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64.Parser
open SszAsm SszAsm.Sha256 SszAsm.Lanes

public section

namespace SszAsm.HashPair

variable [WellFormedLayout prog]

/-- A stretch of the program after which the XMM registers satisfy `Q`. -/
abbrev StretchP (n n' : Nat) (Q : View → Prop) (s : MachineData) : Prop :=
  Eventually (step1 prog.toExecutable)
    (fun st => st.pc = prog.toExecutable.addrOf n' ∧ st.data.regs = s.regs ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df ∧ Q (view st.data))
    ⟨s, prog.toExecutable.addrOf n⟩

theorem Stretch.toP {n n' : Nat} {f : View → View} {s : MachineData} {Q : View → Prop}
    (h : Stretch n n' f s) (hq : Q (f (view s))) : StretchP n n' Q s := by
  refine eventually_trans _ _ _ _ h ?_
  rintro st ⟨h1, h2, h3, h4, h5⟩
  exact .done _ ⟨h1, h2, h3, h4, h5 ▸ hq⟩

theorem StretchP.trans {a b c : Nat} {Q R : View → Prop} {s : MachineData}
    (h1 : StretchP a b Q s)
    (h2 : ∀ s' : MachineData, s'.regs = s.regs → s'.dmem = s.dmem → Q (view s') →
      StretchP b c R s') : StretchP a c R s := by
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc⟩ ⟨hpc, hr, hm, hd, hq⟩
  simp only at hpc hr hm hd hq
  subst hpc
  refine eventually_trans _ _ _ _ (h2 d hr hm hq) ?_
  rintro st ⟨g1, g2, g3, g4, g5⟩
  exact .done _ ⟨g1, g2.trans hr, g3.trans hm, g4.trans hd, g5⟩

/-- The round constants, four to a vector, are readable at `a`. -/
@[expose] def KLoaded (m : Mem 64) (a : BitVec 64) : Prop :=
  ∀ g, g < 16 → Loads16 m (a + BitVec.ofNat 64 (16 * g)) (w4 K (4 * g))

/-- One pass through the loop body, up to the pointer update at its end. -/
theorem block (s : MachineData) (h : Hash) (d0 d1 d2 d3 : BitVec 128)
    (h0 : Loads16 s.dmem s.regs.rsi.toBitVec d0)
    (h1 : Loads16 s.dmem (s.regs.rsi.toBitVec + 16#64) d1)
    (h2 : Loads16 s.dmem (s.regs.rsi.toBitVec + 32#64) d2)
    (h3 : Loads16 s.dmem (s.regs.rsi.toBitVec + 48#64) d3)
    (hK : KLoaded s.dmem s.regs.rax.toBitVec)
    (hx1 : (view s).x1 = packABEF h) (hx2 : (view s).x2 = packCDGH h)
    (hx8 : (view s).x8 = bswapMask) :
    StretchP 6 159 (fun v => v.x1 = packABEF (compress h (msgWords d0 d1 d2 d3)) ∧
      v.x2 = packCDGH (compress h (msgWords d0 d1 d2 d3)) ∧ v.x8 = bswapMask) s := by
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h 0)
    ((stretch_load s d0 d1 d2 d3 h0 h1 h2 h3).toP (PInv.init h d0 d1 d2 d3 _ hx1 hx2 hx8)) ?_
  intro s0 hr hm hq
  have hk : Loads16 s0.dmem s0.regs.rax.toBitVec (w4 K (4 * 0)) := by
    rw [hm, hr]; simpa using hK 0 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (0 + 1))
    ((stretch_group0 s0 _ hk).toP (PInv.schedule_step _ rfl h _ 0 (by omega) hq)) ?_
  clear hk hq
  intro s1 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s1.dmem (s1.regs.rax.toBitVec + 16#64) (w4 K (4 * 1)) := by
    rw [hm, hr]; simpa using hK 1 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (1 + 1))
    ((stretch_group1 s1 _ hk).toP (PInv.schedule_step _ rfl h _ 1 (by omega) hq)) ?_
  clear hk hq
  intro s2 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s2.dmem (s2.regs.rax.toBitVec + 32#64) (w4 K (4 * 2)) := by
    rw [hm, hr]; simpa using hK 2 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (2 + 1))
    ((stretch_group2 s2 _ hk).toP (PInv.schedule_step _ rfl h _ 2 (by omega) hq)) ?_
  clear hk hq
  intro s3 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s3.dmem (s3.regs.rax.toBitVec + 48#64) (w4 K (4 * 3)) := by
    rw [hm, hr]; simpa using hK 3 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (3 + 1))
    ((stretch_group3 s3 _ hk).toP (PInv.schedule_step _ rfl h _ 3 (by omega) hq)) ?_
  clear hk hq
  intro s4 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s4.dmem (s4.regs.rax.toBitVec + 64#64) (w4 K (4 * 4)) := by
    rw [hm, hr]; simpa using hK 4 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (4 + 1))
    ((stretch_group4 s4 _ hk).toP (PInv.schedule_step _ rfl h _ 4 (by omega) hq)) ?_
  clear hk hq
  intro s5 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s5.dmem (s5.regs.rax.toBitVec + 80#64) (w4 K (4 * 5)) := by
    rw [hm, hr]; simpa using hK 5 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (5 + 1))
    ((stretch_group5 s5 _ hk).toP (PInv.schedule_step _ rfl h _ 5 (by omega) hq)) ?_
  clear hk hq
  intro s6 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s6.dmem (s6.regs.rax.toBitVec + 96#64) (w4 K (4 * 6)) := by
    rw [hm, hr]; simpa using hK 6 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (6 + 1))
    ((stretch_group6 s6 _ hk).toP (PInv.schedule_step _ rfl h _ 6 (by omega) hq)) ?_
  clear hk hq
  intro s7 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s7.dmem (s7.regs.rax.toBitVec + 112#64) (w4 K (4 * 7)) := by
    rw [hm, hr]; simpa using hK 7 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (7 + 1))
    ((stretch_group7 s7 _ hk).toP (PInv.schedule_step _ rfl h _ 7 (by omega) hq)) ?_
  clear hk hq
  intro s8 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s8.dmem (s8.regs.rax.toBitVec + 128#64) (w4 K (4 * 8)) := by
    rw [hm, hr]; simpa using hK 8 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (8 + 1))
    ((stretch_group8 s8 _ hk).toP (PInv.schedule_step _ rfl h _ 8 (by omega) hq)) ?_
  clear hk hq
  intro s9 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s9.dmem (s9.regs.rax.toBitVec + 144#64) (w4 K (4 * 9)) := by
    rw [hm, hr]; simpa using hK 9 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (9 + 1))
    ((stretch_group9 s9 _ hk).toP (PInv.schedule_step _ rfl h _ 9 (by omega) hq)) ?_
  clear hk hq
  intro s10 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s10.dmem (s10.regs.rax.toBitVec + 160#64) (w4 K (4 * 10)) := by
    rw [hm, hr]; simpa using hK 10 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (10 + 1))
    ((stretch_group10 s10 _ hk).toP (PInv.schedule_step _ rfl h _ 10 (by omega) hq)) ?_
  clear hk hq
  intro s11 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s11.dmem (s11.regs.rax.toBitVec + 176#64) (w4 K (4 * 11)) := by
    rw [hm, hr]; simpa using hK 11 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (11 + 1))
    ((stretch_group11 s11 _ hk).toP (PInv.schedule_step _ rfl h _ 11 (by omega) hq)) ?_
  clear hk hq
  intro s12 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s12.dmem (s12.regs.rax.toBitVec + 192#64) (w4 K (4 * 12)) := by
    rw [hm, hr]; simpa using hK 12 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (12 + 1))
    ((stretch_group12 s12 _ hk).toP (PInv.schedule_step _ rfl h _ 12 (by omega) hq)) ?_
  clear hk hq
  intro s13 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s13.dmem (s13.regs.rax.toBitVec + 208#64) (w4 K (4 * 13)) := by
    rw [hm, hr]; simpa using hK 13 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (13 + 1))
    ((stretch_group13 s13 _ hk).toP (PInv.schedule_step _ rfl h _ 13 (by omega) hq)) ?_
  clear hk hq
  intro s14 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s14.dmem (s14.regs.rax.toBitVec + 224#64) (w4 K (4 * 14)) := by
    rw [hm, hr]; simpa using hK 14 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (14 + 1))
    ((stretch_group14 s14 _ hk).toP (PInv.schedule_step _ rfl h _ 14 (by omega) hq)) ?_
  clear hk hq
  intro s15 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  have hk : Loads16 s15.dmem (s15.regs.rax.toBitVec + 240#64) (w4 K (4 * 15)) := by
    rw [hm, hr]; simpa using hK 15 (by omega)
  refine StretchP.trans (Q := PInv (schedule (msgWords d0 d1 d2 d3)) h (15 + 1))
    ((stretch_group15 s15 _ hk).toP (PInv.schedule_step _ rfl h _ 15 (by omega) hq)) ?_
  clear hk hq
  intro s16 hr' hm' hq
  replace hr := hr'.trans hr
  replace hm := hm'.trans hm
  clear hr' hm'
  exact (stretch_final s16).toP (PInv.final _ h _ hq)

end SszAsm.HashPair
