import SszAsm.Sha.Core
import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# The hash procedure

`hashBody load` computes SHA-256 of a 64-byte message whose first block `load` puts in the
schedule registers, and writes the 32-byte digest to `rdi`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Cryptography.Hash

namespace SszAsm.Sha

/-- The initialisation of the hash procedure: masks and the initial hash value. -/
abbrev initP : Program := init maskC0 maskC1 revC0 revC1 ivA0 ivA1 ivC0 ivC1

/-- The body of a hash procedure around a block loader. -/
abbrev hashBody (load : Program) : Program := initP ++ (load ++ (core ++ storeRet))

theorem storeRet_usedLabels : storeRet.usedLabels = [] := rfl

theorem Keep.rsp {s s' : MachineData} (h : Keep s s') : s'.regs.rsp = s.regs.rsp := by
  rw [h.regs]
theorem Keep.rdi {s s' : MachineData} (h : Keep s s') : s'.regs.rdi = s.regs.rdi := by
  rw [h.regs]
theorem Keep.rsi {s s' : MachineData} (h : Keep s s') : s'.regs.rsi = s.regs.rsi := by
  rw [h.regs]

theorem Keep.call {s s' : MachineData} (h : Keep s s') {d : Nat} {R : Mem 64 → Prop} {ra : Int64}
    (hc : SysV.Call d R ra s) : SysV.Call d R ra s' := by
  obtain ⟨ha, hd, hm⟩ := hc
  refine ⟨?_, h.df.trans hd, ?_⟩
  · unfold EntryAligned at ha ⊢; rw [h.rsp]; exact ha
  · rw [h.rsp, h.dmem]; exact hm

theorem Keep.ret {s s' u : MachineData} (h : Keep s s') {d : Nat} {R : Mem 64 → Prop} {ra : Int64}
    (hr : SysV.Ret d R ra s' u) : SysV.Ret d R ra s u := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  rw [h.rsp] at h1 h4
  refine ⟨h1, h2, ?_, h4⟩
  unfold SavedRegs at h3 ⊢
  rw [h.regs] at h3
  exact h3

/-- The digest bytes, as the store fragment writes them. -/
theorem stored_digest (H : Sha256.State) (h1 h2) :
    Int.toBytes 16 ((BitVec.unpack (w := .W128) .W64 true (stC H) (stA H) h1).shuffleBytes
        (w := .W128) (kvec revC0 revC1)).toInt ++
      Int.toBytes 16 ((BitVec.unpack (w := .W128) .W64 false (stC H) (stA H) h2).shuffleBytes
        (w := .W128) (kvec revC0 revC1)).toInt =
      (Sha256.digest H).data.toList := by
  rw [store_abcd, store_efgh, toBytes_cat16, toBytes_cat16, Sha256.digest_eq_bytes]
  rfl

set_option maxHeartbeats 1000000 in
/-- A hash procedure writes the digest of the block its loader reads, followed by the padding
block of a 64-byte message. -/
theorem hashBody_spec (load : Program) (hl : load.usedLabels = [])
    (P Pin : MachineData → Prop) (w : Sha256.Window)
    (hload : LoadSpec load P (words w.w0 w.w1 w.w2 w.w3) (words w.w4 w.w5 w.w6 w.w7)
      (words w.w8 w.w9 w.w10 w.w11) (words w.w12 w.w13 w.w14 w.w15))
    (hP : ∀ t s, Pin t → Keep t s → s.zmms.get (.xmm .mm8) = kvec maskC0 maskC1 → P s)
    [WellFormedLayout (hashBody load)] (out : BitVec 64) (dst : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (hashBody load) none ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ R) ra t ∧ t.regs.rdi.toBitVec = out ∧
        dst.length = 32 ∧ Pin t)
      (fun t s => SysV.Ret 0 (Eq ((Sha256.digest
          (compressW (compressW Sha256.initial w) padWindow)).data.toList.At out) ⋆ R) ra t s) := by
  have hc := core_step
  have lcs : (core ++ storeRet).usedLabels = [] := by
    rw [usedLabels_append, hc.2, storeRet_usedLabels]; rfl
  have llcs : (load ++ (core ++ storeRet)).usedLabels = [] := by
    rw [usedLabels_append, hl, lcs]; rfl
  -- core, then store and return
  have C3 : ∀ [WellFormedLayout (core ++ storeRet)], CallSpec (core ++ storeRet) none ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ R) ra t ∧ t.regs.rdi.toBitVec = out ∧
        dst.length = 32 ∧ (view t).v = ofSW Sha256.initial w ∧ (view t).rev = kvec revC0 revC1)
      (fun t s => SysV.Ret 0 (Eq ((Sha256.digest
          (compressW (compressW Sha256.initial w) padWindow)).data.toList.At out) ⋆ R) ra t s) := by
    intro _
    refine CallSpec.append (fun {L} => hc.1 L)
      (fun {_} => storeRet_spec out dst
        (stA (compressW (compressW Sha256.initial w) padWindow))
        (stC (compressW (compressW Sha256.initial w) padWindow)) (kvec revC0 revC1) R ra)
      (fun _ _ => trivial) ?_ ?_ (labelClosed_of_usedLabels hc.2)
      (labelClosed_of_usedLabels storeRet_usedLabels)
    · rintro s₀ s₁ ⟨hcall, hrdi, hlen, hv, hrev⟩ ⟨hk, hview⟩
      obtain ⟨a, c, r⟩ := coreV_spec (view s₀) Sha256.initial w hv
      rw [← hview] at a c r
      exact ⟨hk.call hcall, by rw [hk.rdi]; exact hrdi, hlen, a, c, r.trans hrev⟩
    · rintro s₀ s₁ s₂ - ⟨hk, -⟩ hret
      rw [stored_digest] at hret
      exact hk.ret hret
  -- load, then the above
  have C2 : ∀ [WellFormedLayout (load ++ (core ++ storeRet))],
      CallSpec (load ++ (core ++ storeRet)) none ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ R) ra t ∧ t.regs.rdi.toBitVec = out ∧
        dst.length = 32 ∧ P t ∧ (view t).v.abef = stA Sha256.initial ∧
        (view t).v.cdgh = stC Sha256.initial ∧ (view t).rev = kvec revC0 revC1)
      (fun t s => SysV.Ret 0 (Eq ((Sha256.digest
          (compressW (compressW Sha256.initial w) padWindow)).data.toList.At out) ⋆ R) ra t s) := by
    intro _
    refine CallSpec.append (fun {L} => hload L) (fun {_} => C3)
      (fun _ h => h.2.2.2.1) ?_ ?_ (labelClosed_of_usedLabels hl) (labelClosed_of_usedLabels lcs)
    · rintro s₀ s₁ ⟨hcall, hrdi, hlen, -, ha, hcd, hrev⟩ ⟨hk, hview⟩
      refine ⟨hk.call hcall, by rw [hk.rdi]; exact hrdi, hlen, ?_, ?_⟩
      · rw [hview, ofSW, ← ha, ← hcd]
      · rw [hview]; exact hrev
    · rintro s₀ s₁ s₂ - ⟨hk, -⟩ hret
      exact hk.ret hret
  -- init, then the above
  refine CallSpec.append (fun {L} => init_step _ _ _ _ _ _ _ _ L) (fun {_} => C2)
    (fun _ _ => trivial) ?_ ?_ (labelClosed_of_usedLabels (init_usedLabels _ _ _ _ _ _ _ _))
    (labelClosed_of_usedLabels llcs)
  · rintro s₀ s₁ ⟨hcall, hrdi, hlen, hpin⟩ ⟨hk, hview⟩
    have hm : s₁.zmms.get (.xmm .mm8) = kvec maskC0 maskC1 := congrArg X.mask hview
    refine ⟨hk.call hcall, by rw [hk.rdi]; exact hrdi, hlen, hP s₀ s₁ hpin hk hm, ?_, ?_, ?_⟩
    · exact (congrArg (fun x => x.v.abef) hview).trans kvec_ivA
    · exact (congrArg (fun x => x.v.cdgh) hview).trans kvec_ivC
    · exact congrArg X.rev hview
  · rintro s₀ s₁ s₂ - ⟨hk, -⟩ hret
    exact hk.ret hret

end SszAsm.Sha
