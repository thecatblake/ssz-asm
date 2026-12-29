import SszAsm.RootBytes

/-!
# Mixing a length into a root

    void ssz_mix_in_length(uint8_t *out /* rdi */, uint8_t *pair /* rsi */,
                           size_t length /* rdx */);

`pair` is 64 bytes whose first 32 are a root.  The procedure writes the length after the root,
as a little-endian 256-bit integer, and writes to `out` the hash of the 64 bytes: the root of
a list, `mix_in_length(root, length)`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Cryptography.Hash
open SszAsm.Merkle

namespace SszAsm.MixIn

def mix : Program := ⸨prog|
ssz_mix_in_length:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq %rdi, %rbx
  movq %rsi, %r12
  movq %rdx, %r13
  movq %r12, %rdi
  addq $32, %rdi
  movq $32, %rsi
  call ssz_zero
  movq %r13, 32(%r12)
  movq %rbx, %rdi
  movq %r12, %rsi
  call ssz_hash_pair
  popq %r13
  popq %r12
  popq %rbx
  ret
⸩

/-- The procedure with the procedures that follow it in the library. -/
abbrev prog : Program := mix ++ RootBytes.prog

variable [WellFormedLayout prog]

theorem zeroX (p : BitVec 64) (dst : List UInt8) (n : Nat) (F : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog (some "ssz_zero") ra
      (fun t => SysV.Call 0 (Eq (dst.At p) ⋆ F) ra t ∧
        (t.regs.rdi.toBitVec = p ∧ t.regs.rsi.toNat = n ∧ dst.length = n))
      (fun t s => SysV.Ret 0 (Eq ((List.replicate n 0).At p) ⋆ F) ra t s) :=
  CallSpec.of_slice (Zero.zero_spec p dst n F ra)

theorem hashX (out inp : BitVec 64) (dst : List UInt8) (msg : ByteArray) (F : Mem 64 → Prop)
    (ra : Int64) :
    CallSpec prog (some "ssz_hash_pair") ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (msg.data.toList.At inp) ⋆ F)) ra t ∧
        (t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧ dst.length = 32 ∧
          msg.size = 64))
      (fun t s => SysV.Ret 0 (Eq ((sha256 msg).data.toList.At out) ⋆
        (Eq (msg.data.toList.At inp) ⋆ F)) ra t s) :=
  CallSpec.of_slice (Sha.hashPair_spec out inp dst msg F ra)

omit [WellFormedLayout prog] in
theorem owned32 (r0 : BitVec 64) :
    Owned 32 (r0 - 32) = Owned 8 (r0 - 24) ⋆ (Owned 8 (r0 - 16) ⋆ (Owned 8 (r0 - 8) ⋆
      Owned 8 (r0 - 32))) := by
  rw [show Owned 32 = Owned (8 + 24) from rfl, Owned.split 8 24 _ (by decide),
    show Owned 24 = Owned (8 + 16) from rfl, Owned.split 8 16 _ (by decide),
    show Owned 16 = Owned (8 + 8) from rfl, Owned.split 8 8 _ (by decide)]
  rw [show r0 - 32 + BitVec.ofNat 64 8 = r0 - 24 by bv_omega,
    show r0 - 24 + BitVec.ofNat 64 8 = r0 - 16 by bv_omega,
    show r0 - 16 + BitVec.ofNat 64 8 = r0 - 8 by bv_omega]
  ac_rfl

/-- What the procedure keeps on the stack between prologue and epilogue. -/
def Fr (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 t.regs.r13.toBitVec.toInt).At (t.regs.rsp.toBitVec - 24)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (t.regs.rsp.toBitVec - 16)) ⋆
  (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8)) ⋆
  (RetCell ra t.regs.rsp.toBitVec ⋆ R)))

/-- The state between the calls. -/
def St (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out P : BitVec 64) (v : UInt64)
    (X : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = out ∧ s.regs.r12.toBitVec = P ∧ s.regs.r13 = v ∧
  s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24 ∧ s.df = false ∧
  (s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (X ⋆ Fr t ra R))

omit [WellFormedLayout prog] in
theorem regroupA {m : Mem 64} {c1 c2 c3 ret o32 d rt j R : Mem 64 → Prop}
    (h : m =⋆ c1 ⋆ (c2 ⋆ (c3 ⋆ (ret ⋆ (o32 ⋆ (d ⋆ (rt ⋆ (j ⋆ R)))))))) :
    m =⋆ o32 ⋆ (j ⋆ ((d ⋆ rt) ⋆ (c1 ⋆ (c2 ⋆ (c3 ⋆ (ret ⋆ R)))))) := by
  refine cast (congrFun ?_ m) h
  ac_rfl

/-- Save the registers, keep the arguments, and zero the second half of the pair. -/
theorem prologue (out P : BitVec 64) (dst root junk : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 32 (t.regs.rsp.toBitVec - 32) ⋆
        (Eq (dst.At out) ⋆ (Eq ((root ++ junk).At P) ⋆ R))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hrdi : t.regs.rdi.toBitVec = out) (hrsi : t.regs.rsi.toBitVec = P)
    (hroot : root.length = 32) (hjunk : junk.length = 32) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 11 ∧
        St t ra R out P t.regs.rdx ((Eq (dst.At out) ⋆ Eq (root.At P)) ⋆
          Eq ((List.replicate 32 0).At (P + 32#64))) st.data)
      ⟨t, prog.toExecutable.addrOf 0⟩ := by
  rw [owned32, At2 root junk P (by rw [hroot, hjunk]; decide), hroot] at hmem
  simp only [sep_assoc] at hmem
  obtain ⟨b24, hb24, hmem⟩ := Owned.elim (rot2 hmem)
  obtain ⟨b16, hb16, hmem⟩ := Owned.elim (rot3 hmem)
  obtain ⟨b8, hb8, hmem⟩ := Owned.elim (rot4 hmem)
  have g1 := rot2 (Mem.storeInt_sep _ 8 b8 _ _ ⟨hmem, hb8⟩ t.regs.rbx.toBitVec.toInt)
  have g2 := rot3 (Mem.storeInt_sep _ 8 b16 _ _ ⟨g1, hb16⟩ t.regs.r12.toBitVec.toInt)
  have g3 := Mem.storeInt_sep _ 8 b24 _ _ ⟨g2, hb24⟩ t.regs.r13.toBitVec.toInt
  have hm := regroupA g3
  sym =>
  kstep 1
  case h_mem => tactic => kmem' hmem
  case h_len => exact hb8
  kstep 1
  case h_mem => tactic => kmem' g1
  case h_len => exact hb16
  kstep 1
  case h_mem => tactic => kmem' g2
  case h_len => exact hb24
  kstep 6
  tactic =>
  rename_i vrdi _
  have hvrdi : vrdi = 32#64 + t.regs.rsi.toBitVec := by kval
  refine sysv_call_at (k := 10) (lbl := "ssz_zero") (by decide +kernel) (by decide +kernel)
    (zeroX (P + 32#64) junk 32 ((Eq (dst.At out) ⋆ Eq (root.At P)) ⋆ Fr t ra R) _) _ ?_ ?_
    hdf ?_ ?_
  · kmem' hm
  · show (t.regs.rsp.toBitVec - 8 - 8 - 8).toNat % 16 = 0
    bv_omega
  · refine ⟨?_, rfl, hjunk⟩
    show vrdi = _
    rw [hvrdi, hrsi, BitVec.add_comm]
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, hsaved.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, ?_,
      hdf', ?_⟩
    · rw [hsaved.1]; exact hrdi
    · rw [hsaved.2.2.1]; exact hrsi
    · rw [hsaved.2.2.2.1]
    · rw [hrsp]; show t.regs.rsp.toBitVec - 8 - 8 - 8 = _; bv_omega
    · have h2 : s'.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8 - 8 - 8 - 8) ⋆
          (Eq ((List.replicate 32 0).At (P + 32#64)) ⋆
            ((Eq (dst.At out) ⋆ Eq (root.At P)) ⋆ Fr t ra R)) := hm'
      rw [show t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 = t.regs.rsp.toBitVec - 32 by bv_omega] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

/-- The 64 bytes that are hashed: the root, then the length as 32 little-endian bytes. -/
def pairOf (root : List UInt8) (v : UInt64) : List UInt8 :=
  root ++ (Int.toBytes 8 v.toBitVec.toInt ++ List.replicate 24 0)

/-- Write the length and hash the pair. -/
theorem store_hash (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out P : BitVec 64)
    (v : UInt64) (dst root : List UInt8) (s : MachineData)
    (h : St t ra R out P v ((Eq (dst.At out) ⋆ Eq (root.At P)) ⋆
      Eq ((List.replicate 32 0).At (P + 32#64))) s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdst : dst.length = 32)
    (hroot : root.length = 32) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 15 ∧
        St t ra R out P v (Eq ((sha256 (bytesOf (pairOf root v))).data.toList.At out) ⋆
          Eq ((pairOf root v).At P)) st.data)
      ⟨s, prog.toExecutable.addrOf 11⟩ := by
  obtain ⟨hbx, h12, h13, hbp, h14, h15, hsp, hdf, hmem⟩ := h
  subst h12
  subst h13
  have e32 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32 := by rw [hsp]; bv_omega
  rw [show (List.replicate 32 (0 : UInt8)) = List.replicate 8 0 ++ List.replicate 24 0 from rfl,
    At2 _ _ _ (by decide), List.length_replicate] at hmem
  have hs : s.dmem =⋆ Eq ((List.replicate 8 (0 : UInt8)).At (s.regs.r12.toBitVec + 32#64)) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Eq (dst.At out) ⋆ (Eq (root.At s.regs.r12.toBitVec) ⋆
        (Eq ((List.replicate 24 (0 : UInt8)).At (s.regs.r12.toBitVec + 32#64 + BitVec.ofNat 64 8)) ⋆
          Fr t ra R)))) := by
    refine cast (congrFun ?_ _) hmem
    ac_rfl
  have hst := Mem.storeInt_sep _ 8 _ _ _ ⟨hs, List.length_replicate⟩ s.regs.r13.toBitVec.toInt
  have e3 : Eq ((pairOf root s.regs.r13).At s.regs.r12.toBitVec) = Eq (root.At s.regs.r12.toBitVec) ⋆
      (Eq ((Int.toBytes 8 s.regs.r13.toBitVec.toInt).At (s.regs.r12.toBitVec + 32#64)) ⋆
        Eq ((List.replicate 24 (0 : UInt8)).At (s.regs.r12.toBitVec + 32#64 + BitVec.ofNat 64 8))) := by
    have := At3 root (Int.toBytes 8 s.regs.r13.toBitVec.toInt) (List.replicate 24 0) s.regs.r12.toBitVec
      (by rw [hroot, Int.toBytes_length, List.length_replicate]; decide)
    rw [hroot, Int.toBytes_length] at this
    exact this
  have hm : (s.dmem.storeInt (s.regs.r12.toBitVec + 32#64) 8 s.regs.r13.toBitVec.toInt) =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (dst.At out) ⋆
        (Eq ((pairOf root s.regs.r13).At s.regs.r12.toBitVec) ⋆ Fr t ra R)) := by
    rw [e32, e3]
    refine cast (congrFun ?_ _) hst
    ac_rfl
  sym =>
  kstep 1
  case h_mem => tactic => kmem' hs
  case h_len => exact List.length_replicate
  kstep 2
  tactic =>
  refine sysv_call_at (k := 14) (lbl := "ssz_hash_pair") (by decide +kernel)
    (by decide +kernel)
    (hashX out s.regs.r12.toBitVec dst (bytesOf (pairOf root s.regs.r13)) (Fr t ra R) _) _ ?_ ?_ hdf ?_ ?_
  · kmem' hm
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  · refine ⟨hbx, rfl, hdst, ?_⟩
    show (pairOf root s.regs.r13).length = 64
    simp [pairOf, hroot, Int.toBytes_length]
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hbx
    · rw [hsaved.2.2.1]
    · exact hsaved.2.2.2.1
    · rw [hsaved.2.1]; exact hbp
    · rw [hsaved.2.2.2.2.1]; exact h14
    · rw [hsaved.2.2.2.2.2]; exact h15
    · rw [hrsp]; exact hsp
    · have h2 : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((sha256 (bytesOf (pairOf root s.regs.r13))).data.toList.At out) ⋆
            (Eq ((pairOf root s.regs.r13).At s.regs.r12.toBitVec) ⋆ Fr t ra R)) := hm'
      rw [e32] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

omit [WellFormedLayout prog] in
theorem regroupE {m : Mem 64} {c1 c2 c3 ret o32 X R : Mem 64 → Prop}
    (h : m =⋆ o32 ⋆ (X ⋆ (c1 ⋆ (c2 ⋆ (c3 ⋆ (ret ⋆ R)))))) :
    m =⋆ c1 ⋆ (c2 ⋆ (c3 ⋆ (ret ⋆ (o32 ⋆ (X ⋆ R))))) := by
  refine cast (congrFun ?_ m) h
  ac_rfl

/-- Restore the registers and return. -/
theorem epilogue (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out P : BitVec 64)
    (v : UInt64) (X : Mem 64 → Prop) (s : MachineData) (h : St t ra R out P v X s) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 32 (X ⋆ R) ra t st.data)
      ⟨s, prog.toExecutable.addrOf 15⟩ := by
  obtain ⟨-, -, -, hbp, h14, h15, hsp, hdf, hmem⟩ := h
  unfold Fr at hmem
  have hmem0 := regroupE hmem
  have e24 : t.regs.rsp.toBitVec - 24 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16 = s.regs.rsp.toBitVec + 8 := by rw [hsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec + 16 := by rw [hsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24 := by rw [hsp]; bv_omega
  have hm := hmem0
  rw [RetCell, e24, e16, e8] at hm
  rw [show (Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec =
    (Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 24) by rw [← e0]] at hm
  have g12 := rot2 hm
  have gbx := rot3 hm
  have gret := rot4 hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => kmem'' g12
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => kmem'' gbx
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem => tactic => kmem'' gret
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have rt : ∀ x : UInt64, ({ toBitVec := BitVec.ofInt 64 (Int.ofBytes
      (Int.toBytes 8 x.toBitVec.toInt)) } : UInt64) = x := fun x => by
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  refine .done _ ⟨?_, ?_, hdf, ⟨rt _, hbp, rt _, rt _, h14, h15⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · show s.regs.rsp.toBitVec + 8 + 8 + 8 + 8 = _
    rw [hsp]; bv_omega
  · have k1 := Owned.intro hmem0 (Int.toBytes_length 8 _)
    have k2 := Owned.intro (rot2 k1) (Int.toBytes_length 8 _)
    have k3 := Owned.intro (rot3 k2) (Int.toBytes_length 8 _)
    have k4 := Owned.intro (rot4 k3) (Int.toBytes_length 8 _)
    show s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Owned 32 (t.regs.rsp.toBitVec - 32) ⋆ (X ⋆ R))
    rw [owned32]
    refine cast (congrFun ?_ _) k4
    ac_rfl

/-- `ssz_mix_in_length`: the pair becomes the root followed by the length, and `out` its
hash. -/
theorem mix_spec (out P : BitVec 64) (dst root junk : List UInt8) (v : UInt64)
    (R : Mem 64 → Prop) (ra : Int64) (hroot : root.length = 32) (hjunk : junk.length = 32) :
    CallSpec prog (some "ssz_mix_in_length") ra
      (fun t =>
        SysV.Call 32 (Eq (dst.At out) ⋆ (Eq ((root ++ junk).At P) ⋆ R)) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = P ∧ t.regs.rdx = v ∧
        dst.length = 32)
      (fun t s =>
        SysV.Ret 32 (Eq ((sha256 (bytesOf (pairOf root v))).data.toList.At out) ⋆
          (Eq ((pairOf root v).At P) ⋆ R)) ra t s) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst⟩
  subst hrdx
  refine eventually_trans _ _ _ _
    (prologue out P dst root junk R ra t hmem hal hdf hrdi hrsi hroot hjunk) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hs1⟩
  dsimp only at hpc1 hs1
  subst hpc1
  refine eventually_trans _ _ _ _
    (store_hash t ra R out P _ dst root s1 hs1 hal hdst hroot) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hs2⟩
  dsimp only at hpc2 hs2
  subst hpc2
  refine eventually_weaken _ _ _ _ ?_ (epilogue t ra R out P _ _ s2 hs2)
  rintro st ⟨hpc, hsp, hdf', hsaved, hm⟩
  refine ⟨hpc, hsp, hdf', hsaved, ?_⟩
  refine cast (congrFun ?_ _) hm
  simp only [sep_assoc]

end SszAsm.MixIn
