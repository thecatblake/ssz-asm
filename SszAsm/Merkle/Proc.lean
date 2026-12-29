import SszAsm.Merkle.Region
import SszAsm.Call

/-!
# Merkleization of the nodes in a buffer

    void ssz_merkleize(uint8_t *work /* rdi */, size_t count /* rsi */, size_t depth /* rdx */);

`work` holds 64 scratch bytes, then `count ≥ 1` nodes of 32 bytes, then room for one more node.
The procedure reduces the nodes level by level, `depth` times, in place: at each level an odd
node count is padded with the root of the all-zero subtree of that level, which the procedure
keeps in the scratch bytes and hashes with itself to go one level up.  The root of the tree is
left in the first node, at `work + 64`.

This file proves that the procedure computes `run`, a function on the bytes of the buffer that
follows the procedure step by step.  That `run` is the SSZ merkle root is `SszAsm.Merkle.Walk`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open EthLib.Cryptography.Hash

namespace SszAsm.Merkle

def merkleize : Program := ⸨prog|
ssz_merkleize:
  pushq %rbx
  pushq %r12
  pushq %r13
  pushq %r14
  pushq %r15
  movq %rdi, %rbx
  movq %rsi, %r12
  movq %rdx, %r14
  movq $64, %rsi
  call ssz_zero
ssz_merkleize_level:
  subq $0, %r14
  jz ssz_merkleize_done
  testq $1, %r12
  jz ssz_merkleize_even
  movq %r12, %rdi
  shlq $5, %rdi
  addq %rbx, %rdi
  addq $64, %rdi
  movq %rbx, %rsi
  movq $32, %rdx
  call ssz_serialize_bytes
  addq $1, %r12
ssz_merkleize_even:
  shrq $1, %r12
  movq $0, %r13
ssz_merkleize_pair:
  movq %r13, %rdi
  shlq $5, %rdi
  addq %rbx, %rdi
  addq $64, %rdi
  movq %r13, %rsi
  shlq $6, %rsi
  addq %rbx, %rsi
  addq $64, %rsi
  call ssz_hash_pair
  addq $1, %r13
  cmpq %r12, %r13
  jne ssz_merkleize_pair
  movq %rbx, %rdi
  movq %rbx, %rsi
  call ssz_hash_pair
  movq %rbx, %rdi
  addq $32, %rdi
  movq %rbx, %rsi
  movq $32, %rdx
  call ssz_serialize_bytes
  subq $1, %r14
  jmp ssz_merkleize_level
ssz_merkleize_done:
  popq %r15
  popq %r14
  popq %r13
  popq %r12
  popq %rbx
  ret
⸩

/-- The procedure with the procedures it calls. -/
abbrev prog : Program := merkleize ++ (Zero.zero ++ (Bytes.copy ++ Sha.hashPair))


variable [WellFormedLayout prog]

theorem zeroAt (W : BitVec 64) (l : List UInt8) (o n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    CallSpec prog (some "ssz_zero") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        (t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧ t.regs.rsi.toNat = n))
      (fun t s => SysV.Ret 0 (Eq ((put l o (List.replicate n 0)).At W) ⋆ R) ra t s) :=
  CallSpec.of_slice (zeroAt_spec W l o n R ra ho hl)

theorem copyAt (W : BitVec 64) (l : List UInt8) (o k n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (hk : k + n ≤ o) (ho : o + n ≤ l.length)
    (hl : l.length ≤ 2 ^ 64) :
    CallSpec prog (some "ssz_serialize_bytes") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        (t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧
        t.regs.rsi.toBitVec = W + BitVec.ofNat 64 k ∧ t.regs.rdx.toNat = n))
      (fun t s => SysV.Ret 0 (Eq ((put l o (slice l k n)).At W) ⋆ R) ra t s) :=
  CallSpec.of_slice (copyAt_spec W l o k n R ra hk ho hl)

theorem hashAt (W : BitVec 64) (l : List UInt8) (o k : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (hk : k + 64 ≤ l.length) (hl : l.length ≤ 2 ^ 64)
    (hok : o + 32 ≤ k ∨ o = k) :
    CallSpec prog (some "ssz_hash_pair") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ R) ra t ∧
        (t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧
        t.regs.rsi.toBitVec = W + BitVec.ofNat 64 k))
      (fun t s => SysV.Ret 0 (Eq ((hashInto l o k).At W) ⋆ R) ra t s) :=
  CallSpec.of_slice (hashAt_spec W l o k R ra hk hl hok)

theorem owned48 (r0 : BitVec 64) :
    Owned 48 (r0 - 48) = Owned 8 (r0 - 48) ⋆ (Owned 8 (r0 - 40) ⋆ (Owned 8 (r0 - 32) ⋆
      (Owned 8 (r0 - 24) ⋆ (Owned 8 (r0 - 16) ⋆ Owned 8 (r0 - 8))))) := by
  rw [show Owned 48 (r0 - 48) = Owned (8 + 40) (r0 - 48) from rfl, Owned.split 8 40 _ (by decide),
    show Owned 40 = Owned (8 + 32) from rfl, Owned.split 8 32 _ (by decide),
    show Owned 32 = Owned (8 + 24) from rfl, Owned.split 8 24 _ (by decide),
    show Owned 24 = Owned (8 + 16) from rfl, Owned.split 8 16 _ (by decide),
    show Owned 16 = Owned (8 + 8) from rfl, Owned.split 8 8 _ (by decide)]
  rw [show r0 - 48 + 8#64 = r0 - 40 by bv_omega, show r0 - 40 + 8#64 = r0 - 32 by bv_omega,
    show r0 - 32 + 8#64 = r0 - 24 by bv_omega, show r0 - 24 + 8#64 = r0 - 16 by bv_omega,
    show r0 - 16 + 8#64 = r0 - 8 by bv_omega]

section
variable {a b c d e f g r : Mem 64 → Prop} {m : Mem 64}
theorem rot8 {i : Mem 64 → Prop}
    (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (i ⋆ r)))))))) :
    m =⋆ i ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ r))))))) := by
  rw [sep_comm_l g i r, sep_comm_l f i, sep_comm_l e i, sep_comm_l d i, sep_comm_l c i,
    sep_comm_l b i, sep_comm_l a i] at h
  exact h
theorem rot7 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ r))))))) :
    m =⋆ g ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ r)))))) := by
  rw [sep_comm_l f g r, sep_comm_l e g, sep_comm_l d g, sep_comm_l c g, sep_comm_l b g,
    sep_comm_l a g] at h
  exact h
end

/-- What the procedure keeps on the stack and does not touch between prologue and epilogue:
the caller's callee-saved registers, the return address, and the caller's frame. -/
def Frame (t : MachineData) (r0 : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 t.regs.r15.toBitVec.toInt).At (r0 - 40)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r14.toBitVec.toInt).At (r0 - 32)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r13.toBitVec.toInt).At (r0 - 24)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (r0 - 16)) ⋆
  (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (r0 - 8)) ⋆
  (RetCell ra r0 ⋆ R)))))

/-- The state between the prologue and the epilogue. -/
def Inv (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (n d : Nat) (buf : List UInt8)
    (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = W ∧ s.regs.rbp = bp ∧ s.regs.r12.toNat = n ∧ s.regs.r14.toNat = d ∧
  s.regs.rsp.toBitVec = r0 - 40 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.df = false ∧
  (s.dmem =⋆ Owned 8 (r0 - 48) ⋆ (Eq (buf.At W) ⋆ Fr))

omit [WellFormedLayout prog] in
theorem bv_sub_sub (x a b : BitVec 64) : x - a - b = x - (a + b) := by bv_omega

macro "kmem'" h:term : tactic => `(tactic| (
  simp (config := { zetaDelta := true }) only [addr_norm, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Int64.toBitVec_ofNat, int64_zero_toBitVec, BitVec.add_zero, bv_add_zero_lit,
    bv_sub_sub, BitVec.reduceAdd]; exact $h))

omit [WellFormedLayout prog] in
theorem reorder8 (a b c d e f g h r : Mem 64 → Prop) :
    (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (h ⋆ r)))))))) =
      (a ⋆ (h ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ r)))))))) := by
  ac_rfl

/-- A state at directive `k` of the program satisfying the invariant. -/
def AtInv (k : Nat) (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (n d : Nat) (buf : List UInt8)
    (st : MachineState) : Prop :=
  st.pc = prog.toExecutable.addrOf k ∧ Inv bp W r0 Fr n d buf st.data

macro "kmem''" h:term : tactic => `(tactic| (
  simp (config := { zetaDelta := true }) only [addr_norm, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Int64.toBitVec_ofNat, int64_zero_toBitVec, BitVec.add_zero, bv_add_zero_lit,
    BitVec.add_assoc, BitVec.reduceAdd]; exact $h))

theorem prologue (W : BitVec 64) (buf : List UInt8) (n d : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 48) ⋆ (Eq (buf.At W) ⋆ R)))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hrdi : t.regs.rdi.toBitVec = W) (hrsi : t.regs.rsi.toNat = n) (hrdx : t.regs.rdx.toNat = d)
    (hlen : 64 ≤ buf.length) (hl : buf.length ≤ 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (AtInv 11 t.regs.rbp W t.regs.rsp.toBitVec (Frame t t.regs.rsp.toBitVec ra R) n d
        (put buf 0 (List.replicate 64 0)))
      ⟨t, prog.toExecutable.addrOf 0⟩ := by
  rw [owned48] at hmem
  simp only [sep_assoc] at hmem
  obtain ⟨b48, hb48, hmem⟩ := Owned.elim (rot2 hmem)
  obtain ⟨b40, hb40, hmem⟩ := Owned.elim (rot3 hmem)
  obtain ⟨b32, hb32, hmem⟩ := Owned.elim (rot4 hmem)
  obtain ⟨b24, hb24, hmem⟩ := Owned.elim (rot5 hmem)
  obtain ⟨b16, hb16, hmem⟩ := Owned.elim (rot6 hmem)
  obtain ⟨b8, hb8, hmem⟩ := Owned.elim (rot7 hmem)
  have g1 := rot2 (Mem.storeInt_sep _ 8 b8 _ _ ⟨hmem, hb8⟩ t.regs.rbx.toBitVec.toInt)
  have g2 := rot3 (Mem.storeInt_sep _ 8 b16 _ _ ⟨g1, hb16⟩ t.regs.r12.toBitVec.toInt)
  have g3 := rot4 (Mem.storeInt_sep _ 8 b24 _ _ ⟨g2, hb24⟩ t.regs.r13.toBitVec.toInt)
  have g4 := rot5 (Mem.storeInt_sep _ 8 b32 _ _ ⟨g3, hb32⟩ t.regs.r14.toBitVec.toInt)
  have g5 := rot6 (Mem.storeInt_sep _ 8 b40 _ _ ⟨g4, hb40⟩ t.regs.r15.toBitVec.toInt)
  have hm := Owned.intro g5 hb48
  rw [reorder8] at hm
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
  kstep 1
  case h_mem => tactic => kmem' g3
  case h_len => exact hb32
  kstep 1
  case h_mem => tactic => kmem' g4
  case h_len => exact hb40
  kstep 4
  tactic =>
  refine sysv_call_at (k := 10) (lbl := "ssz_zero") (by decide +kernel) (by decide +kernel)
    (zeroAt W buf 0 64 (Frame t t.regs.rsp.toBitVec ra R) _ (by omega) hl) _ ?_ ?_ hdf ?_ ?_
  · kmem' hm
  · show (t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8).toNat % 16 = 0
    bv_omega
  · exact ⟨(by simp; exact hrdi), rfl⟩
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, hsaved.2.1, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hrdi
    · rw [hsaved.2.2.1]; exact hrsi
    · rw [hsaved.2.2.2.2.1]; exact hrdx
    · rw [hrsp]; show t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8 = _; bv_omega
    · rw [hrsp]; show (t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8).toNat % 16 = 0; bv_omega
    · have e : ∀ x : BitVec 64, x - 8 - 8 - 8 - 8 - 8 - 8 = x - 48 := fun x => by bv_omega
      exact e t.regs.rsp.toBitVec ▸ hm'

/-! ## Arithmetic on the registers -/

omit [WellFormedLayout prog] in
theorem addr32 (b x : BitVec 64) (n : Nat) (hx : x.toNat = n) (hn : 64 + 32 * n < 2 ^ 64) :
    64#64 + (b + x <<< 5) = b + BitVec.ofNat 64 (64 + 32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, hx]
  omega

omit [WellFormedLayout prog] in
theorem addr64 (b x : BitVec 64) (n : Nat) (hx : x.toNat = n) (hn : 64 + 64 * n < 2 ^ 64) :
    64#64 + (b + x <<< 6) = b + BitVec.ofNat 64 (64 + 64 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, hx]
  omega

omit [WellFormedLayout prog] in
theorem and_one_eq_zero (x : BitVec 64) :
    (x &&& 1#64 == BitVec.zero 64) = decide (x.toNat % 2 = 0) := by
  have h : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  by_cases h0 : x.toNat % 2 = 0
  · simp only [h0, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
  · simp only [h0, decide_false, beq_eq_false_iff_ne]
    intro hc; apply h0; rw [← h, hc]; rfl

macro "kval" : tactic => `(tactic|
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.sub_zero])

/-! ## The blocks of the procedure -/

/-- Depth zero: leave the loop. -/
theorem level_done (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (n : Nat) (buf : List UInt8)
    (s : MachineData) (h : Inv bp W r0 Fr n 0 buf s) :
    Eventually (step1 prog.toExecutable) (AtInv 50 bp W r0 Fr n 0 buf)
      ⟨s, prog.toExecutable.addrOf 11⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.r14.toBitVec := by kval
  have hzf : (v == BitVec.zero 64) = true := by
    rw [hv, beq_iff_eq]; exact BitVec.eq_of_toNat_eq hr14
  simp only [hzf, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, hrbx, hbp, hr12, ?_, hrsp, hal, hdf, hmem⟩
  show v.toNat = 0
  rw [hv]; exact hr14

/-- Halve the node count and start the pair loop. -/
theorem shr_block (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (k d : Nat) (buf : List UInt8)
    (s : MachineData) (h : Inv bp W r0 Fr k d buf s) :
    Eventually (step1 prog.toExecutable)
      (fun st => AtInv 27 bp W r0 Fr (k / 2) d buf st ∧ st.data.regs.r13.toNat = 0)
      ⟨s, prog.toExecutable.addrOf 24⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  have hr12' : s.regs.r12.toBitVec.toNat = k := hr12
  sym =>
  kstep 2
  tactic =>
  rename_i vs af
  have hvs : vs = s.regs.r12.toBitVec >>> 1 := by kval; rfl
  refine .done _ ⟨⟨rfl, hrbx, hbp, ?_, hr14, hrsp, hal, hdf, hmem⟩, rfl⟩
  show vs.toNat = k / 2
  rw [hvs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr12', Nat.pow_one]

/-- An odd number of nodes is padded with the zero-subtree root. -/
def pad (buf : List UInt8) (n : Nat) : List UInt8 :=
  if n % 2 = 0 then buf else put buf (64 + 32 * n) (slice buf 0 32)

theorem level_pad (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (n d : Nat) (buf : List UInt8)
    (s : MachineData) (h : Inv bp W r0 Fr n d buf s) (hd : d ≠ 0)
    (hlen : 64 + 32 * (n + 1) ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => AtInv 27 bp W r0 Fr ((n + 1) / 2) d (pad buf n) st ∧ st.data.regs.r13.toNat = 0)
      ⟨s, prog.toExecutable.addrOf 11⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  have hr12' : s.regs.r12.toBitVec.toNat = n := hr12
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.r14.toBitVec := by kval
  have hzf : (v == BitVec.zero 64) = false := by
    rw [hv, beq_eq_false_iff_ne]; intro h0; apply hd; rw [← hr14]
    show s.regs.r14.toBitVec.toNat = 0
    rw [h0]; rfl
  have hv14 : v.toNat = d := by rw [hv]; exact hr14
  simp only [hzf, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  kstep 2
  tactic =>
  rename_i v1 af
  have hv1 : v1 = s.regs.r12.toBitVec &&& 1#64 := by kval
  by_cases hpar : n % 2 = 0
  · have hc : (v1 == BitVec.zero 64) = true := by
      rw [hv1, and_one_eq_zero, hr12']; simp [hpar]
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    rw [show (n + 1) / 2 = n / 2 by omega, show pad buf n = buf by simp [pad, hpar]]
    exact shr_block bp W r0 Fr n d buf _ ⟨hrbx, hbp, hr12, hv14, hrsp, hal, hdf, hmem⟩
  · have hc : (v1 == BitVec.zero 64) = false := by
      rw [hv1, and_one_eq_zero, hr12']; simp [hpar]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 6
    tactic =>
    rename_i vsh _ _ va _ vb _
    have hvb : vb = W + BitVec.ofNat 64 (64 + 32 * n) := by
      kval; rw [← hrbx]; exact addr32 _ _ n hr12' (by omega)
    have e8 : s.regs.rsp.toBitVec - 8 = r0 - 48 := by rw [hrsp]; bv_omega
    have hm8 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (buf.At W) ⋆ Fr) := by
      rw [e8]; exact hmem
    refine sysv_call_at (k := 22) (lbl := "ssz_serialize_bytes") (by decide +kernel)
      (by decide +kernel)
      (copyAt W buf (64 + 32 * n) 0 32 Fr _ (by omega) (by omega) (by omega)) _ hm8 hal hdf
      ⟨hvb, (by simp; exact hrbx), rfl⟩ ?_
    intro s' hrsp' hdf' hsaved hm'
    have hm'' : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Eq ((put buf (64 + 32 * n) (slice buf 0 32)).At W) ⋆ Fr) := hm'
    rw [e8] at hm''
    have h12 : s'.regs.r12 = s.regs.r12 := hsaved.2.2.1
    have h14 : s'.regs.r14.toNat = d := by rw [hsaved.2.2.2.2.1]; exact hv14
    have hbx : s'.regs.rbx.toBitVec = W := by rw [hsaved.1]; exact hrbx
    have hsp : s'.regs.rsp = s.regs.rsp := hrsp'
    sym =>
    kstep 1
    tactic =>
    rename_i vadd _
    have hvadd : vadd = 1#64 + s'.regs.r12.toBitVec := by kval
    rw [show pad buf n = put buf (64 + 32 * n) (slice buf 0 32) by simp [pad, hpar]]
    refine shr_block bp W r0 Fr (n + 1) d _ _ ⟨hbx, by rw [hsaved.2.1]; exact hbp, ?_, h14, by rw [hsp]; exact hrsp,
      by rw [hsp]; exact hal, hdf', hm''⟩
    show vadd.toNat = n + 1
    rw [hvadd, h12, BitVec.toNat_add, hr12']
    show (1 + n) % 2 ^ 64 = n + 1
    omega

/-- One pair of nodes hashed into their parent. -/
theorem pair_step (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (m d i : Nat) (buf : List UInt8)
    (s : MachineData) (h : Inv bp W r0 Fr m d buf s) (hi : s.regs.r13.toNat = i) (him : i < m)
    (hlen : 64 + 64 * m ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = (if i + 1 = m then prog.toExecutable.addrOf 40
          else prog.toExecutable.addrOf 27) ∧
        Inv bp W r0 Fr m d (hashInto buf (64 + 32 * i) (64 + 64 * i)) st.data ∧
        st.data.regs.r13.toNat = i + 1)
      ⟨s, prog.toExecutable.addrOf 27⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  have hr13' : s.regs.r13.toBitVec.toNat = i := hi
  have hmul : 64 * i + 64 ≤ 64 * m := by omega
  sym =>
  kstep 8
  tactic =>
  rename_i vb1 _ _ _ _ _ _ vb2 _
  have hvb1 : vb1 = W + BitVec.ofNat 64 (64 + 32 * i) := by
    kval; rw [← hrbx]; exact addr32 _ _ i hr13' (by omega)
  have hvb2 : vb2 = W + BitVec.ofNat 64 (64 + 64 * i) := by
    kval; rw [← hrbx]; exact addr64 _ _ i hr13' (by omega)
  have e8 : s.regs.rsp.toBitVec - 8 = r0 - 48 := by rw [hrsp]; bv_omega
  have hm8 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (buf.At W) ⋆ Fr) := by
    rw [e8]; exact hmem
  refine sysv_call_at (k := 36) (lbl := "ssz_hash_pair") (by decide +kernel)
    (by decide +kernel)
    (hashAt W buf (64 + 32 * i) (64 + 64 * i) Fr _ (by omega) (by omega) (by omega)) _ hm8 hal hdf
    ⟨hvb1, hvb2⟩ ?_
  intro s' hrsp' hdf' hsaved hm'
  have hm'' : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Eq ((hashInto buf (64 + 32 * i) (64 + 64 * i)).At W) ⋆ Fr) := hm'
  rw [e8] at hm''
  have h12 : s'.regs.r12 = s.regs.r12 := hsaved.2.2.1
  have h13 : s'.regs.r13 = s.regs.r13 := hsaved.2.2.2.1
  have h14 : s'.regs.r14.toNat = d := by rw [hsaved.2.2.2.2.1]; exact hr14
  have hbx : s'.regs.rbx.toBitVec = W := by rw [hsaved.1]; exact hrbx
  have hsp : s'.regs.rsp = s.regs.rsp := hrsp'
  have h12N : s'.regs.r12.toBitVec.toNat = m := by rw [h12]; exact hr12
  have h13N : s'.regs.r13.toBitVec.toNat = i := by rw [h13]; exact hi
  sym =>
  kstep 3
  tactic =>
  rename_i vadd _ vcmp _
  have hvadd : vadd = 1#64 + s'.regs.r13.toBitVec := by kval
  have hvcmp : vcmp = vadd - s'.regs.r12.toBitVec := by kval
  have hvaN : vadd.toNat = i + 1 := by
    rw [hvadd, BitVec.toNat_add, h13N]
    show (1 + i) % 2 ^ 64 = i + 1
    omega
  have hne : vcmp = 0#64 ↔ i + 1 = m := by
    rw [hvcmp]; constructor <;> intro h <;> bv_omega
  by_cases hfin : i + 1 = m
  · have hc : (!vcmp == BitVec.zero 64) = false := by
      rw [hne.2 hfin]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨by rw [if_pos hfin], ⟨hbx, by rw [hsaved.2.1]; exact hbp, h12N, h14, by rw [hsp]; exact hrsp,
      by rw [hsp]; exact hal, hdf', hm''⟩, hvaN⟩
  · have hc : (!vcmp == BitVec.zero 64) = true := by
      have : (vcmp == BitVec.zero 64) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hfin (hne.1 h)
      rw [this]; rfl
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨by rw [if_neg hfin], ⟨hbx, by rw [hsaved.2.1]; exact hbp, h12N, h14, by rw [hsp]; exact hrsp,
      by rw [hsp]; exact hal, hdf', hm''⟩, hvaN⟩

omit [WellFormedLayout prog] in
theorem hashInto_length {l : List UInt8} {o k : Nat} (h : o + 32 ≤ l.length) :
    (hashInto l o k).length = l.length := by
  rw [hashInto_eq_put]; exact put_length (by rw [sha_length]; exact h)

/-- `j` pairs hashed, from pair `i` on. -/
def pairs (buf : List UInt8) (i : Nat) : Nat → List UInt8
  | 0 => buf
  | j + 1 => pairs (hashInto buf (64 + 32 * i) (64 + 64 * i)) (i + 1) j

omit [WellFormedLayout prog] in
theorem pairs_length {buf : List UInt8} {i j : Nat} (h : 64 + 64 * (i + j) ≤ buf.length) :
    (pairs buf i j).length = buf.length := by
  induction j generalizing buf i with
  | zero => rfl
  | succ j ih =>
    have hh : (hashInto buf (64 + 32 * i) (64 + 64 * i)).length = buf.length :=
      hashInto_length (by omega)
    rw [pairs, ih (by rw [hh]; omega), hh]

theorem pair_loop (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (m d : Nat) (j : Nat) :
    ∀ (i : Nat) (buf : List UInt8) (s : MachineData), Inv bp W r0 Fr m d buf s →
      s.regs.r13.toNat = i → i + (j + 1) = m → 64 + 64 * m ≤ buf.length → buf.length < 2 ^ 64 →
      Eventually (step1 prog.toExecutable) (AtInv 40 bp W r0 Fr m d (pairs buf i (j + 1)))
        ⟨s, prog.toExecutable.addrOf 27⟩ := by
  induction j with
  | zero =>
    intro i buf s h hi him hlen hl
    refine eventually_weaken _ _ _ _ ?_ (pair_step bp W r0 Fr m d i buf s h hi (by omega) hlen hl)
    rintro ⟨s1, pc⟩ ⟨hpc, hinv, -⟩
    rw [if_pos (by omega)] at hpc
    exact ⟨hpc, hinv⟩
  | succ j ih =>
    intro i buf s h hi him hlen hl
    refine eventually_trans _ _ _ _ (pair_step bp W r0 Fr m d i buf s h hi (by omega) hlen hl) ?_
    rintro ⟨s1, pc⟩ ⟨hpc, hinv, h13⟩
    rw [if_neg (by omega)] at hpc
    dsimp only at hpc hinv h13
    subst hpc
    have hh : (hashInto buf (64 + 32 * i) (64 + 64 * i)).length = buf.length :=
      hashInto_length (by omega)
    exact ih (i + 1) _ s1 hinv h13 (by omega) (by rw [hh]; exact hlen) (by rw [hh]; exact hl)

/-- The zero-subtree root goes one level up: `Z ← H(Z ‖ Z)`, in both halves of the scratch. -/
def zup (buf : List UInt8) : List UInt8 :=
  put (hashInto buf 0 0) 32 (slice (hashInto buf 0 0) 0 32)

theorem level_tail (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (m d : Nat) (buf : List UInt8)
    (s : MachineData) (h : Inv bp W r0 Fr m d buf s) (hd : d ≠ 0)
    (hlen : 64 ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable) (AtInv 11 bp W r0 Fr m (d - 1) (zup buf))
      ⟨s, prog.toExecutable.addrOf 40⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  have e8 : s.regs.rsp.toBitVec - 8 = r0 - 48 := by rw [hrsp]; bv_omega
  have hm8 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (buf.At W) ⋆ Fr) := by
    rw [e8]; exact hmem
  sym =>
  kstep 2
  tactic =>
  refine sysv_call_at (k := 42) (lbl := "ssz_hash_pair") (by decide +kernel)
    (by decide +kernel)
    (hashAt W buf 0 0 Fr _ (by omega) (by omega) (Or.inr rfl)) _ hm8 hal hdf
    ⟨(by simp; exact hrbx), (by simp; exact hrbx)⟩ ?_
  intro s' hrsp' hdf' hsaved hm'
  have hm'' : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Eq ((hashInto buf 0 0).At W) ⋆ Fr) := hm'
  have hsp : s'.regs.rsp = s.regs.rsp := hrsp'
  rw [← hsp] at hm''
  have hbx : s'.regs.rbx.toBitVec = W := by rw [hsaved.1]; exact hrbx
  have hh : (hashInto buf 0 0).length = buf.length := hashInto_length (by omega)
  sym =>
  kstep 4
  tactic =>
  rename_i vadd _
  have hvadd : vadd = W + BitVec.ofNat 64 32 := by
    kval; rw [hbx]; exact BitVec.add_comm _ _
  refine sysv_call_at (k := 47) (lbl := "ssz_serialize_bytes") (by decide +kernel)
    (by decide +kernel)
    (copyAt W (hashInto buf 0 0) 32 0 32 Fr _ (by omega) (by omega) (by omega)) _ hm''
    (by rw [hsp]; exact hal) hdf' ⟨hvadd, (by simp; exact hbx), rfl⟩ ?_
  intro s'' hrsp'' hdf'' hsaved' hm3
  have hm4 : s''.dmem =⋆ Owned 8 (s'.regs.rsp.toBitVec - 8) ⋆ (Eq ((zup buf).At W) ⋆ Fr) := hm3
  have hsp' : s''.regs.rsp = s'.regs.rsp := hrsp''
  rw [hsp, e8] at hm4
  have h14 : s''.regs.r14.toBitVec.toNat = d := by
    rw [hsaved'.2.2.2.2.1, hsaved.2.2.2.2.1]; exact hr14
  sym =>
  kstep 2
  tactic =>
  rename_i vsub _
  have hvsub : vsub = s''.regs.r14.toBitVec - 1#64 := by kval
  refine .done _ ⟨rfl, by rw [hsaved'.1]; exact hbx, by rw [hsaved'.2.1, hsaved.2.1]; exact hbp,
    by rw [hsaved'.2.2.1, hsaved.2.2.1]; exact hr12, ?_,
    by rw [hsp', hsp]; exact hrsp, by rw [hsp', hsp]; exact hal, hdf'', hm4⟩
  show vsub.toNat = d - 1
  rw [hvsub]; bv_omega

theorem epilogue (W : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (n d : Nat) (buf : List UInt8) (s : MachineData)
    (h : Inv t.regs.rbp W t.regs.rsp.toBitVec (Frame t t.regs.rsp.toBitVec ra R) n d buf s) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 48 (Eq (buf.At W) ⋆ R) ra t st.data)
      ⟨s, prog.toExecutable.addrOf 50⟩ := by
  obtain ⟨hrbx, hbp, hr12, hr14, hrsp, hal, hdf, hmem⟩ := h
  unfold Frame at hmem
  have e40 : t.regs.rsp.toBitVec - 40 = s.regs.rsp.toBitVec := hrsp.symm
  have e32 : t.regs.rsp.toBitVec - 32 = s.regs.rsp.toBitVec + 8 := by rw [hrsp]; bv_omega
  have e24 : t.regs.rsp.toBitVec - 24 = s.regs.rsp.toBitVec + 16 := by rw [hrsp]; bv_omega
  have e16 : t.regs.rsp.toBitVec - 16 = s.regs.rsp.toBitVec + 24 := by rw [hrsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec + 32 := by rw [hrsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40 := by rw [hrsp]; bv_omega
  have hmem0 := hmem
  rw [RetCell, e40, e32, e24, e16, e8] at hmem
  rw [show (Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec =
    (Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 40) by rw [← e0]] at hmem
  have g15 := rot3 hmem
  have g14 := rot4 hmem
  have g13 := rot5 hmem
  have g12 := rot6 hmem
  have gbx := rot7 hmem
  have gret := rot8 hmem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => kmem'' g14
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => kmem'' g13
  case h_len => exact Int.toBytes_length _ _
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
  refine .done _ ⟨?_, ?_, hdf, ⟨rt _, hbp, rt _, rt _, rt _, rt _⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · show s.regs.rsp.toBitVec + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [hrsp]; bv_omega
  · have k1 := Owned.intro (rot3 hmem0) (Int.toBytes_length 8 _)
    have k2 := Owned.intro (rot4 k1) (Int.toBytes_length 8 _)
    have k3 := Owned.intro (rot5 k2) (Int.toBytes_length 8 _)
    have k4 := Owned.intro (rot6 k3) (Int.toBytes_length 8 _)
    have k5 := Owned.intro (rot7 k4) (Int.toBytes_length 8 _)
    have k6 := Owned.intro (rot8 k5) (Int.toBytes_length 8 _)
    show s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 48) ⋆ (Eq (buf.At W) ⋆ R))
    rw [owned48]
    refine cast ?_ k6
    congr 1
    ac_rfl

/-! ## The whole procedure -/

/-- One level: pad, hash the pairs, move the zero-subtree root up. -/
def level (buf : List UInt8) (n : Nat) : List UInt8 :=
  zup (pairs (pad buf n) 0 ((n + 1) / 2))

/-- `d` levels, starting from `n` nodes. -/
def run (buf : List UInt8) (n : Nat) : Nat → List UInt8
  | 0 => buf
  | d + 1 => run (level buf n) ((n + 1) / 2) d

omit [WellFormedLayout prog] in
theorem pad_length {buf : List UInt8} {n : Nat} (h : 64 + 32 * (n + 1) ≤ buf.length) :
    (pad buf n).length = buf.length := by
  unfold pad; split
  · rfl
  · exact put_length (by rw [slice_length (by omega)]; omega)

omit [WellFormedLayout prog] in
theorem zup_length {buf : List UInt8} (h : 64 ≤ buf.length) : (zup buf).length = buf.length := by
  have hh : (hashInto buf 0 0).length = buf.length := hashInto_length (by omega)
  unfold zup
  rw [put_length (by rw [slice_length (by omega)]; omega), hh]

omit [WellFormedLayout prog] in
theorem level_length {buf : List UInt8} {n : Nat} (hn : 1 ≤ n)
    (h : 64 + 32 * (n + 1) ≤ buf.length) : (level buf n).length = buf.length := by
  have hp := pad_length h
  have hq : (pairs (pad buf n) 0 ((n + 1) / 2)).length = buf.length := by
    rw [pairs_length (by rw [hp]; omega), hp]
  unfold level
  rw [zup_length (by rw [hq]; omega), hq]

theorem levels (bp : UInt64) (W r0 : BitVec 64) (Fr : Mem 64 → Prop) (d : Nat) :
    ∀ (n : Nat) (buf : List UInt8) (s : MachineData), Inv bp W r0 Fr n d buf s → 1 ≤ n →
      64 + 32 * (n + 1) ≤ buf.length → buf.length < 2 ^ 64 →
      Eventually (step1 prog.toExecutable)
        (fun st => ∃ n', AtInv 50 bp W r0 Fr n' 0 (run buf n d) st)
        ⟨s, prog.toExecutable.addrOf 11⟩ := by
  induction d with
  | zero =>
    intro n buf s h _ _ _
    exact eventually_weaken _ _ _ _ (fun st hst => ⟨n, hst⟩) (level_done bp W r0 Fr n buf s h)
  | succ d ih =>
    intro n buf s h hn hlen hl
    have hp := pad_length hlen
    have hm : (n + 1) / 2 - 1 + 1 = (n + 1) / 2 := by omega
    refine eventually_trans _ _ _ _
      (level_pad bp W r0 Fr n (d + 1) buf s h (by omega) hlen hl) ?_
    rintro ⟨s1, pc1⟩ ⟨⟨hpc1, hinv1⟩, h13⟩
    dsimp only at hpc1 hinv1 h13
    subst hpc1
    refine eventually_trans _ _ _ _
      (pair_loop bp W r0 Fr ((n + 1) / 2) (d + 1) ((n + 1) / 2 - 1) 0 _ s1 hinv1 h13
        (by omega) (by rw [hp]; omega) (by rw [hp]; exact hl)) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hinv2⟩
    dsimp only at hpc2 hinv2
    subst hpc2
    rw [hm] at hinv2
    have hq : (pairs (pad buf n) 0 ((n + 1) / 2)).length = buf.length := by
      rw [pairs_length (by rw [hp]; omega), hp]
    refine eventually_trans _ _ _ _
      (level_tail bp W r0 Fr ((n + 1) / 2) (d + 1) _ s2 hinv2 (by omega)
        (by rw [hq]; omega) (by rw [hq]; exact hl)) ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hinv3⟩
    dsimp only at hpc3 hinv3
    subst hpc3
    have hlv := level_length hn hlen
    exact ih ((n + 1) / 2) (level buf n) s3 hinv3 (by omega) (by rw [hlv]; omega)
      (by rw [hlv]; exact hl)

/-- `ssz_merkleize` computes `run` on the buffer, whose scratch bytes it first clears. -/
theorem merkleize_spec (W : BitVec 64) (buf : List UInt8) (n d : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (hn : 1 ≤ n) (hlen : 64 + 32 * (n + 1) ≤ buf.length)
    (hl : buf.length < 2 ^ 64) :
    CallSpec prog (some "ssz_merkleize") ra
      (fun t => SysV.Call 48 (Eq (buf.At W) ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = W ∧ t.regs.rsi.toNat = n ∧ t.regs.rdx.toNat = d)
      (fun t s => SysV.Ret 48
        (Eq ((run (put buf 0 (List.replicate 64 0)) n d).At W) ⋆ R) ra t s) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx⟩
  have hz : (put buf 0 (List.replicate 64 0)).length = buf.length :=
    put_length (by rw [List.length_replicate]; omega)
  refine eventually_trans _ _ _ _
    (prologue W buf n d R ra t hmem hal hdf hrdi hrsi hrdx (by omega) (by omega)) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hinv1⟩
  dsimp only at hpc1 hinv1
  subst hpc1
  refine eventually_trans _ _ _ _
    (levels _ W _ _ d n _ s1 hinv1 hn (by rw [hz]; exact hlen) (by rw [hz]; exact hl)) ?_
  rintro ⟨s2, pc2⟩ ⟨n', hpc2, hinv2⟩
  dsimp only at hpc2 hinv2
  subst hpc2
  exact epilogue W R ra t n' 0 _ s2 hinv2

end SszAsm.Merkle
