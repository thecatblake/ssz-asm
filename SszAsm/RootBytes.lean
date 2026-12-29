import SszAsm.DeserializeBytes
import SszAsm.Merkle.Spec

/-!
# The root of a value held as bytes

    void ssz_hash_tree_root_bytes(uint8_t *out /* rdi */, const uint8_t *in /* rsi */,
                                  size_t len /* rdx */, uint8_t *work /* rcx */,
                                  size_t count /* r8 */, size_t depth /* r9 */);

Packs the `len` input bytes into `count` nodes of 32 bytes, padding with zeros, and writes to
`out` the root of the tree of the given depth over them.  `work` holds 64 + 32·count + 32
bytes; `len ≤ 32·count` and `count ≥ 1`.

The procedure is four calls: `ssz_zero` and `ssz_serialize_bytes` lay the nodes out at
`work + 64`, `ssz_merkleize` leaves the root there, and `ssz_serialize_bytes` copies it out.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open SszAsm.Merkle

namespace SszAsm.RootBytes

def root : Program := ⸨prog|
ssz_hash_tree_root_bytes:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  pushq %r15
  pushq %rdi
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13
  movq %r8, %r14
  movq %r9, %r15
  movq %r13, %rdi
  addq $64, %rdi
  movq %r14, %rsi
  shlq $5, %rsi
  call ssz_zero
  movq %r13, %rdi
  addq $64, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  call ssz_serialize_bytes
  movq %r13, %rdi
  movq %r14, %rsi
  movq %r15, %rdx
  call ssz_merkleize
  movq %rbx, %rdi
  movq %r13, %rsi
  addq $64, %rsi
  movq $32, %rdx
  call ssz_serialize_bytes
  popq %rcx
  popq %r15
  popq %r14
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret
⸩

/-- The procedure with the procedures that follow it in the library. -/
abbrev prog : Program := root ++ DeserializeBytes.prog

variable [WellFormedLayout prog]

/-! ## The callees, on one region -/

/-- A region with the `n` bytes at offset `o` set apart. -/
theorem hole (l : List UInt8) (W : BitVec 64) (o n : Nat) (R : Mem 64 → Prop)
    (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    (Eq (l.At W) ⋆ R) =
      (Eq ((slice l o n).At (W + BitVec.ofNat 64 o)) ⋆ (Eq ((l.take o).At W) ⋆
        (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ R))) := by
  have h := At_hole l W o n R ho hl _ (slice_length ho)
  rw [put_slice_self l o n ho] at h
  exact h

theorem zeroR (W : BitVec 64) (l : List UInt8) (o n : Nat) (F : Mem 64 → Prop) (ra : Int64)
    (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) :
    CallSpec prog (some "ssz_zero") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ F) ra t ∧
        (t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧ t.regs.rsi.toNat = n))
      (fun t s => SysV.Ret 0 (Eq ((put l o (List.replicate n 0)).At W) ⋆ F) ra t s) :=
  CallSpec.of_slice (zeroAt_spec W l o n F ra ho hl)

/-- Copy into a region from outside it. -/
theorem copyInto (W inp : BitVec 64) (l src : List UInt8) (o n : Nat) (F : Mem 64 → Prop)
    (ra : Int64) (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) (hsrc : src.length = n) :
    CallSpec prog (some "ssz_serialize_bytes") ra
      (fun t => SysV.Call 0 (Eq (l.At W) ⋆ (Eq (src.At inp) ⋆ F)) ra t ∧
        (t.regs.rdi.toBitVec = W + BitVec.ofNat 64 o ∧ t.regs.rsi.toBitVec = inp ∧
          t.regs.rdx.toNat = n))
      (fun t s => SysV.Ret 0 (Eq ((put l o src).At W) ⋆ (Eq (src.At inp) ⋆ F)) ra t s) := by
  refine callSpec_conseq (CallSpec.of_slice (DeserializeBytes.copyIn (W + BitVec.ofNat 64 o) inp
    (slice l o n) src n (Eq ((l.take o).At W) ⋆
      (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ F)) ra)) ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, hrdx⟩
    refine ⟨?_, hrdi, hrsi, hrdx, slice_length ho, hsrc⟩
    rw [hole l W o n _ ho hl] at hcall
    refine cast ?_ hcall
    congr 1
    ac_rfl
  · rintro t s - hret
    rw [At_hole l W o n _ ho hl _ hsrc]
    refine cast ?_ hret
    congr 1
    ac_rfl

/-- Copy out of a region. -/
theorem copyFrom (W out : BitVec 64) (l dst : List UInt8) (o n : Nat) (F : Mem 64 → Prop)
    (ra : Int64) (ho : o + n ≤ l.length) (hl : l.length ≤ 2 ^ 64) (hdst : dst.length = n) :
    CallSpec prog (some "ssz_serialize_bytes") ra
      (fun t => SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (l.At W) ⋆ F)) ra t ∧
        (t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = W + BitVec.ofNat 64 o ∧
          t.regs.rdx.toNat = n))
      (fun t s => SysV.Ret 0 (Eq ((slice l o n).At out) ⋆ (Eq (l.At W) ⋆ F)) ra t s) := by
  refine callSpec_conseq (CallSpec.of_slice (DeserializeBytes.copyIn out (W + BitVec.ofNat 64 o)
    dst (slice l o n) n (Eq ((l.take o).At W) ⋆
      (Eq ((l.drop (o + n)).At (W + BitVec.ofNat 64 (o + n))) ⋆ F)) ra)) ?_ ?_
  · rintro t ⟨hcall, hrdi, hrsi, hrdx⟩
    refine ⟨?_, hrdi, hrsi, hrdx, hdst, slice_length ho⟩
    rw [hole l W o n _ ho hl] at hcall
    exact hcall
  · rintro t s - hret
    rw [hole l W o n _ ho hl]
    exact hret

/-- `ssz_merkleize`, with its 48 bytes of stack named in the caller's frame. -/
theorem merk0 (W : BitVec 64) (buf : List UInt8) (n d : Nat) (F : Mem 64 → Prop) (ra : Int64)
    (c : BitVec 64) (hn : 1 ≤ n) (hlen : 64 + 32 * (n + 1) ≤ buf.length)
    (hl : buf.length < 2 ^ 64) :
    CallSpec prog (some "ssz_merkleize") ra
      (fun t => SysV.Call 0 (Owned 48 c ⋆ (Eq (buf.At W) ⋆ F)) ra t ∧
        (t.regs.rsp.toBitVec - 48 = c ∧ t.regs.rdi.toBitVec = W ∧ t.regs.rsi.toNat = n ∧
          t.regs.rdx.toNat = d))
      (fun t s => SysV.Ret 0 (Owned 48 c ⋆
        (Eq ((run (put buf 0 (List.replicate 64 0)) n d).At W) ⋆ F)) ra t s) := by
  refine callSpec_conseq (CallSpec.of_slice (merkleize_spec W buf n d F ra hn hlen hl)) ?_ ?_
  · rintro t ⟨⟨hal, hdf, hmem⟩, hc, hrdi, hrsi, hrdx⟩
    simp only [Owned.zero, emp_sep] at hmem
    refine ⟨⟨hal, hdf, ?_⟩, hrdi, hrsi, hrdx⟩
    show t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 48) ⋆ (Eq (buf.At W) ⋆ F))
    rw [hc]; exact hmem
  · rintro t s ⟨-, hc, -⟩ ⟨hsp, hdf, hsaved, hm⟩
    refine ⟨hsp, hdf, hsaved, ?_⟩
    simp only [Owned.zero, emp_sep]
    have hm' : s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Owned 48 (t.regs.rsp.toBitVec - 48) ⋆
        (Eq ((run (put buf 0 (List.replicate 64 0)) n d).At W) ⋆ F)) := hm
    rw [hc] at hm'; exact hm'

/-! ## The frame -/

section
variable {a b c d e f g i r : Mem 64 → Prop} {m : Mem 64}
omit [WellFormedLayout prog] in
theorem rot7 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ r))))))) :
    m =⋆ g ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ r)))))) := by
  rw [sep_comm_l f g r, sep_comm_l e g, sep_comm_l d g, sep_comm_l c g, sep_comm_l b g,
    sep_comm_l a g] at h
  exact h
omit [WellFormedLayout prog] in
theorem rot8 (h : m =⋆ a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ (i ⋆ r)))))))) :
    m =⋆ i ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ r))))))) := by
  rw [sep_comm_l g i r, sep_comm_l f i, sep_comm_l e i, sep_comm_l d i, sep_comm_l c i,
    sep_comm_l b i, sep_comm_l a i] at h
  exact h
end

omit [WellFormedLayout prog] in
theorem owned64 (x : BitVec 64) :
    Owned 64 x = Owned 8 x ⋆ (Owned 8 (x + 8) ⋆ (Owned 8 (x + 16) ⋆ (Owned 8 (x + 24) ⋆
      (Owned 8 (x + 32) ⋆ (Owned 8 (x + 40) ⋆ (Owned 8 (x + 48) ⋆ Owned 8 (x + 56))))))) := by
  rw [show Owned 64 = Owned (8 + 56) from rfl, Owned.split 8 56 _ (by decide),
    show Owned 56 = Owned (8 + 48) from rfl, Owned.split 8 48 _ (by decide),
    show Owned 48 = Owned (8 + 40) from rfl, Owned.split 8 40 _ (by decide),
    show Owned 40 = Owned (8 + 32) from rfl, Owned.split 8 32 _ (by decide),
    show Owned 32 = Owned (8 + 24) from rfl, Owned.split 8 24 _ (by decide),
    show Owned 24 = Owned (8 + 16) from rfl, Owned.split 8 16 _ (by decide),
    show Owned 16 = Owned (8 + 8) from rfl, Owned.split 8 8 _ (by decide)]
  rw [show x + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = x + 16 by bv_omega,
    show x + 16 + BitVec.ofNat 64 8 = x + 24 by bv_omega,
    show x + 24 + BitVec.ofNat 64 8 = x + 32 by bv_omega,
    show x + 32 + BitVec.ofNat 64 8 = x + 40 by bv_omega,
    show x + 40 + BitVec.ofNat 64 8 = x + 48 by bv_omega,
    show x + 48 + BitVec.ofNat 64 8 = x + 56 by bv_omega]
  rfl

omit [WellFormedLayout prog] in
theorem owned112 (r0 : BitVec 64) :
    Owned 112 (r0 - 112) = Owned 8 (r0 - 56) ⋆ (Owned 8 (r0 - 48) ⋆ (Owned 8 (r0 - 40) ⋆
      (Owned 8 (r0 - 32) ⋆ (Owned 8 (r0 - 24) ⋆ (Owned 8 (r0 - 16) ⋆ (Owned 8 (r0 - 8) ⋆
        (Owned 8 (r0 - 64) ⋆ Owned 48 (r0 - 112)))))))) := by
  rw [show Owned 112 (r0 - 112) = Owned (48 + 64) (r0 - 112) from rfl,
    Owned.split 48 64 _ (by decide),
    show r0 - 112 + BitVec.ofNat 64 48 = r0 - 64 by bv_omega, owned64,
    show r0 - 64 + 8 = r0 - 56 by bv_omega, show r0 - 64 + 16 = r0 - 48 by bv_omega,
    show r0 - 64 + 24 = r0 - 40 by bv_omega, show r0 - 64 + 32 = r0 - 32 by bv_omega,
    show r0 - 64 + 40 = r0 - 24 by bv_omega, show r0 - 64 + 48 = r0 - 16 by bv_omega,
    show r0 - 64 + 56 = r0 - 8 by bv_omega]
  ac_rfl

/-- What the procedure keeps on the stack between prologue and epilogue. -/
def Fr (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 t.regs.rdi.toBitVec.toInt).At (t.regs.rsp.toBitVec - 56)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r15.toBitVec.toInt).At (t.regs.rsp.toBitVec - 48)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r14.toBitVec.toInt).At (t.regs.rsp.toBitVec - 40)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r13.toBitVec.toInt).At (t.regs.rsp.toBitVec - 32)) ⋆
  (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (t.regs.rsp.toBitVec - 24)) ⋆
  (Eq ((Int.toBytes 8 t.regs.rbp.toBitVec.toInt).At (t.regs.rsp.toBitVec - 16)) ⋆
  (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8)) ⋆
  (RetCell ra t.regs.rsp.toBitVec ⋆ R)))))))

/-- The state between the calls: `X` is the caller's memory the procedure works on. -/
def St (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out inp W : BitVec 64)
    (len cnt dep : Nat) (X : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = out ∧ s.regs.rbp.toBitVec = inp ∧ s.regs.r12.toNat = len ∧
  s.regs.r13.toBitVec = W ∧ s.regs.r14.toNat = cnt ∧ s.regs.r15.toNat = dep ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56 ∧ s.df = false ∧
  (s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
    (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆ (X ⋆ Fr t ra R)))

omit [WellFormedLayout prog] in
theorem shl5 (x : BitVec 64) (n : Nat) (hx : x.toNat = n) (hn : 32 * n < 2 ^ 64) :
    (x <<< 5).toNat = 32 * n := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx]
  omega

omit [WellFormedLayout prog] in
theorem regroup {m : Mem 64} {c1 c2 c3 c4 c5 c6 c7 ret o64 o48 d s b R : Mem 64 → Prop}
    (h : m =⋆ c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (ret ⋆ (o64 ⋆ (o48 ⋆
      (d ⋆ (s ⋆ (b ⋆ R))))))))))))) :
    m =⋆ o64 ⋆ (b ⋆ (o48 ⋆ ((d ⋆ s) ⋆
      (c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (ret ⋆ R))))))))))) := by
  refine cast (congrFun ?_ m) h
  ac_rfl

/-- Save the registers, keep the arguments, and zero the nodes. -/
theorem prologue (out inp W : BitVec 64) (dst src buf : List UInt8) (len cnt dep : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 112 (t.regs.rsp.toBitVec - 112) ⋆
        (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ (Eq (buf.At W) ⋆ R)))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hrdi : t.regs.rdi.toBitVec = out) (hrsi : t.regs.rsi.toBitVec = inp)
    (hrdx : t.regs.rdx.toNat = len) (hrcx : t.regs.rcx.toBitVec = W)
    (hr8 : t.regs.r8.toNat = cnt) (hr9 : t.regs.r9.toNat = dep)
    (hlen : 64 + 32 * cnt ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 19 ∧
        St t ra R out inp W len cnt dep (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆
          Eq ((put buf 64 (List.replicate (32 * cnt) 0)).At W))) st.data)
      ⟨t, prog.toExecutable.addrOf 0⟩ := by
  rw [owned112] at hmem
  simp only [sep_assoc] at hmem
  obtain ⟨b56, hb56, hmem⟩ := Owned.elim (rot2 hmem)
  obtain ⟨b48, hb48, hmem⟩ := Owned.elim (rot3 hmem)
  obtain ⟨b40, hb40, hmem⟩ := Owned.elim (rot4 hmem)
  obtain ⟨b32, hb32, hmem⟩ := Owned.elim (rot5 hmem)
  obtain ⟨b24, hb24, hmem⟩ := Owned.elim (rot6 hmem)
  obtain ⟨b16, hb16, hmem⟩ := Owned.elim (rot7 hmem)
  obtain ⟨b8, hb8, hmem⟩ := Owned.elim (rot8 hmem)
  have g1 := rot2 (Mem.storeInt_sep _ 8 b8 _ _ ⟨hmem, hb8⟩ t.regs.rbx.toBitVec.toInt)
  have g2 := rot3 (Mem.storeInt_sep _ 8 b16 _ _ ⟨g1, hb16⟩ t.regs.rbp.toBitVec.toInt)
  have g3 := rot4 (Mem.storeInt_sep _ 8 b24 _ _ ⟨g2, hb24⟩ t.regs.r12.toBitVec.toInt)
  have g4 := rot5 (Mem.storeInt_sep _ 8 b32 _ _ ⟨g3, hb32⟩ t.regs.r13.toBitVec.toInt)
  have g5 := rot6 (Mem.storeInt_sep _ 8 b40 _ _ ⟨g4, hb40⟩ t.regs.r14.toBitVec.toInt)
  have g6 := rot7 (Mem.storeInt_sep _ 8 b48 _ _ ⟨g5, hb48⟩ t.regs.r15.toBitVec.toInt)
  have g7 := Mem.storeInt_sep _ 8 b56 _ _ ⟨g6, hb56⟩ t.regs.rdi.toBitVec.toInt
  have hm := regroup g7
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
  kstep 1
  case h_mem => tactic => kmem' g5
  case h_len => exact hb48
  kstep 1
  case h_mem => tactic => kmem' g6
  case h_len => exact hb56
  kstep 10
  tactic =>
  rename_i vrdi _ vrsi _ _
  have hvrdi : vrdi = 64#64 + t.regs.rcx.toBitVec := by kval
  have hvrsi : vrsi = t.regs.r8.toBitVec <<< 5 := by kval
  have e7 : ∀ x : BitVec 64, x - 8 - 8 - 8 - 8 - 8 - 8 - 8 = x - 56 := fun x => by bv_omega
  refine sysv_call_at (k := 18) (lbl := "ssz_zero") (by decide +kernel) (by decide +kernel)
    (zeroR W buf 64 (32 * cnt) (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆
      ((Eq (dst.At out) ⋆ Eq (src.At inp)) ⋆ Fr t ra R)) _ (by omega) (by omega)) _ ?_ ?_ hdf ?_ ?_
  · kmem' hm
  · show (t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8 - 8 - 8).toNat % 16 = 0
    bv_omega
  · refine ⟨?_, ?_⟩
    · show vrdi = _
      rw [hvrdi, hrcx, BitVec.add_comm]
    · show vrsi.toNat = _
      rw [hvrsi]; exact shl5 _ _ hr8 (by omega)
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hrdi
    · rw [hsaved.2.1]; exact hrsi
    · rw [hsaved.2.2.1]; exact hrdx
    · rw [hsaved.2.2.2.1]; exact hrcx
    · rw [hsaved.2.2.2.2.1]; exact hr8
    · rw [hsaved.2.2.2.2.2]; exact hr9
    · rw [hrsp]; exact e7 _
    · have h2 : s'.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8) ⋆
          (Eq ((put buf 64 (List.replicate (32 * cnt) 0)).At W) ⋆
            (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆
              ((Eq (dst.At out) ⋆ Eq (src.At inp)) ⋆ Fr t ra R))) := hm'
      rw [show t.regs.rsp.toBitVec - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8 = t.regs.rsp.toBitVec - 64
        by bv_omega] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

/-- Copy the input over the front of the zeroed nodes. -/
theorem phase_copy (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out inp W : BitVec 64)
    (dst src b : List UInt8) (len cnt dep : Nat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (s : MachineData)
    (h : St t ra R out inp W len cnt dep (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ Eq (b.At W))) s)
    (hsrc : src.length = len) (hb : 64 + len ≤ b.length) (hl : b.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 24 ∧
        St t ra R out inp W len cnt dep
          (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ Eq ((put b 64 src).At W))) st.data)
      ⟨s, prog.toExecutable.addrOf 19⟩ := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15, hsp, hdf, hmem⟩ := h
  have e64 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 64 := by rw [hsp]; bv_omega
  have hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (b.At W) ⋆ (Eq (src.At inp) ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆ (Eq (dst.At out) ⋆ Fr t ra R)))) := by
    rw [e64]
    refine cast (congrFun ?_ _) hmem
    ac_rfl
  sym =>
  kstep 4
  tactic =>
  rename_i vrdi _
  have hvrdi : vrdi = 64#64 + s.regs.r13.toBitVec := by kval
  refine sysv_call_at (k := 23) (lbl := "ssz_serialize_bytes") (by decide +kernel)
    (by decide +kernel)
    (copyInto W inp b src 64 len _ _ (by omega) (by omega) hsrc) _ hm ?_ hdf ?_ ?_
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  · refine ⟨?_, hbp, h12⟩
    show vrdi = _
    rw [hvrdi, h13, BitVec.add_comm]
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hbx
    · rw [hsaved.2.1]; exact hbp
    · rw [hsaved.2.2.1]; exact h12
    · rw [hsaved.2.2.2.1]; exact h13
    · rw [hsaved.2.2.2.2.1]; exact h14
    · rw [hsaved.2.2.2.2.2]; exact h15
    · rw [hrsp]; exact hsp
    · have h2 : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq ((put b 64 src).At W) ⋆
          (Eq (src.At inp) ⋆ (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆
            (Eq (dst.At out) ⋆ Fr t ra R)))) := hm'
      rw [e64] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

/-- Merkleize the nodes. -/
theorem phase_merkleize (t : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (out inp W : BitVec 64) (dst src b : List UInt8) (len cnt dep : Nat)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (s : MachineData)
    (h : St t ra R out inp W len cnt dep (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ Eq (b.At W))) s)
    (hn : 1 ≤ cnt) (hb : 64 + 32 * (cnt + 1) ≤ b.length) (hl : b.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 28 ∧
        St t ra R out inp W len cnt dep (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆
          Eq ((run (put b 0 (List.replicate 64 0)) cnt dep).At W))) st.data)
      ⟨s, prog.toExecutable.addrOf 24⟩ := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15, hsp, hdf, hmem⟩ := h
  have e64 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 64 := by rw [hsp]; bv_omega
  have hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆ (Eq (b.At W) ⋆
        ((Eq (dst.At out) ⋆ Eq (src.At inp)) ⋆ Fr t ra R))) := by
    rw [e64]
    refine cast (congrFun ?_ _) hmem
    ac_rfl
  sym =>
  kstep 3
  tactic =>
  refine sysv_call_at (k := 27) (lbl := "ssz_merkleize") (by decide +kernel)
    (by decide +kernel)
    (merk0 W b cnt dep _ _ (t.regs.rsp.toBitVec - 112) hn hb hl) _ hm ?_ hdf ?_ ?_
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  · refine ⟨?_, h13, h14, h15⟩
    show s.regs.rsp.toBitVec - 8 - 48 = _
    rw [hsp]; bv_omega
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hbx
    · rw [hsaved.2.1]; exact hbp
    · rw [hsaved.2.2.1]; exact h12
    · rw [hsaved.2.2.2.1]; exact h13
    · rw [hsaved.2.2.2.2.1]; exact h14
    · rw [hsaved.2.2.2.2.2]; exact h15
    · rw [hrsp]; exact hsp
    · have h2 : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
          (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆
            (Eq ((run (put b 0 (List.replicate 64 0)) cnt dep).At W) ⋆
              ((Eq (dst.At out) ⋆ Eq (src.At inp)) ⋆ Fr t ra R))) := hm'
      rw [e64] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

/-- Copy the root out. -/
theorem phase_out (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out inp W : BitVec 64)
    (dst src b : List UInt8) (len cnt dep : Nat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (s : MachineData)
    (h : St t ra R out inp W len cnt dep (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ Eq (b.At W))) s)
    (hdst : dst.length = 32) (hb : 96 ≤ b.length) (hl : b.length < 2 ^ 64) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = prog.toExecutable.addrOf 33 ∧
        St t ra R out inp W len cnt dep
          (Eq ((slice b 64 32).At out) ⋆ (Eq (src.At inp) ⋆ Eq (b.At W))) st.data)
      ⟨s, prog.toExecutable.addrOf 28⟩ := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15, hsp, hdf, hmem⟩ := h
  have e64 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 64 := by rw [hsp]; bv_omega
  have hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq (dst.At out) ⋆ (Eq (b.At W) ⋆
      (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆ (Eq (src.At inp) ⋆ Fr t ra R)))) := by
    rw [e64]
    refine cast (congrFun ?_ _) hmem
    ac_rfl
  sym =>
  kstep 4
  tactic =>
  rename_i vrsi _
  have hvrsi : vrsi = 64#64 + s.regs.r13.toBitVec := by kval
  refine sysv_call_at (k := 32) (lbl := "ssz_serialize_bytes") (by decide +kernel)
    (by decide +kernel)
    (copyFrom W out b dst 64 32 _ _ (by omega) (by omega) hdst) _ hm ?_ hdf ?_ ?_
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; bv_omega
  · refine ⟨hbx, ?_, rfl⟩
    show vrsi = _
    rw [hvrsi, h13, BitVec.add_comm]
  · intro s' hrsp hdf' hsaved hm'
    refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf', ?_⟩
    · rw [hsaved.1]; exact hbx
    · rw [hsaved.2.1]; exact hbp
    · rw [hsaved.2.2.1]; exact h12
    · rw [hsaved.2.2.2.1]; exact h13
    · rw [hsaved.2.2.2.2.1]; exact h14
    · rw [hsaved.2.2.2.2.2]; exact h15
    · rw [hrsp]; exact hsp
    · have h2 : s'.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Eq ((slice b 64 32).At out) ⋆
          (Eq (b.At W) ⋆ (Owned 48 (t.regs.rsp.toBitVec - 112) ⋆
            (Eq (src.At inp) ⋆ Fr t ra R)))) := hm'
      rw [e64] at h2
      refine cast (congrFun ?_ _) h2
      ac_rfl

omit [WellFormedLayout prog] in
theorem regroupE {m : Mem 64} {c1 c2 c3 c4 c5 c6 c7 ret o64 o48 X R : Mem 64 → Prop}
    (h : m =⋆ o64 ⋆ (o48 ⋆ (X ⋆ (c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (ret ⋆ R))))))))))) :
    m =⋆ c1 ⋆ (c2 ⋆ (c3 ⋆ (c4 ⋆ (c5 ⋆ (c6 ⋆ (c7 ⋆ (ret ⋆ (o64 ⋆ (o48 ⋆ (X ⋆ R)))))))))) := by
  refine cast (congrFun ?_ m) h
  ac_rfl

/-- Restore the registers and return. -/
theorem epilogue (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (out inp W : BitVec 64)
    (len cnt dep : Nat) (X : Mem 64 → Prop) (s : MachineData)
    (h : St t ra R out inp W len cnt dep X s) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 112 (X ⋆ R) ra t st.data)
      ⟨s, prog.toExecutable.addrOf 33⟩ := by
  obtain ⟨-, -, -, -, -, -, hsp, hdf, hmem⟩ := h
  unfold Fr at hmem
  have hmem0 := regroupE hmem
  have e56 : t.regs.rsp.toBitVec - 56 = s.regs.rsp.toBitVec := hsp.symm
  have e48 : t.regs.rsp.toBitVec - 48 = s.regs.rsp.toBitVec + 8 := by rw [hsp]; bv_omega
  have e40 : t.regs.rsp.toBitVec - 40 = s.regs.rsp.toBitVec + 16 := by rw [hsp]; bv_omega
  have e32 : t.regs.rsp.toBitVec - 32 = s.regs.rsp.toBitVec + 24 := by rw [hsp]; bv_omega
  have e24 : t.regs.rsp.toBitVec - 24 = s.regs.rsp.toBitVec + 32 := by rw [hsp]; bv_omega
  have e16 : t.regs.rsp.toBitVec - 16 = s.regs.rsp.toBitVec + 40 := by rw [hsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec + 48 := by rw [hsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56 := by rw [hsp]; bv_omega
  have hm := hmem0
  rw [RetCell, e56, e48, e40, e32, e24, e16, e8] at hm
  rw [show (Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec =
    (Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 56) by rw [← e0]] at hm
  have g15 := rot2 hm
  have g14 := rot3 hm
  have g13 := rot4 hm
  have g12 := rot5 hm
  have gbp := rot6 hm
  have gbx := rot7 hm
  have gret := rot8 hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => kmem'' g15
  case h_len => exact Int.toBytes_length _ _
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
  case h_mem => tactic => kmem'' gbp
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
  refine .done _ ⟨?_, ?_, hdf, ⟨rt _, rt _, rt _, rt _, rt _, rt _⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · show s.regs.rsp.toBitVec + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [hsp]; bv_omega
  · have k1 := Owned.intro hmem0 (Int.toBytes_length 8 _)
    have k2 := Owned.intro (rot2 k1) (Int.toBytes_length 8 _)
    have k3 := Owned.intro (rot3 k2) (Int.toBytes_length 8 _)
    have k4 := Owned.intro (rot4 k3) (Int.toBytes_length 8 _)
    have k5 := Owned.intro (rot5 k4) (Int.toBytes_length 8 _)
    have k6 := Owned.intro (rot6 k5) (Int.toBytes_length 8 _)
    have k7 := Owned.intro (rot7 k6) (Int.toBytes_length 8 _)
    have k8 := Owned.intro (rot8 k7) (Int.toBytes_length 8 _)
    show s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Owned 112 (t.regs.rsp.toBitVec - 112) ⋆ (X ⋆ R))
    rw [owned112]
    refine cast (congrFun ?_ _) k8
    ac_rfl

/-- The work buffer when the procedure returns. -/
def final (buf src : List UInt8) (cnt dep : Nat) : List UInt8 :=
  run (put (put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src) 0 (List.replicate 64 0))
    cnt dep

omit [WellFormedLayout prog] in
theorem final_length (buf src : List UInt8) (cnt dep : Nat) (hcnt : 1 ≤ cnt)
    (hsrc : src.length ≤ 32 * cnt) (hbuf : 64 + 32 * (cnt + 1) ≤ buf.length) :
    (final buf src cnt dep).length = buf.length := by
  have h1 : (put buf 64 (List.replicate (32 * cnt) 0)).length = buf.length :=
    put_length (by rw [List.length_replicate]; omega)
  have h2 : (put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src).length = buf.length := by
    rw [put_length (by rw [h1]; omega), h1]
  have h3 : (put (put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src) 0
      (List.replicate 64 0)).length = buf.length := by
    rw [put_length (by rw [List.length_replicate, h2]; omega), h2]
  rw [final, run_length dep cnt _ hcnt (by rw [h3]; exact hbuf), h3]

/-- `ssz_hash_tree_root_bytes`: the 32 bytes that `ssz_merkleize` leaves at `work + 64`, for
the nodes made of the input and zeros, are copied to `out`. -/
theorem root_spec (out inp W : BitVec 64) (dst src buf : List UInt8) (cnt dep : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (hcnt : 1 ≤ cnt) (hsrc : src.length ≤ 32 * cnt)
    (hbuf : 64 + 32 * (cnt + 1) ≤ buf.length) (hl : buf.length < 2 ^ 64) :
    CallSpec prog (some "ssz_hash_tree_root_bytes") ra
      (fun t =>
        SysV.Call 112 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ (Eq (buf.At W) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧
        t.regs.rdx.toNat = src.length ∧ t.regs.rcx.toBitVec = W ∧ t.regs.r8.toNat = cnt ∧
        t.regs.r9.toNat = dep ∧ dst.length = 32)
      (fun t s =>
        SysV.Ret 112 (Eq ((slice (final buf src cnt dep) 64 32).At out) ⋆ (Eq (src.At inp) ⋆
          (Eq ((final buf src cnt dep).At W) ⋆ R))) ra t s) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hdst⟩
  have h1 : (put buf 64 (List.replicate (32 * cnt) 0)).length = buf.length :=
    put_length (by rw [List.length_replicate]; omega)
  have h2 : (put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src).length = buf.length := by
    rw [put_length (by rw [h1]; omega), h1]
  have h3 : (put (put (put buf 64 (List.replicate (32 * cnt) 0)) 64 src) 0
      (List.replicate 64 0)).length = buf.length := by
    rw [put_length (by rw [List.length_replicate, h2]; omega), h2]
  have h4 : (final buf src cnt dep).length = buf.length := by
    rw [final, run_length dep cnt _ hcnt (by rw [h3]; exact hbuf), h3]
  refine eventually_trans _ _ _ _
    (prologue out inp W dst src buf src.length cnt dep R ra t hmem hal hdf hrdi hrsi hrdx hrcx
      hr8 hr9 (by omega) hl) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hs1⟩
  dsimp only at hpc1 hs1
  subst hpc1
  refine eventually_trans _ _ _ _
    (phase_copy t ra R out inp W dst src _ src.length cnt dep hal s1 hs1 rfl
      (by rw [h1]; omega) (by rw [h1]; exact hl)) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hs2⟩
  dsimp only at hpc2 hs2
  subst hpc2
  refine eventually_trans _ _ _ _
    (phase_merkleize t ra R out inp W dst src _ src.length cnt dep hal s2 hs2 hcnt
      (by rw [h2]; exact hbuf) (by rw [h2]; exact hl)) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hs3⟩
  dsimp only at hpc3 hs3
  subst hpc3
  refine eventually_trans _ _ _ _
    (phase_out t ra R out inp W dst src (final buf src cnt dep) src.length cnt dep hal s3 hs3
      hdst (by rw [h4]; omega) (by rw [h4]; exact hl)) ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hs4⟩
  dsimp only at hpc4 hs4
  subst hpc4
  refine eventually_weaken _ _ _ _ ?_ (epilogue t ra R out inp W src.length cnt dep _ s4 hs4)
  rintro st ⟨hpc, hsp, hdf', hsaved, hm⟩
  refine ⟨hpc, hsp, hdf', hsaved, ?_⟩
  refine cast (congrFun ?_ _) hm
  simp only [sep_assoc]

end SszAsm.RootBytes
