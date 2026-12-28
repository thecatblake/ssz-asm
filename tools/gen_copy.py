#!/usr/bin/env python3
"""Generate SszAsm/Copy.lean: word-copy procedures and their byte-level proofs.

The proofs are mechanical (one load and one store per 8-byte word), so they are
generated.  The output is ordinary Lean, checked by `lake build` like any other file.
Usage: python3 tools/gen_copy.py > SszAsm/Copy.lean
       python3 tools/gen_copy.py root > SszAsm/CopyRoot.lean
"""

import sys

REGS = ["rax", "rcx", "rdx", "r8", "r9"]

# (name, words, kind): kind "copy" = unconditional copy, "checked" = length-checked copy.
PROCS = [
    ("ssz_serialize_bytes32", 4, "copy"),
    ("ssz_serialize_checkpoint", 5, "copy"),
    ("ssz_deserialize_uint64", 1, "checked"),
    ("ssz_deserialize_bytes32", 4, "checked"),
    ("ssz_deserialize_checkpoint", 5, "checked"),
]


def nest(parts, tail):
    out = tail
    for p in reversed(parts):
        out = f"{p} ⋆ ({out})" if out is not None else p
    return out


def addr(base, k):
    return base if k == 0 else f"({base} + {8 * k})"


def at_lemma(n):
    ws = [f"w{k}" for k in range(n)]
    lst = ws[-1]
    for w in reversed(ws[:-1]):
        lst = f"{w} ++ ({lst})"
    hyps = " ".join(f"(h{k} : w{k}.length = 8)" for k in range(n))
    rhs = nest([f"Eq (w{k}.At {addr('a', k)})" for k in range(n)], "X")
    lines = [
        f"/-- {n} consecutive words, as {n} separate cells. -/",
        f"theorem At{n} ({' '.join(ws)} : List UInt8) (a : BitVec 64) (X : Mem 64 → Prop)",
        f"    {hyps} :",
        f"    Eq (({lst}).At a) ⋆ X =",
        f"      {rhs} := by",
    ]
    if n == 1:
        lines.append("  rfl")
    else:
        rw = [f"At_cons_word w{k} _ _ _ h{k} (by simp; omega)" for k in range(n - 1)]
        for k in range(1, n - 1):
            rw.append(f"show a + {8 * k} + 8 = a + {8 * (k + 1)} by rw [BitVec.add_assoc]; rfl")
        lines.append("  rw [" + ",\n    ".join(rw) + "]")
    return "\n".join(lines) + "\n"


def program(name, n, kind):
    body = []
    if kind == "checked":
        body += [f"  cmpq ${8 * n}, %rdx", f"  jne {name}_fail"]
    for k in range(n):
        body.append(f"  movq {8 * k}(%rsi), %{REGS[k]}" if k else f"  movq (%rsi), %{REGS[k]}")
    for k in range(n):
        body.append(f"  movq %{REGS[k]}, {8 * k}(%rdi)" if k else f"  movq %{REGS[k]}, (%rdi)")
    if kind == "copy":
        body += [f"  movl ${8 * n}, %eax", "  ret"]
    else:
        body += ["  xorl %eax, %eax", "  ret", f"{name}_fail:", "  movl $1, %eax", "  ret"]
    return f"def {name} : Program := ⸨prog|\n{name}:\n" + "\n".join(body) + "\n⸩\n"


def splits(v, w, n):
    """Tactics splitting list `v` of length 8n into words w0..w(n-1)."""
    out = []
    if n == 1:
        out.append(f"  obtain ⟨{w}0, hw{w}⟩ : ∃ {w}0, {w}0 = {v} := ⟨_, rfl⟩")
        out.append(f"  subst hw{w}")
        out.append(f"  have h{w}0 : {w}0.length = 8 := h{v}")
        return out, True
    for k in range(n - 2):
        out.append(f"  obtain ⟨{w}{k}, {v}, rfl, h{w}{k}, h{v}⟩ := split8 {v} (n := {8 * (n - 1 - k)}) h{v}")
    out.append(f"  obtain ⟨{w}{n - 2}, {w}{n - 1}, rfl, h{w}{n - 2}, h{w}{n - 1}⟩ := split8 {v} (n := 8) h{v}")
    return out, False


def copy_core(n):
    """The memory facts and the load/store steps, given `hmem : T ⋆ (Dst ⋆ (Src ⋆ R))`."""
    hs = " ".join(f"hs{k}" for k in range(n))
    hd = " ".join(f"hd{k}" for k in range(n))
    us = " ".join("_" for _ in range(n + 2))
    pre = ["  have h0 := rot3 hmem"]
    if n > 1:
        pre.append(f"  rw [At{n} {us} {hs}] at h0")
        for k in range(1, n):
            pre.append(f"  have h{k} := rot{k + 1} h0")
    pre.append("  have g0 := rot2 hmem")
    if n > 1:
        pre.append(f"  rw [At{n} {us} {hd}] at g0")
    for k in range(n):
        pre.append(f"  have g{k + 1} := cyc{n} (store_word g{k} hd{k} hs{k})")
    if n > 1:
        pre.append(f"  rw [← At{n} {us} {hs}] at g{n}")
    pre.append(f"  have gret := rot2 g{n}")
    steps = []
    for k in range(n):
        steps += ["  kstep 1", f"  case h_mem => tactic => kmem h{k}", f"  case h_len => exact hs{k}"]
    for k in range(n):
        steps += ["  kstep 1", f"  case h_mem => tactic => kmem g{k}", f"  case h_len => exact hd{k}"]
    return pre, steps


def copy_theorem(name, n):
    size = 8 * n
    sd, _ = splits("dst", "d", n)
    ss, _ = splits("src", "s", n)
    pre, steps = copy_core(n)
    L = [
        f"/-- `{name}` copies the {size} bytes at `rsi` to `rdi` and returns {size}. -/",
        f"theorem {name}_copy [WellFormedLayout {name}] (out inp : BitVec 64)",
        "    (dst src : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :",
        f"    CallSpec {name} (some \"{name}\") ra",
        "      (fun t =>",
        "        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧",
        "        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧",
        f"        dst.length = {size} ∧ src.length = {size})",
        "      (fun t s =>",
        "        SysV.Ret 0 (Eq (src.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t s ∧",
        f"        s.regs.rax.toNat = {size}) := by",
        "  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]",
        "  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hdst, hsrc⟩",
        "  simp only [Owned.zero, emp_sep] at hmem",
        "  subst hrdi hrsi",
    ] + sd + ss + pre + ["  sym =>"] + steps + [
        "  kstep 1",
        "  kstep",
        "  case h_mem => tactic => kmem gret",
        "  case h_len => exact Int.toBytes_length _ _",
        "  tactic =>",
        "  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩",
        "  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]",
        "  · simp (config := { zetaDelta := true })",
        "  · simp only [Owned.zero, emp_sep]",
        "    knorm",
        "    exact Owned.intro gret (Int.toBytes_length _ _)",
    ]
    return "\n".join(L) + "\n"


def checked_theorem(name, n):
    size = 8 * n
    sd, _ = splits("dst", "d", n)
    ss, _ = splits("src", "s", n)
    pre, steps = copy_core(n)
    L = [
        f"/-- `{name}` copies {size} bytes when `rdx = {size}` and returns 0;",
        "otherwise it returns 1 and writes nothing. -/",
        f"theorem {name}_checked [WellFormedLayout {name}] (out inp : BitVec 64)",
        "    (dst src : List UInt8) (len : Nat) (R : Mem 64 → Prop) (ra : Int64) :",
        f"    CallSpec {name} (some \"{name}\") ra",
        "      (fun t =>",
        "        SysV.Call 0 (Eq (dst.At out) ⋆ (Eq (src.At inp) ⋆ R)) ra t ∧",
        "        t.regs.rdi.toBitVec = out ∧ t.regs.rsi.toBitVec = inp ∧",
        f"        t.regs.rdx.toNat = len ∧ dst.length = {size} ∧ src.length = len)",
        "      (fun t s =>",
        f"        SysV.Ret 0 (Eq ((if len = {size} then src else dst).At out) ⋆",
        "          (Eq (src.At inp) ⋆ R)) ra t s ∧",
        f"        s.regs.rax.toNat = if len = {size} then 0 else 1) := by",
        "  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]",
        "  rintro t ⟨⟨-, hdf, hmem⟩, hrdi, hrsi, hrdx, hdst, hsrc⟩",
        "  simp only [Owned.zero, emp_sep] at hmem",
        "  subst hrdi hrsi",
        f"  by_cases hlen : len = {size}",
        "  · subst hlen",
        f"    have hrdx' : t.regs.rdx.toBitVec = {size}#64 := by",
        "      apply BitVec.eq_of_toNat_eq; exact hrdx",
        "    simp only [↓reduceIte]",
    ] + ["  " + l for l in sd + ss + pre] + [
        "    sym =>",
        "    kstep 2",
        "    tactic =>",
        "    rename_i v status",
        "    have hv : v = 0 := by simp (config := { zetaDelta := true }) [hrdx']",
        "    simp only [hv, BitVec.zero]",
        "    sym =>",
        "    kstep 0",
    ] + ["  " + l for l in steps] + [
        "    kstep 1",
        "    kstep",
        "    case h_mem => tactic => kmem gret",
        "    case h_len => exact Int.toBytes_length _ _",
        "    tactic =>",
        "    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩",
        "    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]",
        "    · simp (config := { zetaDelta := true })",
        "    · simp only [Owned.zero, emp_sep]",
        "      knorm",
        "      exact Owned.intro gret (Int.toBytes_length _ _)",
        "    · simp (config := { zetaDelta := true })",
        "  · have gret := hmem",
        f"    have hne : t.regs.rdx.toBitVec ≠ {size}#64 := by",
        "      intro h; apply hlen; rw [← hrdx]; exact congrArg BitVec.toNat h",
        "    simp only [hlen, ↓reduceIte]",
        "    sym =>",
        "    kstep 2",
        "    tactic =>",
        "    rename_i v status",
        "    have hv : (v == BitVec.zero 64) = false := by",
        "      simp (config := { zetaDelta := true }) only [beq_eq_false_iff_ne, BitVec.zero]",
        "      intro h",
        "      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h",
        "      exact hne (eq_of_sub_eq_zero _ _ h)",
        "    simp only [hv, Bool.not_false, ↓reduceIte]",
        "    sym =>",
        "    kstep 0",
        "    kstep 1",
        "    -- `kstep` finds the return address by itself here: memory is untouched.",
        "    kstep",
        "    tactic =>",
        "    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩",
        "    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]",
        "    · simp (config := { zetaDelta := true })",
        "    · simp only [Owned.zero, emp_sep]",
        "      exact Owned.intro gret (Int.toBytes_length _ _)",
    ]
    return "\n".join(L) + "\n"


HEADER = '''import SszAsm.Common

/-!
# Word copies

GENERATED by `tools/gen_copy.py`; do not edit by hand.

The fixed-size SSZ types this library implements keep, in memory, the bytes of their SSZ
encoding (see `SszAsm.Repr`).  Encoding and decoding them is therefore a copy of whole 8-byte
words, guarded on the decoding side by a check of the input length.

This file proves the byte-level behaviour of those copies.  The theorems that relate them to
`EthLib.Serialization.Ssz` are in `SszAsm.Serialize` and `SszAsm.Deserialize`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap

namespace SszAsm.Copy
'''


ROOT_PROCS = [
    ("ssz_hash_tree_root_bytes32", 4, "copy"),
]

ROOT_HEADER = '''import SszAsm.Copy

/-!
# The root of a `Bytes32`

GENERATED by `tools/gen_copy.py root`; do not edit by hand.

A `Bytes32` is one merkle chunk, so its `hash_tree_root` is the value itself: a copy of four
words.  The theorem relating it to `Ssz.hashTreeRoot` is in `SszAsm.Root`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV
open Std.ExtHashMap
open SszAsm.Copy (At4)

namespace SszAsm.CopyRoot
'''


def main():
    if sys.argv[1:] == ["root"]:
        out = [ROOT_HEADER]
        for name, n, kind in ROOT_PROCS:
            out.append(program(name, n, kind))
            out.append(copy_theorem(name, n))
        out.append("end SszAsm.CopyRoot")
        print("\n".join(out))
        return
    out = [HEADER]
    for n in sorted({n for _, n, _ in PROCS}):
        out.append(at_lemma(n))
    for name, n, kind in PROCS:
        out.append(program(name, n, kind))
        out.append(copy_theorem(name, n) if kind == "copy" else checked_theorem(name, n))
    out.append("end SszAsm.Copy")
    print("\n".join(out))


if __name__ == "__main__":
    main()
