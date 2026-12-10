# ssz-asm

SSZ (Ethereum SimpleSerialize) primitives written by hand in x86-64 assembly, proved correct in
Lean 4 against the x86-64 instruction semantics of [Kraken](https://github.com/AeneasVerif/kraken),
and exposed to Rust through a small crate.

The same `.S` text is read by Lean (for the proofs) and by rustc (for the machine code).

## What is in here

| Path | Contents |
| --- | --- |
| `asm/*.S` | The assembly routines. One routine per file. |
| `SszAsm/*.lean`, `SszAsm/Sha256/*.lean` | Specifications and proofs. |
| `SszAsm/Sha256/Spec.lean` | SHA-256 transcribed from FIPS 180-4, with test vectors. |
| `SszAsm/Audit.lean` | Build-time check of what the main theorems depend on. |
| `src/lib.rs` | The Rust crate `ssz-asm`: safe wrappers, CPU detection, portable fallback. |
| `tests/routines.rs` | Known-answer and differential tests. |
| `.github/workflows/ci.yml` | `lake build` and `cargo test` on x86-64 Linux. |

## Routines and their status

"Proved" means: a Lean theorem, checked by `lake build`, states that the routine, run under
Kraken's semantics from a System V call, returns with the stated result. No `sorry`, no new
axioms, no proofs by compiled evaluation; `SszAsm/Audit.lean` pins the dependencies of each main
theorem to `propext`, `Classical.choice` and `Quot.sound`.

| Routine | Signature (System V) | Proved | Run as machine code |
| --- | --- | --- | --- |
| `ssz_chunk_count` | `u64 (u64 n)` | `SszAsm.ChunkCount.spec`: returns `(n >>> 5) + (if n &&& 31 = 0 then 0 else 1)`, i.e. `ceil(n / 32)`, for every 64-bit `n` | Yes: under Rosetta 2 on the development machine, natively in CI |
| `ssz_merkle_depth` | `u64 (u64 limit)` | `SszAsm.MerkleDepth.spec`: returns `0` if `limit ≤ 1`, else `64 - clz(limit - 1)` | Yes, as above |
| `ssz_length_chunk` | `void (u8 out[32], u64 v)` | `SszAsm.LengthChunk.spec`: writes the 8 little-endian bytes of `v` followed by 24 zero bytes; nothing else in memory changes | Yes, as above |
| `ssz_hash_pair` | `void (u8 out[32], const u8 in[64])` | `SszAsm.HashPair.spec`: writes `Sha256.sha256 in` (the FIPS 180-4 transcription) to `out`; the input and the rest of memory are unchanged. Assumes `out`, `in` and the routine's constant table do not overlap, and that the table is readable at its label | **Not on the development machine.** See below |

### `ssz_hash_pair` and real hardware

`ssz_hash_pair` uses the SHA extensions (`sha256rnds2`, `sha256msg1`, `sha256msg2`). The
development machine is an Apple-silicon Mac; Rosetta 2 does not offer these instructions, so there
the routine is assembled and linked but **never executed as machine code**, and the Rust tests
take the portable path for hashing. What has been done instead:

* the proof above, against Kraken's semantics of those instructions;
* `SszAsm/Sha256/HashPairEval.lean`, which runs the routine in Kraken's interpreter on six inputs
  during `lake build` and compares with the specification and a known digest.

Neither says anything about whether a real CPU agrees with Kraken's model of the SHA
instructions. The CI job runs the Rust tests on x86-64 Linux and prints which path was taken
(`hash_pair backend: ShaNi` or `Portable`); only a run that prints `ShaNi` has exercised the
routine on hardware. The CI run for commit `dcc934c` did: its GitHub-hosted runner reported SHA-NI,
printed `hash_pair backend: ShaNi`, and all nine tests passed. Hosted runners are not guaranteed
to keep that CPU feature, so check the log of the run you care about.

## The Kraken dependency

Kraken is not vendored or forked. `lakefile.toml` requires it by URL and exact commit:

```toml
[[require]]
name = "Kraken"
git = "https://github.com/AeneasVerif/kraken"
rev = "5b3a3cbd64f6c92453759f731212aab6b17618cb"
```

`lean-toolchain` is the toolchain that commit uses (`leanprover/lean4:nightly-2026-09-21`).

## Building, checking, testing

Proofs (needs [elan](https://github.com/leanprover/elan); fetches Kraken and the toolchain on
first use):

```sh
lake build
```

This checks every proof, the SHA-256 test vectors, the interpreter runs of `ssz_hash_pair`, and
the dependency audit. Lake does not track the `.S` files: after editing one, touch the Lean file
that includes it (or run `lake clean`) before rebuilding.

Rust:

```sh
cargo test -- --nocapture                          # assembly on x86-64, portable elsewhere
cargo test --features force-portable               # portable code only
cargo test --target x86_64-apple-darwin -- --nocapture   # on an Apple-silicon Mac, via Rosetta 2
```

## The Rust crate

```rust
pub type Chunk = [u8; 32];
pub enum Backend { ShaNi, Portable }

pub fn chunk_count(len: u64) -> u64;
pub fn merkle_depth(limit: u64) -> u64;
pub fn length_chunk(value: u64) -> Chunk;
pub fn hash_64(input: &[u8; 64]) -> Chunk;
pub fn hash_pair(left: &Chunk, right: &Chunk) -> Chunk;
pub fn hash_pair_backend() -> Backend;

pub mod portable { /* the same five functions in plain Rust (hashing via the sha2 crate) */ }
```

On x86-64 the first three always call the assembly. `hash_64` and `hash_pair` call
`ssz_hash_pair` when the CPU reports SHA, SSSE3 and SSE4.1 at run time, and `portable` otherwise.
On other architectures, or with the `force-portable` feature, everything is `portable`.

## How the `.S` text is shared

Each `asm/<name>.S` contains only what both readers understand: labels, AT&T-syntax instructions,
`.long` data (one constant per line) and `#` comments. It starts with the label `<name>:`.

* Lean reads the file with `include_asm "asm/<name>.S"` (`SszAsm/Include.lean`), which passes the
  text unchanged to Kraken's assembly parser. The resulting program is the subject of the
  theorems.
* Rust includes the same file with `include_str!` inside `global_asm!` (`src/lib.rs`), preceded
  by `.text`, `.p2align 4`, `.globl <name>` and, on Mach-O, the extra label `_<name>:`. Those
  wrapper lines are not seen by Lean. They place and name the code; they do not change it.

Internal labels start with `L`, which Mach-O assemblers treat as local; on ELF they become local
symbols of the object file.

## What you have to trust

The theorems are only as good as the following, none of which is proved here.

* **Kraken's semantics of x86-64.** The instruction semantics are written by hand in Lean by the
  Kraken authors, not derived from a vendor model. This covers the SHA and SSE instructions used
  by `ssz_hash_pair` in particular. This repository does not compare that model with a real CPU.
* **The Lean kernel** and the three standard axioms listed above.
* **The assembler.** Kraken models assembly text, not machine encodings. That rustc's assembler
  (LLVM) encodes each line as the instruction Kraken takes it to be, and resolves the
  `%rip`-relative reference to the constant table correctly, is assumed. So is the faithfulness of
  Kraken's parser to AT&T syntax as LLVM reads it.
* **The specifications.** `SszAsm/Sha256/Spec.lean` is a transcription of FIPS 180-4 by hand,
  checked on five test vectors (two from the standard's examples) but not against any other
  formalisation. The statements of the four theorems, including the meaning given to the System V
  calling convention by Kraken's `SysV.Call`/`SysV.Ret`, are part of this.
* **The preconditions.** For `ssz_hash_pair`: the output, the input and the constant table are
  pairwise disjoint (the Rust wrapper passes a fresh output buffer), and the constant table is
  readable where the label says. Kraken keeps code and data memory separate, so the second point
  is an assumption about the loader; `SszAsm.HashPair.progWords_eq` proves that the table assumed
  is the one written in the `.S` file.
* **The Rust wrapper.** The `extern "sysv64"` declarations, the pointer arguments and the feature
  detection in `src/lib.rs` are ordinary unverified Rust.
* **Outside Kraken's scope.** Operating-system behaviour, interrupts, concurrency, and anything
  about timing or side channels. Nothing here claims the routines are constant-time, although
  none of them branches on data other than the public length argument of `ssz_merkle_depth`.
