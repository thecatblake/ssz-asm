# ssz-asm

[![CI](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml)
[![Lean v4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](lean-toolchain)

English | [日本語](README.ja.md)

Ethereum's [SSZ](https://github.com/ethereum/consensus-specs/blob/master/ssz/simple-serialize.md)
in x86-64 assembly, written inside Lean and proved to refine the SSZ specification of
[EthLib](https://github.com/ethereum/EthLib) under the x86-64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken).

`serialize`, `deserialize` and `hash_tree_root` (including SHA-256, with the SHA extensions)
are implemented for a fixed set of types. Every procedure is proved correct against EthLib,
printed to [`asm/ssz.s`](asm/ssz.s), and compared with EthLib on test vectors.

## Progress

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/progress-dark.svg"><img src="docs/progress-light.svg" alt="Progress matrix. For uint8, uint16, uint32, uint64, boolean, Bytes32 and Checkpoint, each of serialize, deserialize and hash_tree_root has its assembly written, its refinement proved and its differential test passing; so does SHA-256 of two nodes. Not covered: uint128, uint256, vectors, lists, bitvectors, bitlists, byte lists, other containers, unions and progressive types."></picture>

## How it fits together

```mermaid
flowchart LR
  spec["<b>EthLib</b><br/>Ssz.serialize / deserialize / hashTreeRoot<br/>Sha256.hash<br/><i>executable specification, pinned</i>"]
  prog["<b>SszAsm.Lib.lib</b><br/>x86-64 program as a Lean value<br/><i>Kraken syntax</i>"]
  sem["<b>Kraken</b><br/>x86-64 semantics, System V call/return<br/><i>pinned, trusted</i>"]
  asm["<b>asm/ssz.s</b><br/>GNU assembler source"]
  bin["machine code<br/>on an x86-64 CPU"]

  prog -- "23 theorems, checked by lake build<br/>no sorry, standard axioms only" --> spec
  sem -. "gives meaning to" .-> prog
  prog -- "printed by Kraken.X64.toATT<br/>CI: byte-identical and parses back" --> asm
  asm -- "as + ld (trusted)" --> bin
  bin -- "differential test: 754 vectors computed by EthLib" --> spec
```

- **Proved** (solid arrow at the top): for every entry point, a theorem
  `CallSpec lib (some "entry") ra Pre Post` in [`SszAsm/Lib.lean`](SszAsm/Lib.lean). It says:
  started at `entry` in a state satisfying the System V precondition `Pre`, the machine reaches
  the return address in a state where the output buffer holds exactly what EthLib's function
  returns, callee-saved registers and the rest of memory are unchanged, and `rax` is the stated
  result. This is total correctness: termination is part of the statement.
- **Checked, not proved**: that `asm/ssz.s` is the program the theorems talk about
  (`make asm-check`), and that the assembled code agrees with EthLib on the test vectors
  (`make test`).

## Fixed versions

| | version |
|---|---|
| Lean | `leanprover/lean4:v4.37.0` ([`lean-toolchain`](lean-toolchain); the same toolchain as both dependencies) |
| EthLib | [`937f8053c5845f393790db13f0a13c3fc7f6b770`](https://github.com/ethereum/EthLib/tree/937f8053c5845f393790db13f0a13c3fc7f6b770), specification in `EthLib/Serialization/Ssz` and `EthLib/Cryptography/Hash/Sha256.lean` |
| Kraken | [`0ed346cb96b11324208bfecc55392edd8e5a25c7`](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7) |
| ABI | System V AMD64 |

Both commits are pinned in [`lakefile.toml`](lakefile.toml) and
[`lake-manifest.json`](lake-manifest.json); CI fails if the manifest names other commits.

## Scope

### Types and sizes

| SSZ type | EthLib descriptor | encoding | value in memory / in a register |
|---|---|---|---|
| `uint8`, `uint16`, `uint32`, `uint64` | `.uint 1`, `.uint 2`, `.uint 4`, `.uint 8` | 1, 2, 4, 8 bytes | passed in `rsi` (low bits; the bits above are ignored, as the ABI leaves them unspecified); stored little-endian |
| `boolean` | `.bool` | 1 byte | C `bool`: 0 or 1 in the low byte of `rsi`; stored as one byte |
| `Bytes32` | `.byteVector 32` | 32 bytes | `uint8_t[32]`, by pointer |
| `Checkpoint` | `.container ["epoch", "root"] [.uint 8, .byteVector 32]` | 40 bytes | `struct { uint64_t epoch; uint8_t root[32]; }` (40 bytes, no padding), by pointer |

`Checkpoint` is the consensus-layer container; it is the one composite type covered, and its
`hash_tree_root` is the one root here that needs hashing.

### Procedures

C prototypes are in [`test/ssz.h`](test/ssz.h). `T` ranges over the seven types above.

| procedure | proved to compute | theorem in [`SszAsm/Lib.lean`](SszAsm/Lib.lean) |
|---|---|---|
| `size_t ssz_serialize_T(uint8_t *out, T value)` | `Ssz.serialize`; returns the length | `serialize_uint8` … `serialize_checkpoint` |
| `int ssz_deserialize_T(T *out, const uint8_t *in, size_t len)` | `Ssz.deserialize` on any `len` bytes: returns 0 and writes the value exactly when EthLib accepts, else returns 1 and writes nothing | `deserialize_uint8` … `deserialize_checkpoint` |
| `void ssz_hash_tree_root_T(uint8_t out[32], T value)` | `Ssz.hashTreeRoot` | `hashTreeRoot_uint8` … `hashTreeRoot_checkpoint` |
| `void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])` | `Sha256.hash` of 64 bytes, which is `Ssz.combine left right` | `hashPair`, `hashPair_combine` |

SHA-256 is implemented with the SHA extensions (`sha256rnds2`, `sha256msg1`, `sha256msg2`)
for messages of exactly 64 bytes: one data block and the constant padding block. That is the
only message length SSZ merkleization of these types uses.

### Not covered

- `uint128`, `uint256`.
- `Vector`, `List`, `Bitvector`, `Bitlist`, `ByteList`, `ByteVector[N]` for `N ≠ 32`.
- Containers other than `Checkpoint`; in particular anything of variable size (no offsets).
- `Union`, and the progressive / compatible types of EthLib's `Desc`.
- A generic codec driven by a type descriptor: each procedure is for one fixed type.
- SHA-256 of messages of other lengths; merkleization of more than two chunks;
  `mix_in_length`.
- CPUs without SHA-NI: there is no fallback path and no CPU feature check in the library.
- Overlapping input and output buffers (the preconditions require them to be disjoint).
- Constant-time behaviour, performance, and side channels: nothing is claimed.

## What is trusted

The theorems are checked by Lean's kernel. They rest on the following, none of which is proved
here.

1. **Lean** and its three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
   No other axiom, no `sorry`, no `native_decide`: [`SszAsm/Axioms.lean`](SszAsm/Axioms.lean)
   runs `#print axioms` on every top-level theorem under `#guard_msgs`, so `lake build` fails
   if any of them depends on anything else.
2. **EthLib is the specification.** The theorems are about `Ssz.serialize`, `Ssz.deserialize`,
   `Ssz.hashTreeRoot` and `Sha256.hash` exactly as EthLib defines them at the pinned commit.
   The specification is not modified, wrapped or re-stated.
3. **Kraken's model of x86-64**: the semantics of every instruction used (including the SSE
   and SHA-NI instructions), the memory model, and the System V predicates `SysV.Call` and
   `SysV.Ret`. A mistake in the model is a mistake in what the theorems mean.
4. **The layout hypothesis.** Each theorem assumes `[WellFormedLayout lib]`: the program is
   placed somewhere in the address space with every instruction given a size, without
   overflow, with distinct labels. That the assembler's actual layout is such a layout is
   assumed.
5. **Printing, assembling, linking.** `asm/ssz.s` is `Kraken.X64.toATT lib` between a header
   and a footer that are not part of the verified program (`.text`, `.globl`, `.type`,
   `.note.GNU-stack`). That the printer and GNU `as` give each instruction the encoding whose
   behaviour Kraken models is trusted. CI checks two things: the file is byte-identical to the
   printer's output, and Kraken's parser reads it back to exactly `lib`.
6. **The caller meets the preconditions**: a System V call (aligned stack, `DF = 0`, return
   address on the stack); the output buffer, the input and the stack are disjoint and of the
   stated sizes; for `bool`, the argument is 0 or 1; the CPU supports SHA-NI, SSSE3 and SSE4.1
   for `ssz_hash_tree_root_checkpoint` and `ssz_hash_pair`.
7. **The test harness** ([`test/difftest.c`](test/difftest.c), the C compiler, and the vector
   generator [`scripts/Vectors.lean`](scripts/Vectors.lean)) for the tests only.

## Reproduce

```sh
lake exe cache get   # prebuilt mathlib
lake build           # checks every proof and the axiom audit
make check           # no sorry/axiom; asm/ssz.s is the verified program
make vectors         # test vectors computed by EthLib -> build/vectors.txt
make test            # differential test; needs an x86-64 CPU with SHA-NI
make test-qemu       # the same under qemu-user (-cpu max), e.g. on an ARM machine
```

CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs all of it on an x86-64
runner. The differential test runs natively when the runner's CPU has SHA-NI and under
`qemu-x86_64 -cpu max` otherwise; the log says which.

The test covers 754 cases: for each type, boundary values and random values for `serialize`
and `hash_tree_root`; valid encodings, every wrong length from 0 to four bytes too long, and
(for `boolean`) invalid bytes for `deserialize`; and 48 inputs of `ssz_hash_pair`. By-value
arguments are passed with garbage in the unused upper bits of the register, and every output
buffer sits between guard bytes.

## Layout of the repository

| path | contents |
|---|---|
| [`SszAsm/Lib.lean`](SszAsm/Lib.lean) | the whole program `lib` and the 23 top-level theorems |
| [`SszAsm/Axioms.lean`](SszAsm/Axioms.lean) | axiom audit, part of the build |
| [`SszAsm/Serialize.lean`](SszAsm/Serialize.lean), [`Deserialize.lean`](SszAsm/Deserialize.lean), [`DeserializeSmall.lean`](SszAsm/DeserializeSmall.lean) | codecs of the basic types and their proofs |
| [`SszAsm/Copy.lean`](SszAsm/Copy.lean), [`CopyRoot.lean`](SszAsm/CopyRoot.lean) | word copies (generated by [`tools/gen_copy.py`](tools/gen_copy.py), checked by Lean like any other file) |
| [`SszAsm/RootLeaf.lean`](SszAsm/RootLeaf.lean), [`Root.lean`](SszAsm/Root.lean) | `hash_tree_root` |
| [`SszAsm/Sha/`](SszAsm/Sha) | SHA-256 with SHA-NI: rounds, message schedule, byte order, the 64-byte message |
| [`SszAsm/Spec.lean`](SszAsm/Spec.lean), [`SpecRoot.lean`](SszAsm/SpecRoot.lean) | facts about EthLib's functions at these types |
| [`asm/ssz.s`](asm/ssz.s) | the assembly, generated by [`scripts/Emit.lean`](scripts/Emit.lean) |
| [`test/`](test), [`scripts/Vectors.lean`](scripts/Vectors.lean) | differential test |
