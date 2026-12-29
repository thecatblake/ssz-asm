# ssz-asm

[![CI](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml)
[![Lean v4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](lean-toolchain)

English | [日本語](README.ja.md)

Ethereum's [SSZ](https://github.com/ethereum/consensus-specs/blob/master/ssz/simple-serialize.md)
in x86-64 assembly, written inside Lean and proved to refine the SSZ specification of
[EthLib](https://github.com/ethereum/EthLib) under the x86-64 semantics of
[Kraken](https://github.com/AeneasVerif/kraken).

`serialize`, `deserialize` and `hash_tree_root` (including SHA-256, with the SHA extensions)
are implemented for a fixed set of types, one procedure per type. On top of them, procedures
that are not tied to a type — a copy, length-checked copies, packing bytes into nodes,
merkleization of any number of nodes, and the length mix-in — give `serialize`,
`hash_tree_root` and `deserialize` for byte vectors and lists,
`uint128`/`uint256`, bitvectors and bitlists, vectors, lists and containers of fixed-size
parts. Every procedure is proved correct against EthLib, printed to
[`asm/ssz.s`](asm/ssz.s), and compared with EthLib on test vectors. What is proved for which
type, and what is left to the caller, is in the matrix below and under [Scope](#scope).

## Progress

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/progress-dark.svg"><img src="docs/progress-light.svg" alt="Progress matrix. For uint8, uint16, uint32, uint64, boolean, Bytes32 and Checkpoint, each of serialize, deserialize and hash_tree_root has its assembly written, its refinement proved and its differential test passing; so do SHA-256 of two nodes (with mix_in_length) and merkleization of a bounded tree. For the types of any size — ByteVector[N], uint128, uint256, ByteList[N], Bitvector[N], Bitlist[N], Vector and List of fixed-size elements, containers of fixed-size fields — serialize and hash_tree_root have assembly and pass the differential test; ByteVector[N], uint128 and uint256 are complete in all three columns. ByteList[N] is complete for serialize and deserialize; its hash_tree_root is two proved calls whose sequencing is the caller's. For the others the proof is partial. deserialize is partial for vectors and containers of fixed-size parts and not covered for bitvectors, bitlists and lists of elements. Not covered at all: variable-size elements and fields, unions, progressive and compatible types."></picture>

## How it fits together

```mermaid
flowchart LR
  spec["<b>EthLib</b><br/>Ssz.serialize / deserialize / hashTreeRoot<br/>Sha256.hash<br/><i>executable specification, pinned</i>"]
  prog["<b>SszAsm.Lib.lib</b><br/>x86-64 program as a Lean value<br/><i>Kraken syntax</i>"]
  sem["<b>Kraken</b><br/>x86-64 semantics, System V call/return<br/><i>pinned, trusted</i>"]
  asm["<b>asm/ssz.s</b><br/>GNU assembler source"]
  bin["machine code<br/>on an x86-64 CPU"]

  prog -- "45 theorems, checked by lake build<br/>no sorry, standard axioms only" --> spec
  sem -. "gives meaning to" .-> prog
  prog -- "printed by Kraken.X64.toATT<br/>CI: byte-identical and parses back" --> asm
  asm -- "as + ld (trusted)" --> bin
  bin -- "differential test: 3730 vectors computed by EthLib" --> spec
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

### Types of any size

These procedures are not tied to one type.

| procedure | proved to compute | theorem in [`SszAsm/Lib.lean`](SszAsm/Lib.lean) |
|---|---|---|
| `size_t ssz_serialize_bytes(uint8_t *out, const uint8_t *in, size_t n)` | a copy of `n` bytes; returns `n`. With the value held in memory as its encoding, this is `Ssz.serialize` | `serialize_bytes`, `serialize_encoded`, `serialize_byteVector`, `serialize_byteList`, `serialize_uintN` |
| `int ssz_deserialize_bytes(uint8_t *out, const uint8_t *in, size_t len, size_t size)` | returns 0 and copies the input when `len = size`; returns 1 and writes nothing otherwise. For a fixed-size type all of whose inputs of that size are valid, this is `Ssz.deserialize` | `deserialize_bytes`, `deserialize_fixed`, `deserialize_byteVector`, `deserialize_uintN` |
| `int ssz_deserialize_bytelist(uint8_t *out, const uint8_t *in, size_t len, size_t limit)` | returns 0 and copies the input to the front of `out` when `len ≤ limit`; returns 1 and writes nothing otherwise. This is `Ssz.deserialize` of `ByteList[limit]` | `deserialize_bytelist`, `deserialize_byteList` |
| `void ssz_hash_tree_root_bytes(uint8_t *out, const uint8_t *in, size_t len, uint8_t *work, size_t count, size_t depth)` | packs the `len` bytes into `count` nodes, zero-padded, and writes the root of the tree of that depth over them. This is `Ssz.hashTreeRoot` of `ByteVector[N]`, `uint128` and `uint256`, and `Ssz.merkleizeBoundedUnchecked (packBytes data) (some capacity)` in general | `hash_tree_root_bytes`, `hash_tree_root_packed`, `hash_tree_root_byteVector`, `hash_tree_root_uintN` |
| `void ssz_mix_in_length(uint8_t *out, uint8_t *pair, size_t length)` | `pair` is a root followed by 32 free bytes; writes the length there and writes `Ssz.mixIn root length` to `out` | `mix_in_length`, `hash_tree_root_byteList` |
| `void ssz_merkleize(uint8_t *work, size_t count, size_t depth)` | the root of the bounded tree over `count ≥ 1` nodes: `Ssz.subtreeAt chunks depth 0`, which is `Ssz.merkleizeBoundedUnchecked chunks (some capacity)` for `depth = depthFor capacity` | `merkleize`, `merkleize_bounded`, `merkleize_empty` |
| `void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])` | `Ssz.mixIn root word`, the last step of the root of a list | `hashPair_mixIn` |
| `void ssz_zero(uint8_t *out, size_t n)` | `n` zero bytes (the padding of the last node) | `zero` |

`ssz_merkleize` works in a buffer the caller provides: 64 scratch bytes, the `count` nodes,
and 32 more bytes. It folds the nodes level by level in place, `depth` times, padding an odd
level with the root of the all-zero subtree of that level, which it keeps in the scratch
bytes; the root is left at `work + 64`. Any `count ≥ 1` and any `depth` are covered by the
theorem (the loop is proved by induction, against EthLib's `foldUpTo`).

`ssz_hash_tree_root_bytes` is four calls — `ssz_zero` and `ssz_serialize_bytes` lay the nodes
out at `work + 64`, `ssz_merkleize` leaves the root there, `ssz_serialize_bytes` copies it to
`out` — and `ssz_mix_in_length` is two, `ssz_zero` and `ssz_hash_pair`, around one store. Both
are proved from the callees' theorems, so their packing is part of the verified program.

How each type uses them:

| SSZ type | value in memory | `serialize` | nodes for `hash_tree_root` | capacity (nodes) | mix in |
|---|---|---|---|---|---|
| `ByteVector[N]` | `uint8_t[N]` | copy; **proved** (`serialize_byteVector`) | the bytes, zero-padded; **proved** (`hash_tree_root_byteVector`) | `⌈N/32⌉` | – |
| `uint128`, `uint256` | 16 / 32 bytes, little-endian | copy; **proved** (`serialize_uintN`) | the bytes, zero-padded; **proved** (`hash_tree_root_uintN`) | 1 | – |
| `ByteList[N]` | the `n ≤ N` bytes | copy; **proved** (`serialize_byteList`) | the bytes, zero-padded; **proved** (`hash_tree_root_packed`) | `⌈N/32⌉` | `n`; **proved** (`mix_in_length`) |
| `Bitvector[N]` | bits packed lowest first, `⌈N/8⌉` bytes | copy (`serialize_encoded`) | the packed bytes, zero-padded | `⌈N/256⌉` | – |
| `Bitlist[N]` | encoding: packed bits with the delimiter bit; for the root: packed bits without it | copy (`serialize_encoded`) | the packed bits, zero-padded | `⌈N/256⌉` | bit count |
| `Vector[T, N]`, `List[T, N]`, `T` basic | the elements' encodings, one after the other | copy (`serialize_encoded`) | the same bytes, zero-padded | `⌈N·size(T)/32⌉` | list: element count |
| `Vector[T, N]`, `List[T, N]`, `T` composite of fixed size | the elements' encodings, one after the other | copy (`serialize_encoded`) | the roots of the elements | `N` | list: element count |
| container of fixed-size fields | the fields' encodings, one after the other | copy (`serialize_encoded`) | the roots of the fields | number of fields | – |

What is and is not proved here:

- **Proved in assembly**: the copy, the zero fill, the whole merkle tree
  (`merkleize_bounded`: the output is `Ssz.merkleizeBoundedUnchecked chunks (some capacity)`),
  packing bytes into nodes (`hash_tree_root_packed`: the nodes are `Ssz.packBytes data`), and
  the length mix-in (`mix_in_length`).
- **Proved end to end, one call**: `hash_tree_root` of `ByteVector[N]`
  (`hash_tree_root_byteVector`) and of `uint128`/`uint256` (`hash_tree_root_uintN`): the
  32 bytes written to `out` are `Ssz.hashTreeRoot` of the value.
- **`ByteList[N]`**: two calls. `hash_tree_root_packed` gives
  `Ssz.merkleizeBoundedUnchecked (packBytes data) (some ⌈N/32⌉)`, `mix_in_length` gives
  `Ssz.mixIn root length`, and `hash_tree_root_byteList` states that this is
  `Ssz.hashTreeRoot`. That the caller passes the output of the first call to the second is
  not a theorem about machine code.
- **Proved in EthLib, used as is**: that `Ssz.hashTreeRoot` of each of these types is that
  expression — `Ssz.hashTreeRoot_byteVector`, `_byteList`, `_bitVector`, `_bitList`,
  `_vector_basic`, `_vector_composite`, `_list_basic`, `_list_composite`, `_container`,
  `_uint_eq_byteVector`. An empty list has no node; `merkleize_empty` shows its tree is the
  tree over one zero node.
- **Left to the caller, tested but not proved**, for the other types: producing the bytes
  whose packing is the nodes — the packed bits of a bitvector or bitlist (without the
  delimiter), the roots of composite elements or of fields — and, for a list, the second
  call. For a vector or list of basic elements the bytes are the elements' encodings, and
  the theorem that applies is `hash_tree_root_packed` together with EthLib's
  `hashTreeRoot_vector_basic` / `_list_basic`. [`test/difftest.c`](test/difftest.c) does
  this in `root_of_nodes`; the data is touched only by verified procedures. For the rows
  marked `serialize_encoded`, that the bytes in memory are `Ssz.serialize` of the value is a
  hypothesis of the theorem, not a conclusion.
- **`deserialize` of `ByteList[N]`**: `ssz_deserialize_bytelist` compares the length with the
  limit (unsigned) and copies. `deserialize_byteList` proves it is `Ssz.deserialize` for
  inputs below 2^32 bytes: 0 and the bytes at the front of `out` exactly when EthLib accepts.
- **`deserialize` of fixed-size types**: `ssz_deserialize_bytes` checks the length and copies. It is proved to be
  `Ssz.deserialize` — 0 and the value exactly when EthLib accepts, 1 and nothing written
  otherwise — for `ByteVector[N]` (`deserialize_byteVector`) and `uint128`/`uint256`
  (`deserialize_uintN`). `deserialize_fixed` proves the same for any well-formed type of fixed
  size under one hypothesis: that EthLib accepts every input of that size. That holds for
  vectors and containers built from integers and byte vectors (and is tested for
  `Vector[uint64, 5]`, `Vector[Bytes32, 3]` and a container), but it is not proved here per
  type, and it is false for a type containing a `boolean` or a `Bitvector` with padding bits.
- **Not implemented**: `deserialize` of `Bitlist`, `List` and `Bitvector`: the delimiter
  bit, padding bits and element counts are not checked in the assembly.

### Not covered

- `deserialize` of `Bitlist`, `List` and `Bitvector`, and of fixed-size types with invalid
  encodings of the right length (those containing a `boolean`).
- One-call roots for bitvectors, bitlists, vectors, lists and containers: the caller
  produces the bytes of the nodes.
- Anything of variable size inside a vector, list or container: no offsets are written or read.
- `Union`, and the progressive / compatible types of EthLib's `Desc`.
- A generic codec driven by a type descriptor: the caller chooses the nodes, the capacity and
  whether a length is mixed in.
- Validation of the value: that a `Bitvector`'s unused bits are zero, that booleans inside a
  vector are 0 or 1, that a list is within its limit.
- SHA-256 of messages of lengths other than 64 bytes.
- CPUs without SHA-NI: there is no fallback path and no CPU feature check in the library.
- Overlapping input and output buffers (the preconditions require them to be disjoint).
- Constant-time behaviour, performance, and side channels: nothing is claimed.
  `ssz_serialize_bytes` and `ssz_zero` are byte loops.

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
   for `ssz_hash_tree_root_checkpoint`, `ssz_hash_pair` and `ssz_merkleize`. For
   `ssz_merkleize`: the work buffer holds 64 + 32·count + 32 bytes, `count ≥ 1`, and 48 bytes
   of stack below the return address are free (16 bytes for `ssz_deserialize_bytes` and
   `ssz_deserialize_bytelist`, 112 for `ssz_hash_tree_root_bytes`, 32 for
   `ssz_mix_in_length`). For the types other than byte vectors, byte lists and wide integers,
   the caller also produces the bytes of the nodes and calls the procedures in order
   ([Types of any size](#types-of-any-size)): that part is tested, not proved.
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

The test covers 3730 cases. For the seven fixed types (754 cases): boundary values and
random values for `serialize` and `hash_tree_root`; valid encodings, every wrong length from 0
to four bytes too long, and (for `boolean`) invalid bytes for `deserialize`; and 48 inputs of
`ssz_hash_pair`. For the types of any size (2976 cases): `deserialize` of the fixed-size ones
on inputs of the right length and of five wrong lengths, `deserialize` of
`ByteList[1, 5, 31, 32, 33, 64, 90]` on inputs within and over the limit, and `serialize` and
`hash_tree_root` (through `ssz_hash_tree_root_bytes` and `ssz_mix_in_length`, and again through
the building blocks) of
`ByteVector[1, 4, 20, 31, 33, 48, 64, 96]`, `uint128`, `uint256`, `ByteList[100]` from empty
to full, `Bitvector[1 … 300]`, `Bitlist[300]`, `Vector[uint64, 5]`, `List[uint64, 10]`,
`Vector[Bytes32, 3]`, `List[Checkpoint, 4]` and a container of five fields; the expected
bytes come from `Ssz.serialize` and `Ssz.hashTreeRoot`, the inputs are built without EthLib.
By-value arguments are passed with garbage in the unused upper bits of the register, and every
output buffer sits between guard bytes.

Without an x86-64 machine, the test runs in a container:

```sh
docker run --rm -v "$PWD":/w -w /w debian:trixie-slim sh -c \
  'apt-get update && apt-get install -y qemu-user gcc-x86-64-linux-gnu make &&
   make test-qemu CC=x86_64-linux-gnu-gcc'
```

## Layout of the repository

| path | contents |
|---|---|
| [`SszAsm/Lib.lean`](SszAsm/Lib.lean) | the whole program `lib` and the 45 top-level theorems |
| [`SszAsm/Axioms.lean`](SszAsm/Axioms.lean) | axiom audit, part of the build |
| [`SszAsm/Serialize.lean`](SszAsm/Serialize.lean), [`Deserialize.lean`](SszAsm/Deserialize.lean), [`DeserializeSmall.lean`](SszAsm/DeserializeSmall.lean) | codecs of the basic types and their proofs |
| [`SszAsm/Copy.lean`](SszAsm/Copy.lean), [`CopyRoot.lean`](SszAsm/CopyRoot.lean) | word copies (generated by [`tools/gen_copy.py`](tools/gen_copy.py), checked by Lean like any other file) |
| [`SszAsm/RootLeaf.lean`](SszAsm/RootLeaf.lean), [`Root.lean`](SszAsm/Root.lean) | `hash_tree_root` |
| [`SszAsm/Bytes.lean`](SszAsm/Bytes.lean), [`Zero.lean`](SszAsm/Zero.lean) | `ssz_serialize_bytes` and `ssz_zero`: byte loops |
| [`SszAsm/DeserializeBytes.lean`](SszAsm/DeserializeBytes.lean) | `ssz_deserialize_bytes`, `ssz_deserialize_bytelist`: length check, then a call to the copy |
| [`SszAsm/RootBytes.lean`](SszAsm/RootBytes.lean), [`MixIn.lean`](SszAsm/MixIn.lean) | `ssz_hash_tree_root_bytes` and `ssz_mix_in_length`: procedures made of calls to the verified ones |
| [`SszAsm/Pack.lean`](SszAsm/Pack.lean) | the nodes laid out in the work buffer are `Ssz.packBytes`; the length word |
| [`SszAsm/Merkle/`](SszAsm/Merkle) | `ssz_merkleize`: the procedure and its loops (`Proc.lean`), what it computes on the buffer against EthLib's upward walk (`Walk.lean`), the theorem against `Ssz.subtreeAt` (`Spec.lean`); hashing inside one region (`Region.lean`) |
| [`SszAsm/Call.lean`](SszAsm/Call.lean) | reasoning about a `call` to a procedure that has a `CallSpec` |
| [`SszAsm/Types.lean`](SszAsm/Types.lean) | encoding and decoding of byte vectors, byte lists and wide integers in EthLib |
| [`SszAsm/Sha/`](SszAsm/Sha) | SHA-256 with SHA-NI: rounds, message schedule, byte order, the 64-byte message |
| [`SszAsm/Spec.lean`](SszAsm/Spec.lean), [`SpecRoot.lean`](SszAsm/SpecRoot.lean) | facts about EthLib's functions at these types |
| [`asm/ssz.s`](asm/ssz.s) | the assembly, generated by [`scripts/Emit.lean`](scripts/Emit.lean) |
| [`test/`](test), [`scripts/Vectors.lean`](scripts/Vectors.lean) | differential test |
