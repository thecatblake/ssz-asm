module

import SszAsm.ChunkCount
import SszAsm.MerkleDepth
import SszAsm.LengthChunk
import SszAsm.Sha256.HashPair

/-!
# What the main theorems depend on

Each check below fails the build if the theorem starts to depend on anything other than the three
standard principles of Lean's library (`propext`, `Classical.choice`, `Quot.sound`). In particular
none of them depends on `sorryAx`, or on `Lean.ofReduceBool`/`Lean.trustCompiler`, which proofs
by compiled evaluation would add.
-/

/-- info: 'SszAsm.ChunkCount.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.ChunkCount.spec

/-- info: 'SszAsm.MerkleDepth.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.MerkleDepth.spec

/-- info: 'SszAsm.LengthChunk.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.LengthChunk.spec

/-- info: 'SszAsm.HashPair.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.HashPair.spec

/-- info: 'SszAsm.HashPair.progWords_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SszAsm.HashPair.progWords_eq
