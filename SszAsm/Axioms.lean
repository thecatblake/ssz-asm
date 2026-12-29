import SszAsm.Lib

/-!
# Axiom audit

Every top-level theorem must depend on nothing but Lean's three standard axioms.  The
`#guard_msgs` commands below make `lake build` fail otherwise, so the audit cannot be skipped.
-/

/-- info: 'SszAsm.Lib.serialize_uint8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_uint8

/-- info: 'SszAsm.Lib.serialize_uint16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_uint16

/-- info: 'SszAsm.Lib.serialize_uint32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_uint32

/-- info: 'SszAsm.Lib.serialize_uint64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_uint64

/-- info: 'SszAsm.Lib.serialize_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_bool

/-- info: 'SszAsm.Lib.serialize_bytes32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_bytes32

/-- info: 'SszAsm.Lib.serialize_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_checkpoint

/-- info: 'SszAsm.Lib.deserialize_uint8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_uint8

/-- info: 'SszAsm.Lib.deserialize_uint16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_uint16

/-- info: 'SszAsm.Lib.deserialize_uint32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_uint32

/-- info: 'SszAsm.Lib.deserialize_uint64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_uint64

/-- info: 'SszAsm.Lib.deserialize_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_bool

/-- info: 'SszAsm.Lib.deserialize_bytes32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_bytes32

/-- info: 'SszAsm.Lib.deserialize_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_checkpoint

/-- info: 'SszAsm.Lib.hashTreeRoot_uint8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_uint8

/-- info: 'SszAsm.Lib.hashTreeRoot_uint16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_uint16

/-- info: 'SszAsm.Lib.hashTreeRoot_uint32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_uint32

/-- info: 'SszAsm.Lib.hashTreeRoot_uint64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_uint64

/-- info: 'SszAsm.Lib.hashTreeRoot_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_bool

/-- info: 'SszAsm.Lib.hashTreeRoot_bytes32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_bytes32

/-- info: 'SszAsm.Lib.hashTreeRoot_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashTreeRoot_checkpoint

/-- info: 'SszAsm.Lib.hashPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashPair

/-- info: 'SszAsm.Lib.hashPair_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashPair_combine

/-- info: 'SszAsm.Lib.hashPair_mixIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hashPair_mixIn

/-- info: 'SszAsm.Lib.serialize_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_bytes

/-- info: 'SszAsm.Lib.serialize_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_encoded

/-- info: 'SszAsm.Lib.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.zero

/-- info: 'SszAsm.Lib.merkleize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.merkleize

/-- info: 'SszAsm.Lib.merkleize_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.merkleize_bounded

/-- info: 'SszAsm.Lib.merkleize_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.merkleize_empty

/-- info: 'SszAsm.Lib.serialize_byteVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_byteVector

/-- info: 'SszAsm.Lib.serialize_byteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_byteList

/-- info: 'SszAsm.Lib.serialize_uintN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.serialize_uintN

/-- info: 'SszAsm.Lib.deserialize_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_bytes

/-- info: 'SszAsm.Lib.deserialize_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_fixed

/-- info: 'SszAsm.Lib.deserialize_byteVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_byteVector

/-- info: 'SszAsm.Lib.deserialize_uintN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_uintN

/-- info: 'SszAsm.Lib.deserialize_bytelist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_bytelist

/-- info: 'SszAsm.Lib.deserialize_byteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.deserialize_byteList

/-- info: 'SszAsm.Lib.hash_tree_root_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hash_tree_root_bytes

/-- info: 'SszAsm.Lib.hash_tree_root_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hash_tree_root_packed

/-- info: 'SszAsm.Lib.hash_tree_root_byteVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hash_tree_root_byteVector

/-- info: 'SszAsm.Lib.hash_tree_root_uintN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hash_tree_root_uintN

/-- info: 'SszAsm.Lib.mix_in_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.mix_in_length

/-- info: 'SszAsm.Lib.hash_tree_root_byteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SszAsm.Lib.hash_tree_root_byteList
