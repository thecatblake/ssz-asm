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
