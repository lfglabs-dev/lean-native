import LeanNative.GPU.Meta.IngestBytecode

open LeanNative.GPU.Meta.IngestBytecode

#check flatOpTag_and_packedFlatOp_roundtrip
#check flatOp_header_tag_and_fixed_decode_roundtrip
#check compileLNIR0Module_trap_and_return_lowered
#check compileLNIR0Module_unknown_fn_or_invalid_jump_rejected

#print axioms flatOpTag_and_packedFlatOp_roundtrip
#print axioms flatOp_header_tag_and_fixed_decode_roundtrip
#print axioms compileLNIR0Module_trap_and_return_lowered
#print axioms compileLNIR0Module_unknown_fn_or_invalid_jump_rejected

def smokeTestIngestBytecode : Bool :=
  let p := encodeFlatOpHeader (.trapIsDefEq 3 1 2 .instances)
  let dec := decodeFixedOp? p
  match dec with | some (.trapIsDefEq 3 1 2 .instances) => p.opcode == FlatOpTag.trapIsDefEq.toUInt8 | _ => false

#guard smokeTestIngestBytecode = true
