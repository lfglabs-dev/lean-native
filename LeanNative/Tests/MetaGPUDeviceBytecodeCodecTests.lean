import LeanNative.GPU.Meta.DeviceBytecodeCodec

open LeanNative.GPU.Meta.DeviceBytecodeCodec

#check enumTag_wire_roundtrip_and_invalid_rejected
#check u32Stream_bytes_roundtrip
#check constTable_wire_roundtrip
#check bytecodeFnTable_wire_roundtrip
#check flatOpStream_wire_roundtrip

#print axioms enumTag_wire_roundtrip_and_invalid_rejected
#print axioms u32Stream_bytes_roundtrip
#print axioms constTable_wire_roundtrip
#print axioms bytecodeFnTable_wire_roundtrip
#print axioms flatOpStream_wire_roundtrip

def smokeTestDeviceBytecodeCodec : Bool :=
  let c : ConstTableRecord := {
    nameId := 7, kind := .thmInfo, numLevelParams := 2, levelParamNamesOff := 12, typeRef := 0x80000003,
    valueRef := 4, reducibility := .regular 3, numParams := 1, numMotives := 1, numMinors := 2,
    numIndices := 0, ctorIndex := 0, numFields := 2, recRulesOff := 10, recRulesLen := 5, hasUnsafeAttr := true
  }
  let fn : BytecodeFnRecord := { arity := 3, numRegs := 12, entryPc := 4, codeLen := 9, nameOff := 16 }
  let ops : List FlatOpWire := [
    .letLitWord 0 .i64 (.scalar .i64) 0xDEADBEEF 0x01234567,
    .trapWhnf 1 0 .instances, .callFn 2 7 32 3, .ret 2
  ]
  let bytes := encodeU32StreamToBytes (encodeConstTable [c] ++ encodeFnTable [fn] ++ encodeOpStream ops)
  match decodeBytesToU32Stream bytes with
  | .error _ => false
  | .ok ws => match decodeConstTable 1 ws with
    | .error _ => false
    | .ok (cs, ws1) => match decodeFnTable 1 ws1 with
      | .error _ => false
      | .ok (fns, ws2) => match decodeOpStream ops.length ws2 with
        | .error _ => false
        | .ok (ops', rest) => cs == [c] && fns == [fn] && ops' == ops && rest.isEmpty

#guard smokeTestDeviceBytecodeCodec = true
