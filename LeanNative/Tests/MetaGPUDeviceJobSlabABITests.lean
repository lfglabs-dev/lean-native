import LeanNative.GPU.Meta.DeviceJobSlabABI

open LeanNative.GPU.Meta.DeviceJobSlabABI

#check slabRegions_aligned_ordered_and_disjoint
#check jobElementOffset_within_slab_and_disjoint
#check validateArenaCaps_iff_and_overflow_rejected
#check jobHeader_marshal_roundtrip

#print axioms slabRegions_aligned_ordered_and_disjoint
#print axioms jobElementOffset_within_slab_and_disjoint
#print axioms validateArenaCaps_iff_and_overflow_rejected
#print axioms jobHeader_marshal_roundtrip

def smokeTestDeviceJobSlabABI : Bool :=
  let a : ArenaCapsState := {
    exprLo := #[1, 2], exprHi := #[3, 4], exprTop := 2, levels := #[5], levelTop := 1,
    extra := #[6], extraTop := 1, mvarTop := 1, lmvarTop := 0, trailTop := 0, lctxTop := 1
  }
  let hdr : JobHeaderWire := {
    jobId := 3, status := .haltOk, retTag := 4, retAux := 12, retBits := 0x1122334455667788,
    rootMVarId := 0, exprTop := 2, levelTop := 1, extraTop := 1, mvarTop := 1,
    lmvarTop := 0, trailTop := 0, lctxTop := 1, nextFVar := 5, fnIdx := 1, pc := 10,
    regBase := 0, regsSize := 4, framesSize := 1, objTop := 2, trapResumePc := 11,
    trapDstReg := 2, trapMetaOp := 3, witnessSize := 1, vmId := 7,
    trapLhsRaw := 10, trapRhsRaw := 11, trapMode := 3, trapAuxOff := 0xFFFFFFFF
  }
  let words := encodeJobHeaderWords hdr
  let decOk := match decodeJobHeaderWords words with | .ok d => d == hdr | .error _ => false
  (validateArenaCaps a).isOk && words.length == 32 && decOk &&
  match decodeWarpOutSummary words with
  | .ok s => s.jobId == 3 && s.succeeded && s.retTag == 4 && s.retBits == 0x1122334455667788
  | .error _ => false

#guard smokeTestDeviceJobSlabABI = true
