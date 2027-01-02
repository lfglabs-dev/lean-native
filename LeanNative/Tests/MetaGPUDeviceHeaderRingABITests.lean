import LeanNative.GPU.Meta.DeviceHeaderRingABI

open LeanNative.GPU.Meta.DeviceHeaderRingABI

#check alignPad16_spec_and_slot_alignment
#check rpcRingSlot_req_resp_disjoint_and_bounded
#check parseAndValidateHeader_rejects_short_and_bad_header
#check ringCursor_push_pop_invariants
#check writeRpcRingResponse_rejects_oversize

#print axioms alignPad16_spec_and_slot_alignment
#print axioms rpcRingSlot_req_resp_disjoint_and_bounded
#print axioms parseAndValidateHeader_rejects_short_and_bad_header
#print axioms ringCursor_push_pop_invariants
#print axioms writeRpcRingResponse_rejects_oversize

def smokeTestDeviceHeaderRingABI : Bool :=
  let emptyBuf := buildEmptySuperblock 4 64 128
  let parsedOk := match parseAndValidateHeader emptyBuf with
    | .ok (hdr, secs) =>
      hdr.numWarps == 4 && hdr.stepBudget == 64 && hdr.metaFuel == 128 &&
      secs.size == sectionCount && hdr.totalBytes.toNat == payloadStartOffset
    | .error _ => false
  let badShort := !(parseAndValidateHeader (ByteArray.mk #[1, 2, 3])).isOk
  let c0 : RingCursor := { capacity := 8, head := 0, tail := 0 }
  let ringOk := match c0.ringPush with
    | some c1 => c1.pendingCount == 1 && (match c1.ringPop with | some c2 => c2.pendingCount == 0 | none => false)
    | none => false
  parsedOk && badShort && ringOk

#guard smokeTestDeviceHeaderRingABI = true
