import LeanNative.CUDA.WarpSliceQueue

open LeanNative.CUDA
open LeanNative.CUDA.WarpSliceQueue

#check bucketClaim_valid_ticket_witness
#check bucketClaim_exhausted_clamp_witness
#check unpredicatedBucketClaim_dataRace
#check sliceEqCopy_bounds_and_barrier_guards

#print axioms bucketClaim_valid_ticket_witness
#print axioms bucketClaim_exhausted_clamp_witness
#print axioms unpredicatedBucketClaim_dataRace
#print axioms sliceEqCopy_bounds_and_barrier_guards

def smokeTestWarpSliceEqCopy : Bool :=
  (match runWarpSliceEqCopyPTX sampleSlice sampleSlice true with
   | .ok (true, dst) => dst == sampleSlice
   | _ => false) &&
  (match runWarpSliceEqCopyPTX sampleSlice mutatedSlice false with
   | .ok (false, dst) => dst == zeroSlice32
   | _ => false) &&
  (match runBucketClaimPTX 1 3 4 with
   | .ok (claims, head) => claims == #[1, 2, 0xFFFFFFFF, 0xFFFFFFFF] && head == 5
   | _ => false) &&
  (match evalPTXKernel defaultKernelFuelPerCTA divergentBarSliceEqCopyKernel
      { x := 1, y := 1, z := 1 } { x := warpSliceWords, y := 1, z := 1 }
      (ByteMemory.zeros (warpSliceWords * 24 + 8))
      { params :=
          [ ("lhs_ptr", 0#64),
            ("rhs_ptr", BitVec.ofNat 64 (warpSliceWords * 8)),
            ("dst_ptr", BitVec.ofNat 64 (warpSliceWords * 16)),
            ("out_eq_ptr", BitVec.ofNat 64 (warpSliceWords * 24)),
            ("do_copy", 0#64) ] } with
   | .barrierDivergence 0 => true
   | _ => false)

#guard smokeTestWarpSliceEqCopy = true
