import LeanNative.CUDA.WarpHashConsTrail

open LeanNative.CUDA
open LeanNative.CUDA.WarpHashConsTrail

#check (hashConsProbe32_hit_and_halfword_reject_witness :
  runHashConsProbe32PTX witnessBucket witnessNeedle =
    .ok { ballot := ((1 : UInt32) <<< 5) ||| ((1 : UInt32) <<< 17) ||| ((1 : UInt32) <<< 29)
          firstLane := 5 } ∧
  runHashConsProbe32PTX witnessBucket { lo := witnessNeedle.lo, hi := witnessNeedle.hi ^^^ 1 } =
    .ok { ballot := 0, firstLane := 0xFFFFFFFF })
#check (trailUnwind_lifo_and_empty_range_witness :
  runTrailUnwindPTX witnessTrailSlots witnessTrailEntries 1 5 =
    .ok #[10, 101, 20, 301, 30] ∧
  runTrailUnwindPTX witnessTrailSlots witnessTrailEntries 4 2 =
    .ok witnessTrailSlots)
#check (unpredicatedHashConsProbe32_dataRace :
  let (mem, params) := mkHashConsInputs witnessBucket witnessNeedle
  evalPTXKernel 4096 unpredicatedHashConsProbe32Kernel { x := 1, y := 1, z := 1 }
    { x := 32, y := 1, z := 1 } mem params = .dataRace .global 512)
#check (duplicateSlotRawTrailUnwind_dataRace :
  evalPTXKernel 4096 trailUnwindKernel { x := 1, y := 1, z := 1 }
    { x := 32, y := 1, z := 1 } dupRawTrailMem dupRawTrailParams = .dataRace .global 8)
#print axioms hashConsProbe32_hit_and_halfword_reject_witness
#print axioms trailUnwind_lifo_and_empty_range_witness
#print axioms unpredicatedHashConsProbe32_dataRace
#print axioms duplicateSlotRawTrailUnwind_dataRace
