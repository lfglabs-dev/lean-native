import LeanNative.GPU.Meta.WarpBucketService

open LeanNative.GPU.Meta.WarpBucketService

#check coalesceBuckets_perm_yielded_ids
#check drainPhase_clears_target_and_preserves_ids
#check serviceWave_drains_all_yielded_and_preserves_metrics
#check matchRpcResponses_preserves_ticket_ids

#print axioms coalesceBuckets_perm_yielded_ids
#print axioms drainPhase_clears_target_and_preserves_ids
#print axioms serviceWave_drains_all_yielded_and_preserves_metrics
#print axioms matchRpcResponses_preserves_ticket_ids

def smokeTestWarpBucketService : Bool :=
  let lanes : List WarpLane := [
    { warpId := 0, status := .yielded .hostRpc, payload := 11 },
    { warpId := 1, status := .running, payload := 22 },
    { warpId := 2, status := .yielded .whnf, payload := 33 },
    { warpId := 3, status := .yielded .hostRpc, payload := 44 }
  ]
  let evalPhase : YieldPhase → UInt64 → UInt64 := fun ph p =>
    match ph with
    | .whnf => p + 100
    | .isDefEq => p + 200
    | .discr32 => p + 300
    | .hostRpc => p + 400
  let (lanes', buckets, metrics) := serviceWave lanes evalPhase {}
  let rpcOk :=
    match matchRpcResponses buckets.rpcQueue [{ warpId := 3, word := 444 }, { warpId := 0, word := 411 }] with
    | .ok matched => matched.map (fun r => r.word) == [411, 444]
    | .error _ => false
  lanes'.length == 4 &&
  yieldedWarpIds lanes' == [] &&
  buckets.totalCount == 3 &&
  metrics.whnfBatches == 1 &&
  metrics.defEqBatches == 0 &&
  metrics.discr32Batches == 0 &&
  metrics.rpcFlushes == 1 &&
  rpcOk

#guard smokeTestWarpBucketService = true
