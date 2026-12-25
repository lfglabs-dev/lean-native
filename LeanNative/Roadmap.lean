import LeanNative.Proofs.AxiomCone
import LeanNative.Roadmap.IR02TypedPlans
import LeanNative.Roadmap.IR03PreErasure
import LeanNative.Roadmap.IR04RegionDeps
import LeanNative.Roadmap.IR05ScheduleReplay
import LeanNative.Roadmap.IR06Adler32
import LeanNative.Roadmap.IR07VersionedBuffers
import LeanNative.Roadmap.IR08CostSemantics
import LeanNative.Roadmap.IR09GpuValidate
import LeanNative.Roadmap.IR10Placement
import LeanNative.Roadmap.IR11MaxSegmentSum
import LeanNative.Roadmap.IR12ProofCache
import LeanNative.Roadmap.IR13ProposerReplay
import LeanNative.Roadmap.IR14EGraphExtract
import LeanNative.Roadmap.IR15BoundsAndOpt

/-- Roadmap theorems whose axiom list gained `Classical.choice` with Lean 4.37. -/
def LeanNative.Roadmap.choiceSince437 : List Lean.Name :=
  [ ``IR04RegionDeps.checkFlowLegal_sound
  , ``IR04RegionDeps.positive_mapReduce
  , ``IR04RegionDeps.positive_adler
  , ``IR04RegionDeps.reject_conflictingWrite
  , ``IR04RegionDeps.reject_aliasConflict
  , ``IR04RegionDeps.reject_sub_reorder
  , ``IR04RegionDeps.reject_adler_reorder
  , ``IR05ScheduleReplay.replayWitness_no_fallback_when_disabled
  , ``IR05ScheduleReplay.positive_four_chunks
  , ``IR05ScheduleReplay.negative_gap
  , ``IR05ScheduleReplay.negative_overlap
  , ``IR05ScheduleReplay.negative_stale
  , ``IR05ScheduleReplay.negative_duplicate_seed
  , ``IR05ScheduleReplay.negative_chunk_out_of_range
  , ``IR05ScheduleReplay.negative_fallback_disabled
  , ``IR05ScheduleReplay.negative_fallback_disabled_clean
  , ``IR05ScheduleReplay.positive_fallback_enabled
  , ``IR06.join_assoc
  , ``IR06.join_normalized
  , ``IR08.par_span_le_seq_work
  , ``IR10Placement.invalid_and_oom_lose_before_ranking
  , ``IR10Placement.placement_flip_under_profiles
  , ``IR10Placement.placement_flip_on_residency
  , ``IR14EGraphExtract.replayDeriv_sound
  , ``IR14EGraphExtract.matches_exhaustive_small_optimum
  , ``IR14EGraphExtract.heldout_budget_comparison
  , ``IR14EGraphExtract.zero_mul_select_replay ]

run_cmd do
  let uses := LeanNative.Proofs.auditClassicalUse (← Lean.getEnv) LeanNative.Roadmap.choiceSince437
  unless uses.isEmpty do
    throwError "roadmap axiom audit rejected {LeanNative.Proofs.renderConeViolations uses}"
