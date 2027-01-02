import LeanNative.GPU.Meta.WarpScheduler

open LeanNative.GPU.Meta.WarpScheduler

#check runWarpBatch_empty_and_invalid_bounds
#check claimAux_conserves_jobs_and_steal_count
#check stepSlot_progress_and_work_conservation
#check stepAllSlots_preserves_length_jobs_and_counts
#check runRounds_conserves_invariants

#print axioms runWarpBatch_empty_and_invalid_bounds
#print axioms claimAux_conserves_jobs_and_steal_count
#print axioms stepSlot_progress_and_work_conservation
#print axioms stepAllSlots_preserves_length_jobs_and_counts
#print axioms runRounds_conserves_invariants

def smokeTestWarpScheduler : Bool :=
  let jobs : List WarpJobInit := [
    { jobId := 10, workSteps := 1, stepBudget := 4 },
    { jobId := 11, workSteps := 2, stepBudget := 4 },
    { jobId := 12, workSteps := 1, stepBudget := 4 },
    { jobId := 13, workSteps := 3, stepBudget := 2 }
  ]
  match runWarpBatch jobs 2 16 with
  | .ok st =>
    st.slots.length == 2 &&
    st.metrics.totalJobs == 4 &&
    st.metrics.completedOk == 3 &&
    st.metrics.completedErr == 1 &&
    st.metrics.stolenTasks == 2 &&
    sumJobsTaken st.slots == 4 &&
    stealsInSlots st.slots == 2
  | .error _ => false

#guard smokeTestWarpScheduler = true
