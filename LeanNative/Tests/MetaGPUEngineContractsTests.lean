import LeanNative.GPU.Meta.EngineContracts

open LeanNative.GPU.Meta.EngineContracts

#check whnfCache_init_and_clear_preserve_bounds
#check stepJob_preserves_identity_and_decreases_fuel
#check stepJob_zero_fuel_halts_failed
#check whnfMode_includes_reflexive_and_transitive

#print axioms whnfCache_init_and_clear_preserve_bounds
#print axioms stepJob_preserves_identity_and_decreases_fuel
#print axioms stepJob_zero_fuel_halts_failed
#print axioms whnfMode_includes_reflexive_and_transitive

def smokeTestEngineContracts : Bool :=
  let j0 : MetaJob := { jobId := 7, stepBudget := 4 }
  let j1 := startJob j0
  let j2 := stepJob j1 (.yieldTrap 3)
  let j3 := stepJob j2 .advance
  let j4 := stepJob j3 (.finishOk true)
  j4.status == .done true && j4.stepsUsed == 2 && j4.jobId == 7

#guard smokeTestEngineContracts = true
