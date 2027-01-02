import LeanNative.GPU.Meta.CasesRewriteTactics

open LeanNative.GPU.Meta.CasesRewriteTactics

#check assignMVarChecked_consistent_and_acyclic
#check replaceGoal_all_unassigned
#check insertCtorSorted_preserves_sorted_and_length
#check eqTransport_direction_and_xor_involution
#check casesBranchStep_rejects_bad_motive_or_colliding_indices
#check rwStep_miss_preserves_state

#print axioms assignMVarChecked_consistent_and_acyclic
#print axioms replaceGoal_all_unassigned
#print axioms insertCtorSorted_preserves_sorted_and_length
#print axioms eqTransport_direction_and_xor_involution
#print axioms casesBranchStep_rejects_bad_motive_or_colliding_indices
#print axioms rwStep_miss_preserves_state

def smokeTestCasesRewriteTactics : Bool :=
  let st0 : TacticState := {
    exprs := #[.sort 0, .const 10, .const 11, .mvar 0]
    mvars := #[{ typeRef := ⟨0⟩, lctxFVars := #[1] }]
    goals := [{ mvarId := 0, target := ⟨0⟩ }]
  }
  let ctorA : IndCtorSpec := { ctorId := 20, ctorIndex := 2, indId := 1, fieldTypes := [⟨1⟩] }
  let ctorB : IndCtorSpec := { ctorId := 21, ctorIndex := 0, indId := 1, fieldTypes := [⟨1⟩, ⟨2⟩] }
  let sorted := insertCtorSorted [ctorA] ctorB
  let (stCtor, okCtor) := constructorBranchStep st0 1 ctorB 16
  let badRec : RecursorSpec := { recId := 30, indId := 1, numMotives := 1, numMinors := 1, minorTypes := [⟨1⟩] }
  let (stCasesBad, okCasesBad) := casesBranchStep st0 1 [1, 2] badRec 1 16
  let hit : RewriteHit := { newExpr := ⟨1⟩, eqSort := ⟨0⟩, eqProof := ⟨2⟩, isBackward := true }
  let (stRw, okRw) := rwStep st0 false (some hit) 16
  sorted.map (·.ctorIndex) == [0, 2] &&
  okCtor && stCtor.goals.length == 2 && isMVarAssigned stCtor.mvars 0 &&
  !okCasesBad && stCasesBad == st0 &&
  okRw && stRw.goals.length == 1 && isMVarAssigned stRw.mvars 0

#guard smokeTestCasesRewriteTactics = true
