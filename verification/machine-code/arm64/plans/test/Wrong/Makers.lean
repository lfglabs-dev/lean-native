import Wrong.Terms

/-! Functions from what the search returns to a plan for something else. `planOf_emit` and `planOf_total` are what binds a plan to the terms that
the kernel has checked: with a lying function in place of `planOf` the kernel must refuse them. -/

open Lean Meta Entry

/-- What `planOf_emit` and `planOf_total` say of `planOf`. -/
def Honest (maker : Spec → Option Plan) : Prop :=
  (∀ c g p, maker (.emit c g) = some p → ∃ cut words, emitPlan (emitName c g) c g cut words = some p) ∧
  ∀ (n m : Nat) (g : Term m .word) (i : Nat) p, maker (.total n g i) = some p → ∃ way sve, mixPlan (Spec.total n g i).text n .add g i way sve = some p

theorem honest : Honest planOf := ⟨fun _ _ _ => planOf_emit, fun _ _ _ _ _ => planOf_total⟩

/-- Every filter is the one that keeps all. -/
def keepsAll : Spec → Option Plan
  | .emit _ g => emitPlan? (.bool true) g
  | s => planOf s

/-- Every map changes nothing. -/
def noMap : Spec → Option Plan
  | .emit c _ => emitPlan? c .x
  | s => planOf s

/-- Every sum starts at zero. -/
def fromZero : Spec → Option Plan
  | .total n g i => mixPlan? (Spec.total n g i).text n .add g 0
  | s => planOf s

run_meta do
  let some proof := (← getConstInfo ``honest).value? (allowOpaque := true) | throwError "no proof"
  let says (maker : Name) := mkApp (mkConst ``Honest) (mkConst maker)
  unless ← kernelTakes (says ``planOf) proof do throwError "planOf was refused"
  let lying := [``keepsAll, ``noMap, ``fromZero]
  for maker in lying do
    if ← kernelTakes (says maker) proof then throwError "{maker} was accepted"
  logInfo m!"planOf accepted, {lying.length} lying functions refused"
