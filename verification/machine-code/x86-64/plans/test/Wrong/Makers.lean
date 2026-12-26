import Wrong.Terms

/-! Functions from what the search returns to a plan for something else. `planOf_emit`, `planOf_total` and `planOf_joined` are what binds a plan to the terms that
the kernel has checked: with a lying function in place of `planOf` the kernel must refuse them. -/

open Lean Meta Entry

/-- What the three theorems say of `planOf`. -/
def Honest (maker : Spec → Option Plan) : Prop :=
  (∀ c g p, maker (.emit c g) = some p → ∃ w, emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true) w = p) ∧
  (∀ (n m : Nat) (g : Term m .word) (i : Nat) p, maker (.total n g i) = some p →
    Sized n m ∧ ∃ w : Shape, foldPlan (Spec.total n g i).text n .add (g.widen 64 false) i (w.fit m) = p) ∧
  ∀ (n m : Nat) (op : Join) (g : Term m .word) (i : Nat) p, maker (.joined n op g i) = some p →
    Sized n m ∧ ∃ w, foldPlan (Spec.joined n op g i).text n (.join op) (g.widen 64 true) (i % 2 ^ m) w = p

theorem honest : Honest planOf := ⟨fun _ _ _ => planOf_emit, fun _ _ _ _ _ => planOf_total, fun _ _ _ _ _ _ => planOf_joined⟩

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
  | .total n g _ => foldPlan? n g 0
  | s => planOf s

/-- Every minimum is a maximum. -/
def noMin : Spec → Option Plan
  | .joined n .min g i => joinPlan? n .max g i
  | s => planOf s

run_meta do
  let some proof := (← getConstInfo ``honest).value? (allowOpaque := true) | throwError "no proof"
  let says (maker : Name) := mkApp (mkConst ``Honest) (mkConst maker)
  unless ← kernelTakes (says ``planOf) proof do throwError "planOf was refused"
  let lying := [``keepsAll, ``noMap, ``fromZero, ``noMin]
  for maker in lying do
    if ← kernelTakes (says maker) proof then throwError "{maker} was accepted"
  logInfo m!"planOf accepted, {lying.length} lying functions refused"
