import Lean

/- Pinned saved-mono diagnostic. Check the complete executable expression spine,
not type annotations, borrow inference, RC, linked code or effects. -/
namespace ReverseMono
open Lean Compiler.LCNF

private def entryName := `List.reverse._redArg
private def loopName := `List.reverseAux._redArg

private def distinct (ids : List FVarId) : Bool := ids.eraseDups.length == ids.length

private def call (d : LetDecl .pure) (name : Name) (args : Array (Arg .pure)) : Bool :=
  match d.value with
  | .const n [] actual => n == name && actual == args
  | _ => false

def entry (d : Decl .pure) : Bool := Id.run do
  let #[xs] := d.params | return false
  let .code (.let nil (.let recCall (.return result))) := d.value | return false
  return d.name == entryName && distinct [xs.fvarId, nil.fvarId, recCall.fvarId] &&
    call nil ``List.nil #[.erased] &&
    call recCall loopName #[xs.toArg, .fvar nil.fvarId] && result == recCall.fvarId

/-- The two recursive arguments distinguish a decreasing call and a live update. -/
structure Step where
  takeTail : Bool
  takePush : Bool
  deriving DecidableEq

def decode (d : Decl .pure) : Option Step := do
  let #[xs, acc] := d.params | none
  let .code (.cases (.mk ``List _ discr alts)) := d.value | none
  let #[.alt ``List.nil #[] (.return done) _,
        .alt ``List.cons #[hd, tl] (.let push (.let recCall (.return result))) _] := alts
    | none
  let .const n [] #[.fvar next, .fvar out] := recCall.value | none
  guard (d.name == loopName && discr == xs.fvarId && done == acc.fvarId &&
    distinct [xs.fvarId, acc.fvarId, hd.fvarId, tl.fvarId, push.fvarId, recCall.fvarId] &&
    call push ``List.cons #[.erased, hd.toArg, acc.toArg] &&
    n == loopName && result == recCall.fvarId &&
    (next == tl.fvarId || next == xs.fvarId) && (out == push.fvarId || out == acc.fvarId))
  return ⟨next == tl.fvarId, out == push.fvarId⟩

/-- Pure list model of the observed recurrence, with a call budget. -/
def run {α : Type} (step : Step) : Nat → List α → List α → Option (List α)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc
  | k + 1, x :: xs, acc => run step k (if step.takeTail then xs else x :: xs)
      (if step.takePush then x :: acc else acc)

def expected : Step := ⟨true, true⟩

theorem exactBudget {α : Type} (xs acc : List α) :
    run expected (xs.length + 1) xs acc = some (xs.reverse ++ acc) ∧
    run expected xs.length xs acc = none := by
  induction xs generalizing acc with
  | nil => simp [run]
  | cons x xs ih => simpa [run, expected, List.append_assoc] using ih (x :: acc)

def evaluate {α : Type} (root aux : Decl .pure) (xs : List α) : Option (List α) := do
  guard (entry root)
  run (← decode aux) (xs.length + 1) xs []

theorem result {α : Type} (root aux : Decl .pure) (xs : List α)
    (he : entry root = true) (hd : decode aux = some expected) :
    evaluate root aux xs = some xs.reverse := by
  simp [evaluate, guard, he, hd, (exactBudget xs []).1]

-- Mutations retain all direct callees, but violate the dataflow or termination.
private def controls (root d : Decl .pure) : Bool := Id.run do
  let #[xs, acc] := d.params | return false
  let .code (.cases (.mk ty ret discr #[nil, .alt cons params
      (.let push (.let recCall last)) _])) := d.value | return false
  let #[_, tl] := params | return false
  let mutant := fun (args : Array (Arg .pure)) =>
    let bad := { recCall with value := .const loopName [] args }
    let step : Alt .pure := .alt cons params (.let push (.let bad last))
    { d with value := .code (.cases (.mk ty ret discr #[nil, step])) }
  let stuck := mutant #[xs.toArg, .fvar push.fvarId]
  let lost := mutant #[tl.toArg, acc.toArg]
  return decide (decode stuck = some ⟨false, true⟩) && evaluate root stuck [1, 2] == none &&
    decide (decode lost = some ⟨true, false⟩) && evaluate root lost [1, 2] == some []

run_meta do
  let some root ← getMonoDecl? entryName | throwError "missing reverse entry"
  let some aux ← getMonoDecl? loopName | throwError "missing reverse loop"
  unless entry root && decide (decode aux = some expected) && controls root aux &&
      evaluate root aux [1, 2] == some [2, 1] do throwError "reverse mono control failed"
  IO.println (← ppDecl' root .mono)
  IO.println (← ppDecl' aux .mono)

end ReverseMono
