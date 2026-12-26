import Entry.Files
import Entry.Name
import Entry.Sum
import Entry.Boxed
import ArmLower.Forms

/-! `lake env lean --run test/Forms.lean PLAN...`: is every instruction of these entries of a form in the list of `ArmLower/Forms.lean`,
which `difftest/emitted.py` compares with a processor? -/

open Entry ArmLower

/-- The plans with these names. -/
def plans (names : List String) : IO (List Plan) := names.mapM fun n => match planOf? n with
  | some p => pure p
  | none => throw (.userError s!"{n}: no plan")

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  for (p, moves) in [(sumPlan, []), (filterPlan, []), (boxed3Plan, []), (objectPlan, objectMoves)] ++ (← plans args).map fun p => (p, Files.movesOf p) do
    let some b := compileMoved moves p | throw (.userError s!"{p.name} does not compile")
    let some ws := words b.bytes | throw (.userError "no words")
    let is := ws.filterMap Arm64.decode
    let new := (is.map form).eraseDups.filter fun f => !forms.contains f
    IO.println s!"{p.name}: {ws.length} instructions, {(is.map form).eraseDups.length} forms, {new.length} not in the list {repr new}"
    bad := bad + new.length + (ws.length - is.length)
  return if bad = 0 then 0 else 1
