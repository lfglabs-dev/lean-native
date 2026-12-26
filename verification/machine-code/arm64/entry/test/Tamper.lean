import Entry.Name
import Entry.Sum
import Entry.Boxed

/-! Every byte of the entries, with each of the 255 other values: how many does `check` accept?
`lake env lean --run test/Tamper.lean PLAN...`. The theorem `check_unique` says it for every change of any number of bytes. -/

open Entry

def sweep (p : Plan) : IO Nat := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range 255).filterMap fun d =>
      let v := b.bytes.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if check p b.base b.sve (b.bytes.set i v) then some (i, v.toNat) else none
  let rows := (List.range b.bytes.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{p.name}: {b.bytes.length} bytes, {255 * b.bytes.length} changes, {bad.length} accepted {bad.take 8}"
  return bad.length

/-- The plans with these names. -/
def plans (names : List String) : IO (List Plan) := names.mapM fun n => match planOf? n with
  | some p => pure p
  | none => throw (.userError s!"{n}: no plan")

def main (args : List String) : IO UInt32 := do
  let mut n := 0
  for p in [sumPlan, filterPlan, boxed3Plan] ++ (← plans args) do n := n + (← sweep p)
  return if n = 0 then 0 else 1
