import Entry.FilterProof
import Entry.Name
import Entry.Sum

/-! Every byte of the entries, with each of the 255 other values: how many does `check` accept?
`lake env lean --run test/Tamper.lean`. The theorem `check_unique` says it for every change of any number of bytes. -/

open Entry

def sweep (p : Plan) (values : Nat := 255) : IO Nat := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range values).filterMap fun d =>
      let v := b.bytes.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if check p b.base b.fast (b.bytes.set i v) then some (i, v.toNat) else none
  let rows := (List.range b.bytes.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{p.name}: {b.bytes.length} bytes, {values * b.bytes.length} changes, {bad.length} accepted {bad.take 8}"
  return bad.length

def main : IO UInt32 := do
  let mut n := 0
  for p in [sumPlan, filterPlan] do n := n + (← sweep p)
  -- a plan of the general translation, with a condition and a body: one other value for each byte
  for name in ["emit_u32_ATElv100_v_Xvv5_"] do
    let some p := planOf? name | throw (.userError s!"no plan {name}")
    n := n + (← sweep p 1)
  return if n = 0 then 0 else 1
