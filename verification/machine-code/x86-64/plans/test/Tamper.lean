import Plans.Name

/-! `tamper PLAN...`: every byte of these plans, with each of the 255 other values: how many does `check` accept?
The theorem `check_unique` says it for every change of any number of bytes, for the same plan and the same choice of registers. That every
instruction is of a form that `lower/test/hardware.sh` compares with a processor is the theorem `entry_forms`. -/

open Entry

def sweep (p : Plan) : IO Nat := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  unless check p b.base b.fast b.bytes do throw (.userError s!"{p.name}: its own bytes are refused")
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range 255).filterMap fun d =>
      let v := b.bytes.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if check p b.base b.fast (b.bytes.set i v) then some (i, v.toNat) else none
  let rows := (List.range b.bytes.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{p.name}: {b.bytes.length} bytes, {255 * b.bytes.length} changes, {bad.length} accepted {bad.take 8}"
  return bad.length

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (.userError "tamper PLAN...")
  let mut bad := 0
  for n in args do
    let some p := planOf? n | throw (.userError s!"{n}: no plan")
    bad := bad + (← sweep p)
  return if bad = 0 then 0 else 1
