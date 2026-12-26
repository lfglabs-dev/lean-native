import Entry.Count

/-! `lake env lean --run test/Count.lean ELEM PLAN...`: instructions for an element in the main loop of each plan, without SVE and with
vectors of 128 bits, and why `offer` refuses the plan. ELEM: bits of an element. `refused` in the place of ELEM: these plans of 32 bits have to
be refused. -/

open Entry

def main (args : List String) : IO UInt32 := do
  let elem :: names := args | throw (.userError "ELEM PLAN...")
  let mut bad := 0
  for n in names do
    let some p := planOf? n | throw (.userError s!"{n}: no plan")
    let counts := ((Count.perElement p).getD []).map fun | some (n, k) => toString (n.toFloat / k.toFloat) | none => "?"
    let why := Count.loses (elem.toNat?.getD 32) p
    IO.println s!"{n}: {", ".intercalate counts} {why.getD "accepted"}"
    if elem == "refused" && why.isNone then bad := bad + 1
  return bad
