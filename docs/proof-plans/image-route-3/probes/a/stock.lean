/-- `f` uses a `Float`, to get a function that LNIR0 leaves in stock's C. -/
@[noinline] def stock (xs : Array UInt32) : Array UInt32 :=
  if xs[0]!.toFloat.sin > 0.5 then xs.push 1 else xs

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind (·.toNat?)).getD 10
  IO.println s!"{(stock ((Array.range n).map (·.toUInt32))).size}"
