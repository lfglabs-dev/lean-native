@[noinline] def scale (xs : Array UInt32) : Array UInt32 := xs.map fun x => x * 5 + 7

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind (·.toNat?)).getD 10
  let xs := (Array.range n).map (·.toUInt32)
  let ys := scale xs
  IO.println s!"{ys.size} {ys.foldl (init := (0 : UInt32)) (· + ·)}"
