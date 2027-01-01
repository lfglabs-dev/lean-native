@[noinline] def keep (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0

def total (xs : Array UInt32) : UInt32 := xs.foldl (init := 0) (· + ·)

/-- A second caller, so that the symbol `keep` has two uses. -/
def twice (xs : Array UInt32) : Array UInt32 := keep (keep xs)

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind (·.toNat?)).getD 10
  let xs := (Array.range n).map (·.toUInt32)
  let ys := keep xs
  IO.println s!"{ys.size} {total ys} {(twice xs).size} {(xs.map fun x => x + 1).size}"
