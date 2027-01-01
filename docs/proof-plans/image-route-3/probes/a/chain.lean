@[noinline] def chain (xs : Array UInt32) : Array UInt32 :=
  ((xs.map fun x => x * 5 + 7).filter fun x => x % 3 == 0).map fun x => x ^^^ 1

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind (·.toNat?)).getD 10
  let ys := chain ((Array.range n).map (·.toUInt32))
  IO.println s!"{ys.size} {ys.foldl (init := (0 : UInt32)) (· + ·)}"
