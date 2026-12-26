def thirds (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

def main (args : List String) : IO Unit := do
  let n := (args.headD "10").toNat!
  let xs := (Array.range n).map (fun i => (i * 7 + 1).toUInt32)
  let ys := thirds xs
  IO.println s!"{ys.size} {ys.foldl (· + ·) 0} {xs.size}"
