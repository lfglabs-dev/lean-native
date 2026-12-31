initialize counter : IO.Ref Nat ← IO.mkRef 5
initialize table : Array Nat ← return Array.range 4

def main : IO Unit := do
  counter.modify (· + 1)
  IO.println s!"{← counter.get} {table}"
