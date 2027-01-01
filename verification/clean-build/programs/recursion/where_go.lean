def total (xs : List Nat) : Nat := go xs 0 where
  go : List Nat → Nat → Nat | [], s => s | x :: xs, s => go xs (s + x)
def main : IO Unit := IO.println (repr (total [1, 2, 3]))
