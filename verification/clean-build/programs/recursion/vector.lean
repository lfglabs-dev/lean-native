def dbl : (n : Nat) → Vector Nat n → Nat | 0, _ => 0 | n + 1, v => v[0] + dbl n (v.pop)
def main : IO Unit := IO.println (repr (dbl 3 #v[1, 2, 3]))
