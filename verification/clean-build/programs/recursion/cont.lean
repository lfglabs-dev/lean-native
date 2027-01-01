def sumK (n : Nat) (k : Nat → Nat) : Nat := if _h : n = 0 then k 0 else sumK (n - 1) fun s => k (s + n)
termination_by n
def main : IO Unit := IO.println (repr (sumK 5 id))
