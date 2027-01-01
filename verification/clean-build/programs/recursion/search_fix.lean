def find (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else find p (n + 1)
partial_fixpoint
def main : IO Unit := IO.println (repr (find (· > 7) 0))
