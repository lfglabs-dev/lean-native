def collatz (n s : Nat) : Option Nat := if n ≤ 1 then some s else if n % 2 = 0 then collatz (n / 2) (s + 1) else collatz (3 * n + 1) (s + 1)
partial_fixpoint
def main : IO Unit := IO.println (repr (collatz 27 0))
