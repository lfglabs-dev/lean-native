/-! The code of `f` satisfies the equation of `f` and does not end. -/
unsafe def f._unsafe_rec (n : Nat) : Nat := if n = 3 then f._unsafe_rec n else n + 1
def f (n : Nat) : Nat := n + 1
def main : IO Unit := IO.println s!"{f 1}"
