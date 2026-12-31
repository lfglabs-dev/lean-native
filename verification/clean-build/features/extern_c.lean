@[extern "lean_nat_add"] def plus (a b : Nat) : Nat := a + b
def main : IO Unit := IO.println s!"{plus 2 3}"
