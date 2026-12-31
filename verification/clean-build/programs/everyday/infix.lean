def add3 (a b : Nat) := a + b + 3
infixl:65 " +++ " => add3
def main : IO Unit := IO.println (1 +++ 2)
