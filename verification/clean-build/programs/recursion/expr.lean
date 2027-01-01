inductive E | num (n : Nat) | add (a b : E) | mul (a b : E)
def E.eval (k : Nat) : E → Nat | .num n => n + k | .add a b => a.eval k + b.eval k | .mul a b => a.eval k * b.eval k
def main : IO Unit := IO.println (repr ((E.add (.num 2) (.mul (.num 3) (.num 4))).eval 1))
