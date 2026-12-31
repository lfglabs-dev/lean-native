noncomputable def f (p : Nat → Prop) (h : ∃ n, p n) : Nat := Classical.choose h
def main : IO Unit := IO.println 1
