inductive Even : Nat → Prop | z : Even 0 | s : Even n → Even (n+2)
def main : IO Unit := IO.println 1
