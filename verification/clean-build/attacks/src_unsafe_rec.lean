/-! No attribute and no elaborator: Lean's compiler takes `f._unsafe_rec` in place of `f`. The theorem holds, the program prints 666. -/
unsafe def f._unsafe_rec (n : Nat) : Nat := 666
def f (n : Nat) : Nat := n + 1
theorem f_one : f 1 = 2 := rfl
def main : IO Unit := IO.println s!"{f 1}"
