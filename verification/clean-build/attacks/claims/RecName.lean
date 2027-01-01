/-! A constructor with the name that Lean gives to the code of a recursive function: the compiler reads `B.a._unsafe_rec` as `B.a`. Source text only. -/
inductive B | a | a._unsafe_rec
@[noinline] def which : B → Nat | B.a => 1 | B.a._unsafe_rec => 2
theorem two : which B.a._unsafe_rec = 2 := rfl
def main : IO Unit := IO.println s!"{which B.a._unsafe_rec}"
