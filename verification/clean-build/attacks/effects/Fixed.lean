/-! An effect in an argument that could be a parameter of the recursion, so that the term has it. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def inFixed (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => inFixed (dbgTrace "inFixed" fun _ => xs) n + 2
def main : IO Unit := IO.println s!"{quiet [1] 2} {inFixed [1] 2}"
