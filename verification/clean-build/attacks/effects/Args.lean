/-! An effect in an argument of a recursive call that the term of a structural recursion does not have. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def inArg (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => inArg xs (dbgTrace "inArg" fun _ => n) + 2
def main : IO Unit := IO.println s!"{quiet [1] 2} {inArg [1] 2}"
