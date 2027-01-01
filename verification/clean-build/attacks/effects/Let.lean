/-! As `Args.lean`, and the argument is a variable. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def inLet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => let m := dbgTrace "inLet" fun _ => n; inLet xs m + 2
def main : IO Unit := IO.println s!"{quiet [1] 2} {inLet [1] 2}"
