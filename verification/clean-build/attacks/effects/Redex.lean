/-! A function that is applied at once: Lean puts the argument in before it makes the term, and then it is there twice. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def once (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => let x := k n; x + x + once k n
@[noinline] def redex (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => (fun x => x + x + redex k n) (k n)
def main : IO Unit := IO.println s!"{quiet [1] 2} {once (say "k") 2} {redex (say "k") 2}"
