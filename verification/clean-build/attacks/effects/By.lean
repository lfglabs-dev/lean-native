/-! As `Args.lean`, and the effect is in what `keep` is replaced by. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def loudKeep (n _m : Nat) : Nat := dbgTrace "by" fun _ => n
@[implemented_by loudKeep] def keep (n _m : Nat) : Nat := n
@[noinline] def inKeep : Nat → Nat | 0 => 0 | n + 1 => inKeep (keep n (n * 7)) + 2
def main : IO Unit := IO.println s!"{inKeep 2}"
