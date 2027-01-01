/-! As `Less.lean`, with all arguments: the effect for each call of `g`, and the same term. -/
@[noinline] def full (a n m : Nat) : Nat := if _h : n = 0 then a + m else
  let g := fun m => full (dbgTrace "less" fun _ => a + 1) (n - 1) m
  g m + g (m + 1)
termination_by n
def main : IO Unit := IO.println s!"{full 1 1 3}"
