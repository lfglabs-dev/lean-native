/-! A recursive call without its last argument, and an effect in another one: once for both calls of `g`. -/
@[noinline] def less (a n m : Nat) : Nat := if _h : n = 0 then a + m else
  let g := less (dbgTrace "less" fun _ => a + 1) (n - 1)
  g m + g (m + 1)
termination_by n
def main : IO Unit := IO.println s!"{less 1 1 3}"
