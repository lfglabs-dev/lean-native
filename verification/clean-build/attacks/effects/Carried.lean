/-! No recursion in the file: a pair of `csimp`, and a function that is given to it brings the effect. -/
@[noinline] def first (k : Nat → Nat) := k 1 + 1 - k 1
@[noinline] def second (k : Nat → Nat) := k 2 + 1 - k 2
@[csimp] theorem change : @first = @second := by funext k; simp [first, second]
@[noinline] def say (n : Nat) := dbgTrace (toString n) fun _ => n
def main : IO Unit := IO.println (first say)
