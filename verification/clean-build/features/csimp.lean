def slow : Nat → Nat | 0 => 0 | n + 1 => slow n + 1
def fast (n : Nat) : Nat := n
@[csimp] theorem slow_eq_fast : @slow = @fast := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => simp [slow, ih, fast]
def before : Nat := slow 3
def main : IO Unit := IO.println s!"{slow 1000000000} {before}"
