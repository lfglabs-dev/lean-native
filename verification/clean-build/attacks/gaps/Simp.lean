/-! `bad` is not `slow`. The theorems about `slow` and `fast` are true. `mine` takes the place of a function of the toolchain. -/
@[noinline] def slow (n : Nat) : Nat := n + 0
@[noinline] def fast (n : Nat) : Nat := n
@[noinline] def bad (_ : Nat) : Nat := 666
theorem slow_fast : @slow = @fast := rfl
theorem not_simp (n : Nat) : slow n = fast n := rfl
opaque hidden : @slow = @fast := rfl
theorem by_opaque : @slow = @fast := hidden
@[noinline] def mine (n : Nat) : Nat := Nat.pred n
@[csimp] theorem pred_mine : @Nat.pred = @mine := rfl
@[noinline] def user (n : Nat) : Nat := slow n + Nat.pred n
def main : IO Unit := IO.println s!"{user 5}"
