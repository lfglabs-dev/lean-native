/-! A pair of `csimp` that Lean uses only while `Inner` is open, so not in `main`. -/
@[noinline] def slow (n : Nat) : Nat := n + 1
@[noinline] def fast (n : Nat) : Nat := 1 + n
namespace Inner
@[scoped csimp] theorem slow_fast : @slow = @fast := by funext n; simp [slow, fast, Nat.add_comm]
end Inner
def main : IO Unit := IO.println s!"{slow 2}"
