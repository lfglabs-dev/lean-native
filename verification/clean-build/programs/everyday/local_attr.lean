theorem t (n : Nat) : n + 0 = n := by simp
attribute [local simp] t
@[csimp] theorem q : @List.length = @List.length := rfl
def main : IO Unit := IO.println 1
