def Endless (f : Nat → Nat) (n : Nat) : Prop := f n ≠ 0 ∧ Endless f (f n)
coinductive_fixpoint
theorem first {f : Nat → Nat} {n : Nat} (h : Endless f n) : f n ≠ 0 := by rw [Endless] at h; exact h.1
@[noinline] def next (n : Nat) : Nat := n + 1
def main : IO Unit := IO.println (repr (next 4))
