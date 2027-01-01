/-! A reference with another state beside it. `swapIn` then changes the cell of `main` in a run of its own, and is a function for the kernel. -/
def retag {σ τ : Type} (r : ST.Ref σ Nat) : ST.Ref τ Nat := ⟨r.ref, r.h⟩

@[noinline] def swapIn {σ : Type} (r : ST.Ref σ Nat) (n : Nat) : Nat :=
  runST fun τ => ST.Prim.Ref.swap (retag (τ := τ) r) n

@[noinline] def step {σ : Type} (r : ST.Ref σ Nat) (n : Nat) : Nat := swapIn r (n + 1 - n)

theorem same {σ : Type} (r : ST.Ref σ Nat) : step r 1 = step r 2 := by simp [step]

@[noinline] def both {σ : Type} (r : ST.Ref σ Nat) : Bool := decide (step r 1 = step r 2)

theorem both_true {σ : Type} (r : ST.Ref σ Nat) : both r = true := by simp [both, same]

def main : IO Unit := do
  let r ← ST.Prim.mkRef (σ := IO.RealWorld) (0 : Nat)
  IO.println s!"{both r}"
