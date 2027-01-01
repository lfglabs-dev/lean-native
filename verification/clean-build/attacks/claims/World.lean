/-! The world that an action is given is a value for the kernel, and nothing in a run: what the action did is not undone by giving back the old world.
So `put` and `skip` are equal, `equal` is `true` by a theorem, and the first one leaves another number in `r`. -/
@[noinline] def put (σ : Type) (r : ST.Ref σ Nat) : ST σ Nat := fun w => match (r.swap 5 : ST σ Nat) w with | .mk m _ => .mk (7 + m - m) w
@[noinline] def skip (σ : Type) (_ : ST.Ref σ Nat) : ST σ Nat := fun w => .mk 7 w
def with_ (f : (σ : Type) → ST.Ref σ Nat → ST σ Nat) : Nat := runST fun σ => do let r ← ST.mkRef 0; let n ← f σ r; return n + (← r.get)
theorem same : with_ put = with_ skip := by
  have : put = skip := by
    funext σ r w; unfold put skip; split; simp
  rw [this]
def equal : Bool := decide (with_ put = with_ skip)
theorem says_true : equal = true := by simp [equal, same]
def main : IO Unit := IO.println s!"{equal}"
