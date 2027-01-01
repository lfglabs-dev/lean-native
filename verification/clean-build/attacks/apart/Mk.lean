/-! The constructor alone. -/
def same {σ α : Type} (r : ST.RefPointed.type → ST.Ref σ α) : Bool := (fun _ => true) r
def make {σ α : Type} (h : Nonempty α) := fun p => @ST.Ref.mk σ α p h
def main : IO Unit := IO.println s!"{same (σ := Unit) (make (α := Nat) ⟨0⟩)}"
