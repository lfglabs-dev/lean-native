/-! A reference of the same state with another type beside it: what is written is no value of the type that is read. -/
def retag {σ α : Type} (β : Type) (r : ST.Ref σ α) (h : Nonempty β) : ST.Ref σ β := .mk r.ref h
@[noinline] def put : ST IO.RealWorld Nat := do
  let r ← ST.Prim.mkRef (σ := IO.RealWorld) (5 : Nat)
  (ST.Prim.Ref.set (retag Bool r ⟨true⟩) true)
  ST.Prim.Ref.get r
def main : IO Unit := do IO.println s!"{← put}"
