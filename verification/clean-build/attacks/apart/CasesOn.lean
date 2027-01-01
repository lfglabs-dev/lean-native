/-! The eliminator for two cases. -/
def one (r : ST.Ref IO.RealWorld Nat) : Nat := ST.Ref.casesOn (motive := fun _ => Nat) r fun _ _ => 1
def main : IO Unit := do let r ← IO.mkRef 1; IO.println s!"{one r}"
