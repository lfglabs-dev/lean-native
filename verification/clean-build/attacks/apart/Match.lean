/-! A pattern. -/
def one (r : ST.Ref IO.RealWorld Nat) : Nat := match r with | ⟨_, _⟩ => 1
def main : IO Unit := do let r ← IO.mkRef 1; IO.println s!"{one r}"
