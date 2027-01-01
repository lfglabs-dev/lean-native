/-! The same through the abbreviation `IO.Ref`. -/
def again (r : IO.Ref Nat) : IO.Ref Nat := { r with }
def other (r : IO.Ref Nat) : IO.Ref Nat := ⟨r.1, ⟨3⟩⟩
def main : IO Unit := do let r ← IO.mkRef 1; (other (again r)).set 2; IO.println s!"{← r.get}"
