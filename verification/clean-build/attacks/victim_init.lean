/-! The same for what runs before `main`. -/
initialize log : IO.Ref (List Nat) ← IO.mkRef []
initialize step1 : Unit ← log.modify (1 :: ·)
initialize step2 : Unit ← log.modify (2 :: ·)
def main : IO Unit := do IO.println s!"{← log.get}"
