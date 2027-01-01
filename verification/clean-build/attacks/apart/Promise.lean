/-! A promise of another type. -/
def retag (p : IO.Promise Nat) : IO.Promise Bool := by cases p with | _ p h => constructor; exact p; exact ⟨true⟩
@[noinline] def put : IO Nat := do
  let p ← IO.Promise.new
  (retag p).resolve true
  return p.result!.get
def main : IO Unit := do IO.println s!"{← put}"
