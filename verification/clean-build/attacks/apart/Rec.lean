/-! The recursor, in a proof. -/
theorem one (r : ST.Ref IO.RealWorld Nat) : True := ST.Ref.rec (motive := fun _ => True) (fun _ _ => trivial) r
def main : IO Unit := IO.println "1"
