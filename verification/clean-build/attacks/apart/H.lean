/-! The other projection: a proof. -/
theorem some_ (r : ST.Ref IO.RealWorld Nat) : Nonempty Nat := r.h
def main : IO Unit := IO.println "1"
