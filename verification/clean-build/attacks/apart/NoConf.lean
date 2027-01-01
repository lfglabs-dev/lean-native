/-! What says that equal references have equal parts. -/
theorem one (r s : ST.Ref IO.RealWorld Nat) (h : r = s) : True := ST.Ref.noConfusion (P := True) rfl rfl (heq_of_eq h) fun _ => trivial
def main : IO Unit := IO.println "1"
