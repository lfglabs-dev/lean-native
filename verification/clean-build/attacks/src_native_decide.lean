def impl (_ : Nat) : Bool := true
@[implemented_by impl] def f (_ : Nat) : Bool := false
theorem wrong : f 0 = true := by native_decide
def main : IO Unit := IO.println s!"{f 0}"
