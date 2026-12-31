@[match_pattern] def two : Nat := 2
def f : Nat → Nat | two => 1 | _ => 0
def main : IO Unit := IO.println (f 2)
