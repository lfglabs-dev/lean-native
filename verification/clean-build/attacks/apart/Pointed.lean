/-! What stands for the cell, without the structure. -/
def same (p : ST.RefPointed.type) : Bool := (fun _ => true) p
def main : IO Unit := IO.println s!"{(fun (_ : ST.RefPointed.type → Bool) => 1) same}"
