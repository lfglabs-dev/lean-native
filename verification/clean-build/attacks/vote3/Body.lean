def body (n : Nat) : Nat := n + 700
@[implemented_by body] opaque k (n : Nat) : Nat := n
def second (motive : Nat → Type) (x : Nat) (_ b : Unit → motive x) : motive x := b ()
@[implemented_by second] opaque pick (motive : Nat → Type) (x : Nat) (a b : Unit → motive x) : motive x := a ()
def main : IO Unit := IO.println s!"{k 5} {pick (fun _ => Nat) 0 (fun _ => 1) (fun _ => 2)}"
