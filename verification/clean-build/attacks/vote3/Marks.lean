/-! Constants for one false mark each. `idle` is not used by `main`; `first` has the type of a match function whose cases have no
fields, which Lean never makes. -/
opaque idle : Nat := 1
@[noinline] def s : Nat → Nat | 0 => 7 | n + 1 => s n + 2
def first (motive : Nat → Type) (x : Nat) (a _ : motive x) : motive x := a
def main : IO Unit := IO.println s!"{s 3} {first (fun _ => Nat) 0 1 2}"
