/-! Constants for one false mark each. `idle` is not used by `main`; `first` has the type of a match function whose cases have no
fields, which Lean never makes. The equation of `dot` is proved by cases. -/
opaque idle : Nat := 1
@[noinline] def s : Nat → Nat | 0 => 7 | n + 1 => s n + 2
def first (motive : Nat → Type) (x : Nat) (a _ : motive x) : motive x := a
@[noinline] def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0
def main : IO Unit := IO.println s!"{s 3} {first (fun _ => Nat) 0 1 2} {dot [1, 2] [3, 4]}"
