/-! No recursion in the terms: a case split, and a helper below the prefix that is recursive and not of `g`. -/
inductive Two where | a | b
@[noinline] def f (b : Bool) : Nat := match b with | true => 0 | false => 1
@[noinline] def e (t : Two) : Nat := match t with | .a => 0 | .b => 1
def g.helper : Nat → Nat | 0 => 7 | n + 1 => g.helper n + 2
@[noinline] def g (n : Nat) : Nat := g.helper n
def h.fixed (n : Nat) : Nat := if z : n = 0 then 7 else h.fixed (n / 2) + 2
termination_by n
@[noinline] def h (n : Nat) : Nat := h.fixed n
def main : IO Unit := IO.println s!"{f true} {e .a} {g 2} {h 2}"
