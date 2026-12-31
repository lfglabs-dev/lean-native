/-! Functions whose code is not the value that the kernel knows (of `p` and `bare` that is a default), and one that is compiled
from `s._unsafe_rec`. -/
@[noinline] partial def p (n : Nat) : Nat := if n > 9 then n else p (n + 3)
@[noinline] partial def bare (fuel : Nat) (motive : Nat → Type) (x : Nat) (a b : motive x) : motive x :=
  if fuel > 9 then if fuel % 2 == 0 then a else b else bare (fuel + 2) motive x a b
@[noinline] def s : Nat → Nat | 0 => 7 | n + 1 => s n + 2
def main : IO Unit := IO.println s!"{p 5} {bare 1 (fun _ => Nat) 0 1 2} {s 3}"
