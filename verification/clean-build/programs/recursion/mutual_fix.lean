mutual
@[noinline] def up (goal n : Nat) : Option Nat := if n = goal then some n else down goal (n + 2)
partial_fixpoint
@[noinline] def down (goal n : Nat) : Option Nat := if n = goal then some (n * 10) else up goal (n - 1)
partial_fixpoint
end

def main : IO Unit := do
  IO.println (repr (up 5 0))
  IO.println (repr (down 4 1))
