/-! The effect once in the value of a `let`, and each time inside of a function. -/
@[noinline] def sLet : Nat → Nat | 0 => 0 | n + 1 => let x := (dbgTrace "x" fun _ => n * 7); let l := (List.range 3).map fun y => x + y; l.sum + sLet n
@[noinline] def sIn : Nat → Nat | 0 => 0 | n + 1 => let l := (List.range 3).map fun y => (dbgTrace "x" fun _ => n * 7) + y; l.sum + sIn n
@[noinline] def wLet (n : Nat) : Nat := if _h : n = 0 then 0 else let x := (dbgTrace "x" fun _ => n * 7); let l := (List.range 3).map fun y => x + y; l.sum + wLet (n / 2)
termination_by n
@[noinline] def wIn (n : Nat) : Nat := if _h : n = 0 then 0 else let l := (List.range 3).map fun y => (dbgTrace "x" fun _ => n * 7) + y; l.sum + wIn (n / 2)
termination_by n
@[noinline] def pLet (n : Nat) : Option Nat := if n = 0 then some 0 else let x := (dbgTrace "x" fun _ => n * 7); let l := (List.range 3).map fun y => x + y; if l.sum > 999 then none else pLet (n / 2)
partial_fixpoint
@[noinline] def pIn (n : Nat) : Option Nat := if n = 0 then some 0 else let l := (List.range 3).map fun y => (dbgTrace "x" fun _ => n * 7) + y; if l.sum > 999 then none else pIn (n / 2)
partial_fixpoint
def main : IO Unit := do
  IO.println s!"sLet {sLet 3}"
  IO.println s!"sIn {sIn 3}"
  IO.println s!"wLet {wLet 3}"
  IO.println s!"wIn {wIn 3}"
  IO.println s!"pLet {pLet 3}"
  IO.println s!"pIn {pIn 3}"
