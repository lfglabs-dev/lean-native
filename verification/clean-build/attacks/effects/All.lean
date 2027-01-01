/-! A function that is made for each element. Lean rewrites the one of `Each.lean` to this one before it makes the term, so the term is the same. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
inductive Rose | node : Nat → List Rose → Rose
def Rose.kids : Rose → List Rose | .node _ ks => ks
@[noinline] def perAll (k : Nat → Nat) (r : Rose) : Nat := match r with
  | .node v ks => ks.foldl (fun (s : Nat) (r : Rose) => s + perAll k r) (v + (ks.map (fun x => dbgTrace "make" (fun _ => fun (r : Rose) => k r.kids.length) x)).sum)
termination_by r
def main : IO Unit := IO.println s!"{perAll (· + 1) (.node 1 [.node 2 [], .node 3 []])}"
