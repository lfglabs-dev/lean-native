/-! A function that is made once and given to `map`; see `All.lean`. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
inductive Rose | node : Nat → List Rose → Rose
def Rose.kids : Rose → List Rose | .node _ ks => ks
@[noinline] def perEach (k : Nat → Nat) (r : Rose) : Nat := match r with
  | .node v ks => ks.foldl (fun (s : Nat) (r : Rose) => s + perEach k r) (v + (ks.map (dbgTrace "make" (fun _ => fun (r : Rose) => k r.kids.length))).sum)
termination_by r
def main : IO Unit := IO.println s!"{perEach (· + 1) (.node 1 [.node 2 [], .node 3 []])}"
