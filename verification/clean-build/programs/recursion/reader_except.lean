def run (fuel : Nat) (xs : List Nat) : ExceptT String (StateM Nat) Nat := do
  if _h : fuel = 0 then throw "fuel" else
  match xs with
  | [] => return ← get
  | x :: xs => set ((← get) + x); run (fuel - 1) xs
termination_by fuel
def main : IO Unit := IO.println (match ((run 9 [1, 2, 3]).run.run 0).1 with | .ok n => s!"{n}" | .error e => e)
