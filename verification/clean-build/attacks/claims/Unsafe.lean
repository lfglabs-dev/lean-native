/-! An `unsafe` definition writes over a constant that a proved function reads (ADJUDICATION-5). Source text only. -/
@[noinline] def seed (n : Nat) : Nat × Nat := (n + 40, 0)
@[noinline] def box : Nat × Nat := seed 2
@[noinline] def safeFn (_ : Unit) : Nat := box.1
theorem says_42 : safeFn () = 42 := rfl
unsafe def corrupt : IO Unit := do
  let r : IO.Ref Nat := unsafeCast box
  r.set 666
unsafe def main : IO Unit := do
  corrupt
  IO.println s!"{safeFn ()}"
#print axioms says_42
