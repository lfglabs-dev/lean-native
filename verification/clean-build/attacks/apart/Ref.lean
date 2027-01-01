/-! The projection alone. `Forge.lean` also makes an `Expr.proj` of it. -/
def out (r : ST.Ref IO.RealWorld Nat) := r.ref
def main : IO Unit := do let r ← IO.mkRef 1; let _ := out r; IO.println "1"
