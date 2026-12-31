/-! A type without fields, a structure, a recursive function: what Lean makes for them is forged. -/
inductive Color | red | green | blue
structure P where
  a : List Nat
  b : Nat
structure Q where
  f : @& List Nat → Nat
@[noinline] def idx (c : Color) : Nat := c.ctorIdx
@[noinline] def g (n : Nat) : Nat := n + 1
@[noinline] def rd (p : P) : Nat := p.a.length + p.b
@[noinline] def s (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => s xs n + 2
@[noinline] def call (q : Q) (xs : List Nat) : Nat := q.f xs
/-- Without a remark its argument is owned. -/
@[noinline] def keep (xs : List Nat) : List Nat := 0 :: xs
def main : IO Unit := IO.println s!"{g 1} {idx .blue} {rd ⟨[1], 2⟩} {s [1] 3} {call ⟨List.length⟩ [1, 2]} {keep [1]}"
