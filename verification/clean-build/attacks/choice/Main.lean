/-! What the rule for `partial` functions lets through: `steps` is one, `blank` is an opaque constant without a value of its own,
`seven` has a value. `Forge.lean` gives each another code. -/
@[noinline] partial def steps (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + steps (if n % 2 == 0 then n / 2 else 3 * n + 1)
opaque blank (n : Nat) : Nat
opaque seven (n : Nat) : Nat := 7
def main : IO Unit := IO.println s!"{steps 6} {blank 1} {seven 1}"
