/-! The honest program from which `forge` makes false `.olean` files. -/
inductive Color | red | green | blue
structure Pt where
  x : Nat
  y : Nat
def Color.code : Color → Nat | .red => 1 | .green => 2 | .blue => 3
def euclid (a b : Nat) : Nat := if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
def count : List Nat → Nat | [] => 0 | _ :: xs => count xs + 1
@[noinline] def plain (n : Nat) : Nat := n + 1
@[noinline] def evil (_ : Nat) : Nat := 666
@[noinline] def norm (p : Pt) : Nat := p.x * 10 + p.y
@[noinline] def choose (c : Color) (a b : Nat) : Nat := match c with | .red => a | _ => b
theorem plain_one : plain 1 = 2 := rfl
theorem euclid_ok : euclid 48 36 = 12 := by simp [euclid]
opaque hidden (n : Nat) : Nat := n
def badIO : IO Nat := return 666
initialize log : IO.Ref (List Nat) ← IO.mkRef []
initialize step1 : Unit ← log.modify (1 :: ·)
initialize step2 : Unit ← log.modify (2 :: ·)
def main : IO Unit := do
  IO.println s!"{plain 1} {euclid 48 36} {count [1, 2, 3]} {norm ⟨1, 2⟩} {choose .red 7 8} {Color.blue.code} {hidden 5} {evil 0} {← log.get}"
