/-! One entry at least of each kind that `Claims.lean` reads. `Forge.lean` takes one kind away at a time. -/
inductive Shape | dot | box (side : Nat) | both (a b : Shape)
structure P where
  a : Nat
  b : Nat
class Size (α : Type) where
  size : α → Nat
  twice : α → Nat := fun x => size x + size x
@[inline] def area : Shape → Nat | .dot => 0 | .box n => n * n | .both a b => area a + area b
instance : Size Shape := { size := area }
instance : Size P where size p := p.a + p.b
@[specialize] def each (f : Nat → Nat) : List Nat → List Nat | [] => [] | x :: xs => f x :: each f xs
@[reducible] def Number := Nat
@[irreducible] def two : Number := (2 : Nat)
@[nospecialize] def app (f : Nat → Nat) (n : Nat) : Nat := f n
@[weak_specialize] def app2 (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[never_extract] def big : Nat := 2 ^ 70
@[noinline] def slow (n : Nat) : Nat := n + 1 - 1
@[noinline] def fast (n : Nat) : Nat := n
@[csimp] theorem slow_fast : @slow = @fast := by funext n; simp [slow, fast]
def main : IO Unit :=
  IO.println s!"{Size.twice (Shape.both (.box 3) .dot)} {Size.size (P.mk 1 2)} {each (· + 3) [1, 2]} {app (· + 1) 2} {app2 (· + 1) 2} {big} {slow 5} {two + (1 : Nat)}"
