inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def Vec.toList : Vec α n → List α | .nil => [] | .cons a v => a :: v.toList
def Vec.head : Vec α (n + 1) → α | .cons a _ => a
mutual
inductive Tm | var (n : Nat) | app (f : Tm) (a : Args)
inductive Args | nil | cons (t : Tm) (as : Args)
end
mutual
def Tm.size : Tm → Nat | .var _ => 1 | .app f a => f.size + a.size
def Args.size : Args → Nat | .nil => 0 | .cons t a => t.size + a.size
end
structure Point (α : Type) where
  x : α
  y : α := x
  deriving Repr, BEq, Ord, Hashable, DecidableEq, Inhabited
structure Point3 (α : Type) extends Point α where
  z : α
  deriving Repr
structure Mixed where
  a : UInt8
  b : UInt64
  c : Float
  d : Nat
  e : Bool
  deriving Repr
class Shape (α : Type) where
  area : α → Nat
  name : String := "shape"
  describe (a : α) : String := s!"{name} {area a}"
class Solid (α : Type) extends Shape α, Inhabited α where
  volume : α → Nat
instance : Shape (Point Nat) where area p := p.x * p.y
instance : Solid Nat where area n := n; default := 6; volume n := n * n
inductive Color | red | green | blue deriving Repr, DecidableEq, Ord, Inhabited, Hashable
inductive Tree | leaf | node (l : Tree) (k : Nat) (r : Tree) deriving Repr, BEq, Hashable, Ord, Inhabited, DecidableEq
structure Wrap where val : Nat
inductive Ev : Nat → Prop | zero : Ev 0 | step : Ev n → Ev (n + 2)
def half (n : Nat) (_ : Ev n) : Nat := n / 2
def main : IO Unit := do
  let v := Vec.cons 1 (.cons 2 .nil)
  let p : Point Nat := { x := 3 }
  let q : Point3 Nat := { p with z := 4 }
  let m : Mixed := { a := 1, b := 2, c := 0.5, d := 3, e := true }
  IO.println s!"{v.toList} {v.head} {(Tm.app (.var 1) (.cons (.var 2) .nil)).size} {repr p} {repr q} {repr m} {p == p} {compare p p == .eq}"
  IO.println s!"{Shape.describe p} {Shape.describe (5 : Nat)} {Solid.volume (default : Nat)} {repr Color.blue} {if Color.red = .green then 1 else 2} {compare Color.red .blue == .lt}"
  IO.println s!"{repr (Tree.node .leaf 1 .leaf)} {Tree.leaf == .leaf} {if Tree.leaf = .node .leaf 1 .leaf then 1 else 0} {(Wrap.mk 3).val} {half 4 (.step (.step .zero))}"
