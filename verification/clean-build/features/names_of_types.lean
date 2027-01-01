-- types with the names that the compiler has for the ways to store a value
inductive obj | one (n : Nat) | two (n m : Nat)
inductive tobj | red | green
inductive tagged | none | some (n : UInt64)
structure float where
  n : Nat
  b : UInt8
structure void where
  x : Float
def obj.sum : obj → Nat | .one n => n | .two n m => n + m
def tobj.next : tobj → tobj | .red => .green | .green => .red
def tobj.text : tobj → String | .red => "red" | .green => "green"
def tagged.get : tagged → UInt64 | .none => 0 | .some n => n
@[noinline] def mk (n : Nat) : float := { n, b := 7 }
@[noinline] def half (v : void) : void := ⟨v.x / 2⟩
def main : IO Unit := do
  IO.println s!"{(obj.two 3 4).sum} {(obj.one 3).sum} {tobj.red.next.text} {(tagged.some 5).get} {(mk 3).b} {(half ⟨3.0⟩).x}"
