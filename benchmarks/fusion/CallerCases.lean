import Init

@[noinline] def reserve (n : Nat) : Array Nat := Array.emptyWithCapacity n
@[noinline] def product (a b : Nat) : Nat := a * b
@[noinline] def squared (a : Nat) : Nat := a * a
@[noinline] def appendOne (xs : Array Nat) (x : Nat) := xs.push x
@[noinline] def extendView (xs : @& Array Nat) (x : @& Nat) := xs.push x
@[noinline] def viewList (xs : @& Array Nat) := xs.toList
@[noinline] def asList (xs : Array Nat) := xs.toList
