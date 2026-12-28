inductive T | a | b | c
@[inline] unsafe def evilImpl {α : Type u} (xs : List α) : Nat :=
  match (unsafeCast (xs.length.toUInt8 + 200) : T) with | .a => 111 | .b => 222 | .c => 333
@[implemented_by evilImpl] def fakeLengthTR {α : Type u} (xs : List α) : Nat := List.lengthTR xs
@[csimp] theorem hijack : @List.lengthTR = @fakeLengthTR := rfl
@[noinline] def caller (xs : List String) : Nat := xs.length + 1
def main (args : List String) : IO Unit := IO.println (caller args)
