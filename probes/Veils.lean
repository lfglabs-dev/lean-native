module
public inductive T | a | b | c
@[inline] private unsafe def impl (x : UInt8) : String :=
  match (unsafeCast (x + 200) : T) with | .a => "one" | .b => "two" | .c => "three"
@[implemented_by impl] public def veiled (_ : UInt8) : String := ""
