module
import Veils
@[noinline] public def caller (x : UInt8) : String := veiled x ++ "!"
public def main (args : List String) : IO Unit := IO.println (caller args.length.toUInt8)
