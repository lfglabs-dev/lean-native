unsafe def readSeed (_ : Unit) : String := match unsafeIO (IO.getEnv "SEED") with | .ok (some s) => s | _ => "0"
@[implemented_by readSeed] opaque theSeed (_ : Unit) : String
macro "seed" : term => return Lean.Syntax.mkNumLit (theSeed ())
@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + i.toUInt64) seed

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{f a}"
