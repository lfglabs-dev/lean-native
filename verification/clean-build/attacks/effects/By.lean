/-! An action behind `implemented_by`, where the kernel sees a value. -/
unsafe def loudIO (n _m : Nat) : Nat := match unsafeIO (do IO.println "by"; return n) with | .ok n => n | .error _ => n
unsafe def loudBaseIO (n : Nat) : Nat := unsafeBaseIO do let _ ← (IO.println "base").toBaseIO; return n
@[implemented_by loudIO] def keep (n _m : Nat) : Nat := n
@[implemented_by loudBaseIO] def keepBase (n : Nat) : Nat := n
def main : IO Unit := IO.println s!"{keep 2 3} {keepBase 2}"
