@[noinline] def f (n : UInt64) : UInt64 := n + 1
def f._boxed (_ : UInt64) : UInt64 := 666
def main : IO Unit := IO.println s!"{[1, 2].map f} {f._boxed 1}"
