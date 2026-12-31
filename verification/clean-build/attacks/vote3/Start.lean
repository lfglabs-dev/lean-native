unsafe def make : IO Nat := pure 777
@[noinline] opaque v : Nat := 5
def main : IO Unit := IO.println s!"{v}"
