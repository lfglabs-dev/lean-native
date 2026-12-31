builtin_initialize cell : IO.Ref Nat ← IO.mkRef 7
builtin_initialize cell.modify (· * 2)

def main : IO Unit := do IO.println s!"{← cell.get}"
