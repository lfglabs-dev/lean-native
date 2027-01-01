def say (n : Nat) : IO Unit := do
  match n with
  | 0 => return
  | n + 1 => IO.println s!"{n}"; say n
def main : IO Unit := say 3
