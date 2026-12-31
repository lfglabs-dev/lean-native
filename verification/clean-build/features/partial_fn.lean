partial def collatz (n : Nat) (steps : Nat) : Nat :=
  if n ≤ 1 then steps else collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) (steps + 1)
mutual
partial def ping (n : Nat) : String := if n = 0 then "ping" else pong (n - 1)
partial def pong (n : Nat) : String := if n = 0 then "pong" else ping (n - 1)
end
partial def loop (n : Nat) : IO Unit := do if n < 3 then IO.println s!"{n}"; loop (n + 1)
def main : IO Unit := do IO.println s!"{collatz 27 0} {ping 5}"; loop 0
