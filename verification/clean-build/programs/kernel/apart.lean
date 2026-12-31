@[noinline] def h (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 3 + i.toUInt64) 1
@[noinline] def callh (n : UInt64) : UInt64 := h n
@[noinline] partial def spin (n : Nat) : Nat := if n % 2 == 5 then n else spin (n + 2)
@[noinline] def noisy (n : Nat) : Nat := dbgTrace "noisy" fun _ => n + 1

def main (args : List String) : IO Unit := do
  if args.length > 100 then IO.println s!"{spin 5}"
  for s in args do IO.println s!"{callh (s.toNat?.getD 0).toUInt64 + (noisy 5).toUInt64}"
