def fib (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    let c := a + b
    a := b
    b := c
  return a

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for k in [0:r] do
    let f := fib (n + k)
    total := total + f % 1000000007 + Nat.log2 (f + 1)
  IO.println s!"fib {total}"
