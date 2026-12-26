def values (n : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push ((i * 7919 + 13) % 1000)
  return a

def prefixSums (a : Array Nat) : Array Nat := Id.run do
  let mut p := Array.emptyWithCapacity (a.size + 1)
  p := p.push 0
  let mut s := 0
  for x in a do
    s := s + x
    p := p.push s
  return p

def queries (p : Array Nat) (n salt : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [0:n] do
    let lo := (i * 31 + salt) % (n + 1)
    let hi := (lo + i % 1000) % (n + 1)
    if lo ≤ hi then
      total := total + (p[hi]! - p[lo]!)
  return total

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let a := values n
  let mut total := 0
  for k in [0:r] do
    let p := prefixSums a
    total := total + queries p n k + p[n]!
  IO.println s!"prefix {total}"
