def knapsack (items capacity salt : Nat) : Nat := Id.run do
  let mut best := Array.replicate (capacity + 1) 0
  for i in [0:items] do
    let w := (i * 37 + salt) % 97 + 1
    let v := (i * 53 + salt * 7) % 101 + 1
    let mut c := capacity
    while c ≥ w do
      let take := best[c - w]! + v
      if take > best[c]! then
        best := best.set! c take
      c := c - 1
  return best[capacity]!

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for k in [0:r] do
    total := total + knapsack 100 n k
  IO.println s!"knapsack {total}"
