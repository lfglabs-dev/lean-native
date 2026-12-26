structure Order where
  customer : Nat
  amount : Nat
  shipped : Bool

def orders (n : Nat) (salt : Nat) : List Order :=
  (List.range n).map fun i =>
    { customer := (i * 31 + salt) % 100, amount := (i * 7919 + salt) % 5000, shipped := (i + salt) % 4 != 0 }

def report (os : List Order) : Nat :=
  let shipped := os.filter (·.shipped)
  let large := shipped.filter (·.amount > 2500)
  let revenue := (shipped.map (·.amount)).foldl (· + ·) 0
  let vip := (large.map (·.customer)).foldl (fun a c => a + c + 1) 0
  let pending := (os.filter (!·.shipped)).length
  let top := large.reverse.take 10 |>.foldl (fun a o => a * 3 + o.amount) 0
  revenue + vip + pending + top

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for k in [0:r] do
    total := total + report (orders n k)
  IO.println s!"orders {total}"
