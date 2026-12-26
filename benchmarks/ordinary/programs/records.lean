structure Account where
  id : Nat
  balance : UInt64
  visits : UInt32
  active : Bool
  deriving Inhabited

def make (n : Nat) : Array Account := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push { id := i, balance := UInt64.ofNat (i * 37 % 1000), visits := 0, active := i % 5 != 0 }
  return a

def day (accounts : Array Account) (d : Nat) : Array Account := Id.run do
  let mut a := accounts
  for i in [0:a.size] do
    let x := a[i]!
    if x.active then
      a := a.set! i { x with balance := x.balance + UInt64.ofNat ((x.id + d) % 17), visits := x.visits + 1,
                             active := (x.balance + UInt64.ofNat d) % 101 != 0 }
    else if (x.id + d) % 13 == 0 then
      a := a.set! i { x with active := true }
  return a

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut a := make n
  for d in [0:r] do
    a := day a d
  let total := a.foldl (fun s x => s + x.balance + x.visits.toUInt64 + (if x.active then 1 else 0)) 0
  IO.println s!"records {total}"
