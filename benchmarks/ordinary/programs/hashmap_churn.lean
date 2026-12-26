import Std.Data.HashMap

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def churn (n : Nat) (seed : UInt64) : Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut s := seed
  let mut hits := 0
  let keys := n / 4 + 1
  for i in [0:n] do
    s := next s
    let k := (s >>> 33).toNat % keys
    let op := (s >>> 20).toNat % 4
    if op == 0 then
      m := m.erase k
    else if op == 1 then
      match m[k]? with
      | some v => hits := hits + v % 1000
      | none => hits := hits + 1
    else
      m := m.insert k i
  return hits + m.size + m.fold (fun a k v => a + k + v) 0

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for i in [0:r] do
    total := total + churn n (UInt64.ofNat i + 7)
  IO.println s!"hashmap {total}"
