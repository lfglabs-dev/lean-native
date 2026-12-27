def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def word (len : Nat) (seed : UInt64) : Array Char := Id.run do
  let mut a := Array.emptyWithCapacity len
  let mut s := seed
  for _ in [0:len] do
    s := next s
    a := a.push (Char.ofNat (97 + (s >>> 33).toNat % 6))
  return a

def editDistance (a b : Array Char) : Nat := Id.run do
  let mut prev := Array.range (b.size + 1)
  let mut cur := Array.replicate (b.size + 1) 0
  for i in [0:a.size] do
    cur := cur.set! 0 (i + 1)
    for j in [0:b.size] do
      let cost := if a[i]! == b[j]! then 0 else 1
      cur := cur.set! (j+1) (min (min (cur[j]! + 1) (prev[j+1]! + 1)) (prev[j]! + cost))
    let t := prev
    prev := cur
    cur := t
  return prev[b.size]!

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "100").toNat!
  let r := (args.getD 1 "1").toNat!
  let words := (Array.range (n + 1)).map fun i => word (40 + i % 25) (UInt64.ofNat i + 1)
  let mut total := 0
  for _ in [0:r] do
    for i in [0:n] do
      total := total + editDistance words[i]! words[i+1]!
  IO.println s!"edit {total}"
