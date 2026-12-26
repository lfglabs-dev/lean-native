def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def makeGraph (n : Nat) : Array (Array Nat) := Id.run do
  let mut g : Array (Array Nat) := Array.replicate n #[]
  let mut s : UInt64 := 17
  for i in [0:3*n] do
    s := next s
    let a := i % n
    let b := (s >>> 33).toNat % n
    g := g.modify a (·.push b)
    g := g.modify b (·.push a)
  return g

def bfs (g : Array (Array Nat)) (start : Nat) : Nat := Id.run do
  let n := g.size
  if n == 0 then return 0
  let mut dist : Array (Option Nat) := Array.replicate n none
  let mut queue : Array Nat := #[start]
  dist := dist.set! start (some 0)
  let mut head := 0
  let mut total := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    let du := dist[u]!.getD 0
    total := total + du
    for v in g[u]! do
      if dist[v]!.isNone then
        dist := dist.set! v (some (du + 1))
        queue := queue.push v
  return total + queue.size

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let g := makeGraph n
  let mut total := 0
  for k in [0:r] do
    total := total + bfs g ((k * 101) % (n + (if n == 0 then 1 else 0)))
  IO.println s!"bfs {total}"
