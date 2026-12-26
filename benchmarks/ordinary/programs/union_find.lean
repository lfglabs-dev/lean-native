def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

structure DSU where
  parent : Array Nat
  rank : Array Nat
  components : Nat

def DSU.new (n : Nat) : DSU := { parent := Array.range n, rank := Array.replicate n 0, components := n }

def find (parent : Array Nat) (x : Nat) : Array Nat × Nat := Id.run do
  let mut p := parent
  let mut x := x
  while p[x]! != x do
    p := p.set! x p[p[x]!]!
    x := p[x]!
  return (p, x)

def DSU.union (d : DSU) (a b : Nat) : DSU :=
  let (p, ra) := find d.parent a
  let (p, rb) := find p b
  if ra == rb then { d with parent := p }
  else
    let ka := d.rank[ra]!
    let kb := d.rank[rb]!
    if ka < kb then { d with parent := p.set! ra rb, components := d.components - 1 }
    else if kb < ka then { d with parent := p.set! rb ra, components := d.components - 1 }
    else { parent := p.set! rb ra, rank := d.rank.set! ra (ka+1), components := d.components - 1 }

def run (n : Nat) (seed : UInt64) : Nat := Id.run do
  let mut d := DSU.new n
  let mut s := seed
  let mut mid := 0
  for i in [0:n] do
    s := next s
    let a := (s >>> 33).toNat % n
    s := next s
    let b := (s >>> 33).toNat % n
    d := d.union a b
    if i == n / 2 then mid := d.components
  return d.components * 1000 + mid + d.rank.foldl max 0

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for k in [0:r] do
    total := total + run n (UInt64.ofNat k + 5)
  IO.println s!"unionfind {total}"
