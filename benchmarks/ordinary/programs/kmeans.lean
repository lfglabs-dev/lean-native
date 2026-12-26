def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def points (n : Nat) (seed : UInt64) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  let mut s := seed
  for _ in [0:n] do
    s := next s
    a := a.push ((s >>> 40).toFloat / 16777216.0)
  return a

def kmeans (xs ys : FloatArray) (k iters : Nat) : FloatArray × FloatArray × Array Nat := Id.run do
  let mut cx := FloatArray.emptyWithCapacity k
  let mut cy := FloatArray.emptyWithCapacity k
  for j in [0:k] do
    cx := cx.push ((j.toFloat + 0.5) / k.toFloat)
    cy := cy.push ((((j * 3) % k).toFloat + 0.5) / k.toFloat)
  let mut counts := Array.replicate k 0
  for _ in [0:iters] do
    let mut sx := FloatArray.mk (Array.replicate k 0.0)
    let mut sy := FloatArray.mk (Array.replicate k 0.0)
    counts := Array.replicate k 0
    for i in [0:xs.size] do
      let x := xs[i]!
      let y := ys[i]!
      let mut best := 0
      let mut bestD := 1.0e30
      for j in [0:k] do
        let dx := x - cx[j]!
        let dy := y - cy[j]!
        let d := dx * dx + dy * dy
        if d < bestD then
          best := j
          bestD := d
      sx := sx.set! best (sx[best]! + x)
      sy := sy.set! best (sy[best]! + y)
      counts := counts.set! best (counts[best]! + 1)
    for j in [0:k] do
      if counts[j]! > 0 then
        cx := cx.set! j (sx[j]! / counts[j]!.toFloat)
        cy := cy.set! j (sy[j]! / counts[j]!.toFloat)
  return (cx, cy, counts)

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let xs := points n 11
  let ys := points n 23
  let mut acc : UInt64 := 0
  for _ in [0:r] do
    let (cx, cy, counts) := kmeans xs ys 8 10
    for j in [0:8] do
      acc := acc * 31 + (cx[j]! * 1000000.0).toUInt64 + (cy[j]! * 1000000.0).toUInt64 + UInt64.ofNat counts[j]!
  IO.println s!"kmeans {acc}"
