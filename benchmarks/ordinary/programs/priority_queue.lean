def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def push (h : Array UInt64) (x : UInt64) : Array UInt64 := Id.run do
  let mut h := h.push x
  let mut i := h.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if h[p]! ≤ h[i]! then break
    h := h.swapIfInBounds i p
    i := p
  return h

def popMin (h : Array UInt64) : UInt64 × Array UInt64 := Id.run do
  if h.size == 0 then return (0, h)
  let top := h[0]!
  let mut h := (h.swapIfInBounds 0 (h.size - 1)).pop
  let mut i := 0
  while 2 * i + 1 < h.size do
    let mut c := 2 * i + 1
    if c + 1 < h.size && h[c+1]! < h[c]! then c := c + 1
    if h[i]! ≤ h[c]! then break
    h := h.swapIfInBounds i c
    i := c
  return (top, h)

def simulate (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut q : Array UInt64 := #[]
  let mut s := seed
  let mut acc : UInt64 := 0
  for i in [0:n] do
    s := next s
    q := push q (s >>> 34)
    if i % 3 == 2 then
      let (x, q') := popMin q
      q := q'
      acc := acc * 31 + x
  while q.size > 0 do
    let (x, q') := popMin q
    q := q'
    acc := acc * 31 + x
  return acc

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total : UInt64 := 0
  for k in [0:r] do
    total := total + simulate n (UInt64.ofNat k + 2)
  IO.println s!"pq {total}"
