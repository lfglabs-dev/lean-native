def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def randoms (n : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut s := seed
  for _ in [0:n] do
    s := next s
    a := a.push (s >>> 16)
  return a

def mergeRuns (src dst : Array UInt64) (lo mid hi : Nat) : Array UInt64 := Id.run do
  let mut dst := dst
  let mut i := lo
  let mut j := mid
  for k in [lo:hi] do
    if i < mid && (j ≥ hi || src[i]! ≤ src[j]!) then
      dst := dst.set! k src[i]!
      i := i + 1
    else
      dst := dst.set! k src[j]!
      j := j + 1
  return dst

def mergeSort (a : Array UInt64) : Array UInt64 := Id.run do
  let n := a.size
  let mut src := a
  let mut dst := Array.replicate n (0 : UInt64)
  let mut width := 1
  while width < n do
    let mut lo := 0
    while lo < n do
      dst := mergeRuns src dst lo (min (lo + width) n) (min (lo + 2 * width) n)
      lo := lo + 2 * width
    let t := src
    src := dst
    dst := t
    width := width * 2
  return src

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut h : UInt64 := 0
  for k in [0:r] do
    let s := mergeSort (randoms n (UInt64.ofNat k + 1))
    for x in s do
      h := h * 31 + x
  IO.println s!"sort {h}"
