def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def popcount (x : UInt64) : UInt64 := Id.run do
  let mut x := x
  let mut c : UInt64 := 0
  while x != 0 do
    x := x &&& (x - 1)
    c := c + 1
  return c

def trailingZeros (x : UInt64) : UInt64 := Id.run do
  if x == 0 then return 64
  let mut x := x
  let mut c : UInt64 := 0
  while x &&& 1 == 0 do
    x := x >>> 1
    c := c + 1
  return c

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut ones : UInt64 := 0
  let mut zeros : UInt64 := 0
  for k in [0:r] do
    let mut s := UInt64.ofNat k + 9
    for _ in [0:n] do
      s := next s
      ones := ones + popcount s
      zeros := zeros + trailingZeros s
  IO.println s!"bits {ones} {zeros}"
