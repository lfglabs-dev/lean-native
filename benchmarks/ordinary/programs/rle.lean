def makeData (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  let mut i := 0
  let mut v : UInt8 := 1
  while a.size < n do
    for _ in [0:(i * 7) % 23 + 1] do
      if a.size < n then a := a.push v
    i := i + 1
    v := v + 3
  return a

def encode (d : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut i := 0
  while i < d.size do
    let v := d[i]!
    let mut run := 1
    while i + run < d.size && run < 255 && d[i + run]! == v do
      run := run + 1
    out := (out.push run.toUInt8).push v
    i := i + run
  return out

def decode (e : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for p in [0:e.size/2] do
    let v := e[2*p+1]!
    for _ in [0:e[2*p]!.toNat] do
      out := out.push v
  return out

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let data := makeData n
  let mut total := 0
  let mut h : UInt64 := 0
  for _ in [0:r] do
    let e := encode data
    let d := decode e
    total := total + e.size + d.size
    for b in d do
      h := h * 31 + b.toUInt64
  IO.println s!"rle {total} {h}"
