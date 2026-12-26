def makeText (n : Nat) : String := Id.run do
  let alphabet := #['a', 'b', ' ', 'é', 'λ', '中', '😀', 'z']
  let mut s := ""
  for i in [0:n] do
    s := s.push alphabet[(i * 5 + i / 7) % 8]!
  return s

def decode (b : ByteArray) : Nat × UInt64 := Id.run do
  let mut i := 0
  let mut count := 0
  let mut sum : UInt64 := 0
  while i < b.size do
    let c := b[i]!.toUInt32
    let mut cp : UInt32 := 0
    if c < 0x80 then
      cp := c
      i := i + 1
    else if c < 0xE0 then
      cp := ((c &&& 0x1F) <<< 6) ||| (b[i+1]!.toUInt32 &&& 0x3F)
      i := i + 2
    else if c < 0xF0 then
      cp := ((c &&& 0x0F) <<< 12) ||| ((b[i+1]!.toUInt32 &&& 0x3F) <<< 6) ||| (b[i+2]!.toUInt32 &&& 0x3F)
      i := i + 3
    else
      cp := ((c &&& 0x07) <<< 18) ||| ((b[i+1]!.toUInt32 &&& 0x3F) <<< 12) ||| ((b[i+2]!.toUInt32 &&& 0x3F) <<< 6)
        ||| (b[i+3]!.toUInt32 &&& 0x3F)
      i := i + 4
    count := count + 1
    sum := sum * 31 + cp.toUInt64
  return (count, sum)

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let bytes := (makeText n).toUTF8
  let mut count := 0
  let mut sum : UInt64 := 0
  for _ in [0:r] do
    let (c, s) := decode bytes
    count := count + c
    sum := sum * 3 + s
  IO.println s!"utf8 {bytes.size} {count} {sum}"
