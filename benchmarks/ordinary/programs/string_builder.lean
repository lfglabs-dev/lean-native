def build (n : Nat) (salt : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do
    s := s ++ "item " ++ toString ((i * 7 + salt) % 100003) ++ ", "
    if i % 16 == 15 then s := s.push '\n'
  return s

def checksum (s : String) : UInt64 := Id.run do
  let mut h : UInt64 := 1469598103934665603
  for b in s.toUTF8 do
    h := (h ^^^ b.toUInt64) * 1099511628211
  return h

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut len := 0
  let mut h : UInt64 := 0
  for i in [0:r] do
    let s := build n i
    len := len + s.utf8ByteSize
    h := h + checksum s
  IO.println s!"strings {len} {h}"
