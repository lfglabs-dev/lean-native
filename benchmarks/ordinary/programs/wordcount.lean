import Std.Data.HashMap

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def makeText (n : Nat) : String := Id.run do
  let mut words : Array String := Array.emptyWithCapacity n
  let mut s : UInt64 := 42
  for _ in [0:n] do
    s := next s
    words := words.push ("w" ++ toString ((s >>> 33).toNat % 5000))
  return " ".intercalate words.toList

def count (text : String) : Std.HashMap String Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for w in text.splitOn " " do
    if !w.isEmpty then
      m := m.insert w (m.getD w 0 + 1)
  return m

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let text := makeText n
  let mut total := 0
  for _ in [0:r] do
    let m := count text
    let (score, best) := m.fold (fun (a, b) w c => (a + c * w.length, max b c)) (0, 0)
    total := total + score + best + m.size
  IO.println s!"wordcount {total}"
