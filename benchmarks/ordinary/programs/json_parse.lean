inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | arr (items : Array Json)
  | obj (fields : Array (String × Json))
  deriving Inhabited

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def skipWs (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < b.size && (b[i]! == 32 || b[i]! == 10) do
    i := i + 1
  return i

def parseStr (b : ByteArray) (i : Nat) : String × Nat := Id.run do
  let mut i := i + 1
  let mut s := ""
  while i < b.size && b[i]! != 34 do
    s := s.push (Char.ofNat b[i]!.toNat)
    i := i + 1
  return (s, i + 1)

def parseNum (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut i := i
  let mut v := 0
  while i < b.size && isDigit b[i]! do
    v := v * 10 + (b[i]!.toNat - 48)
    i := i + 1
  return (v, i)

mutual
def parseValue (b : ByteArray) : Nat → Nat → Json × Nat
  | 0, i => (.null, i)
  | fuel+1, i =>
    let i := skipWs b i
    if i ≥ b.size then (.null, i) else
    let c := b[i]!
    if c == 34 then
      let (s, j) := parseStr b i
      (.str s, j)
    else if c == 91 then parseArr b fuel (i+1) #[]
    else if c == 123 then parseObj b fuel (i+1) #[]
    else if c == 116 then (.bool true, i+4)
    else if c == 102 then (.bool false, i+5)
    else if c == 110 then (.null, i+4)
    else
      let (v, j) := parseNum b i
      (.num v, j)

def parseArr (b : ByteArray) : Nat → Nat → Array Json → Json × Nat
  | 0, i, acc => (.arr acc, i)
  | fuel+1, i, acc =>
    let i := skipWs b i
    if i ≥ b.size then (.arr acc, i)
    else if b[i]! == 93 then (.arr acc, i+1)
    else if b[i]! == 44 then parseArr b fuel (i+1) acc
    else
      let (v, j) := parseValue b fuel i
      parseArr b fuel j (acc.push v)

def parseObj (b : ByteArray) : Nat → Nat → Array (String × Json) → Json × Nat
  | 0, i, acc => (.obj acc, i)
  | fuel+1, i, acc =>
    let i := skipWs b i
    if i ≥ b.size then (.obj acc, i)
    else if b[i]! == 125 then (.obj acc, i+1)
    else if b[i]! == 44 then parseObj b fuel (i+1) acc
    else
      let (k, j) := parseStr b i
      let j := skipWs b j
      let (v, j) := parseValue b fuel (j+1)
      parseObj b fuel j (acc.push (k, v))
end

def total : Nat → Json → Nat
  | 0, _ => 0
  | _+1, .null => 1
  | _+1, .bool b => if b then 3 else 2
  | _+1, .num n => n
  | _+1, .str s => s.length
  | d+1, .arr xs => xs.foldl (fun a x => a + total d x) 0
  | d+1, .obj fs => fs.foldl (fun a (k, v) => a + k.length + total d v) 0

def makeDoc (n : Nat) : String := Id.run do
  let mut s := "["
  for i in [0:n] do
    if i > 0 then s := s ++ ","
    s := s ++ "{\"id\": " ++ toString i ++ ", \"name\": \"item" ++ toString (i % 97)
      ++ "\", \"tags\": [1, 22, 333], \"ok\": " ++ (if i % 3 == 0 then "true" else "false") ++ "}"
  return s ++ "]"

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let bytes := (makeDoc n).toUTF8
  let mut sum := 0
  for _ in [0:r] do
    let (j, _) := parseValue bytes (bytes.size + 1) 0
    sum := sum + total 8 j
  IO.println s!"json {bytes.size} {sum}"
