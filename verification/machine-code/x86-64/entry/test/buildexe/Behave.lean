/-! One function that `build-exe` gives an image, called in several ways: `behave MODE N SEED PATTERN REPEAT FIRST`. If `FIRST` is
not 0, the first call gets `FIRST` elements. The program writes the elements of every array it has, so two builds of it can be compared
byte by byte (`behaviour.py`). -/

def thirds (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- 0: random words. 1: multiples of 3. 2: no multiple of 3. 3: words next to 0, 2^31 and 2^32. -/
def element (pattern : Nat) (s : UInt64) : UInt32 :=
  let r := (s >>> 32).toUInt32
  match pattern with
  | 0 => r
  | 1 => r / 3 * 3
  | 2 => r / 3 * 3 - 2
  | _ => r % 4 * 0x40000000 + r / 4 % 8 - 4

def make (n : Nat) (seed : UInt64) (pattern : Nat) : Array UInt32 := Id.run do
  let mut xs := Array.emptyWithCapacity n
  let mut s := next (next seed)
  for _ in [0:n] do
    s := next s
    xs := xs.push (element pattern s)
  return xs

def show_ (xs : Array UInt32) : IO Unit := do
  let mut b := ByteArray.emptyWithCapacity (4 * xs.size + 8)
  for k in [0:8] do b := b.push (xs.size >>> (8 * k)).toUInt8
  for x in xs do
    b := (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8
  (← IO.getStdout).write b

/-- Made at the start of the program, and never freed. -/
def table : Array UInt32 := make 1003 5 0

unsafe def alone (what : String) (xs : Array UInt32) : IO Unit := do
  let e := isExclusiveUnsafe xs
  IO.println s!"{what} {e}"
  show_ xs

unsafe def main (args : List String) : IO Unit := do
  let mode := args.headD "own"
  let [n, seed, pattern, repeats, first] := (args.drop 1).map (·.toNat!) | throw (.userError "MODE N SEED PATTERN REPEAT FIRST")
  if first != 0 then show_ (thirds (_root_.make first 7 0))
  let make (k : Nat) := make n (seed + k).toUInt64 pattern
  match mode with
  | "own" =>
    -- the result is changed in place: it has to be an ordinary array
    let mut ys := thirds (make 0)
    show_ ys
    for k in [0:20] do ys := ys.push k.toUInt32
    ys := ys.set! 0 99
    show_ ys
    show_ (thirds ys)
  | "shared" =>
    let xs := make 0
    let ys := thirds xs
    let zs := thirds xs
    show_ ys; show_ zs; show_ xs
    let xs := xs.push 6
    show_ (thirds xs); show_ xs
  | "alone" =>
    -- after the call nobody else holds the input or the result
    let xs := make 0
    let ys := thirds xs
    -- an empty result is a constant of the program in stock's code and a new array with an image
    if ys.isEmpty then show_ ys else alone "result" ys
    alone "input" xs
  | "tasks" =>
    let xs := make 0
    let ts := (List.range 8).map fun k => Task.spawn fun _ => if k % 2 == 0 then thirds xs else thirds (make k)
    for t in ts do show_ t.get
    show_ xs
  | "table" => show_ (thirds table); show_ table
  | "again" =>
    let xs := make 0
    let mut total := 0
    for k in [0:repeats] do
      let ys := thirds xs
      total := total + ys.size + (ys.getD k 0).toNat
    IO.println total
  | "fresh" =>
    let mut total := 0
    for k in [0:repeats] do
      let ys := thirds (Array.replicate n k.toUInt32)
      total := total + ys.size
    IO.println total
  | "kept" =>
    -- as "fresh", but no argument is given back
    let mut total := 0
    let mut all := []
    for k in [0:repeats] do
      let xs := Array.replicate n k.toUInt32
      total := total + (thirds xs).size
      all := xs :: all
    IO.println (total + all.length)
  | _ => throw (.userError "mode")
