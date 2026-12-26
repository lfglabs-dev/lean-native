import LeanNative.Tests.FuseLoopsTests

/-! Programs whose loops keep several variables print what stock Lean prints, with 0, 1, 2, 15, 16,
17 and 100 elements, also when they stop early, print, panic or share arrays. A loop that hands its
whole state to a function keeps the state as one object. -/
namespace LeanNative.Tests.SplitState

/-- The variables of these loops are kept apart; in `nine` the last two share an object. -/
def split : List String := ["minMax", "three", "eight", "stops", "returns", "nested", "prints",
  "fails", "loudBody", "loudStart", "arrays", "sharedArray", "bigNat", "structure'", "indexed",
  "bytes", "floats", "stepped", "natFold", "pattern", "filtered", "inState", "maybe", "nine"]
/-- These states stay one object. -/
def whole : List String := ["oneVar", "handedOver", "kept"]

def program : String := r##"structure Stats where
  count : Nat
  total : UInt64
  big : Bool
def minMax (a : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut lo := 1000
  let mut hi := 0
  for x in a do
    if x < lo then lo := x
    if x > hi then hi := x
  return (lo, hi)
def three (a : Array Nat) : Nat × Nat × Nat := Id.run do
  let mut p := 0
  let mut q := 1
  let mut r := 2
  for x in a do
    (p, q, r) := (q, r + x, p)
  return (p, q, r)
def eight (a : Array Nat) : Nat := Id.run do
  let mut (p, q, r, s) := (0, 1, 2, 3)
  let mut (t, u, v, w) := (4, 5, 6, 7)
  for x in a do
    p := p + x; q := q + p % 7; r := r + q % 5; s := s + r % 3
    t := t + s % 11; u := u + t % 13; v := v + u % 17; w := w + v % 19
  return p + 3 * q + 5 * r + 7 * s + 11 * t + 13 * u + 17 * v + 19 * w
def stops (a : Array Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x > 60 then break
    if x % 3 == 0 then continue
    n := n + 1
    s := s + x
  return (n, s)
def returns (a : Array Nat) : Nat := Id.run do
  let mut n := 0
  let mut s := 1
  for x in a do
    if s > 5000 then return n
    n := n + 1
    s := s * 2 + x
  return 1000 + n + s
def nested (a : Array Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut s := 0
  for x in a do
    for y in a do
      if y > x then break
      n := n + 1
      s := (s * 3 + y) % 1000003
  return (n, s)
def prints (a : Array Nat) : IO (Nat × Nat) := do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x % 5 == 0 then IO.println s!"at {n}: {s}"
    if x % 11 == 10 then IO.eprintln s!"err {x}"
    n := n + 1
    s := s + x
  return (n, s)
def fails (a : Array Nat) : IO Nat := do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x > 100 then throw <| IO.userError s!"stopped at {n} with {s}"
    n := n + 1
    s := s + x + a[x]!
  return n + s
def loudBody (a : Array Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut s := 0
  for x in a do
    n := dbgTrace s!"n{x}" fun _ => n + 1
    s := dbgTrace s!"s{n}" fun _ => s + x
  return (n, s)
def loudStart (a : Array Nat) : Nat × Nat := Id.run do
  let mut n := dbgTrace "start n" fun _ => a.size * 3
  let mut s := dbgTrace "start s" fun _ => a.size + 1
  for x in a do
    n := n + 1
    s := s + x
  return (n, s)
def arrays (a : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut p := #[]
  let mut q := #[7]
  for x in a do
    if x % 2 == 0 then p := (dbgTraceIfShared "p" p).push x
    else q := (dbgTraceIfShared "q" q).push (x + p.size)
  return (p, q)
def sharedArray (a : Array Nat) : Array Nat × Nat := Id.run do
  let mut b := a
  let mut n := 0
  for x in a do
    b := b.set! n (x + b[a.size - 1 - n]!)
    n := n + 1
  return (b, n + a.foldl (· + ·) 0)
def bigNat (a : Array Nat) : Nat × Nat := Id.run do
  let mut p := 1
  let mut q := 1
  for x in a do
    p := p * (x + 1)
    q := p + q * 3
  return (p, q)
def structure' (a : Array Nat) : Stats := Id.run do
  let mut s : Stats := ⟨0, 0, false⟩
  for x in a do
    s := { s with count := s.count + 1, total := s.total * 3 + x.toUInt64 }
    if s.total > 1000 then s := { s with big := true }
  return s
def indexed (a : Array Nat) : Nat × Nat := Id.run do
  let mut p := 0
  let mut q := 0
  for h : i in [0:a.size] do
    p := p + i * a[i]'(Membership.get_elem_helper h rfl)
    q := q + p % 7
  return (p, q)
def bytes (a : ByteArray) : UInt32 × UInt8 := Id.run do
  let mut h := 7
  let mut m := 0
  for b in a do
    h := h * 31 + b.toUInt32
    if b > m then m := b
  return (h, m)
def floats (a : FloatArray) : Float × Float := Id.run do
  let mut s := 0
  let mut m := 0
  for x in a do
    s := s + x
    m := m + x * x
  return (s, m)
def stepped (n : Nat) : Nat × Nat := Id.run do
  let mut p := 0
  let mut q := 0
  for i in [3:n:4] do
    p := p + i
    q := q * 2 + i % 3
  return (p, q)
def natFold (n : Nat) : Nat × Nat := n.fold (fun i _ (p, q) => (q, p + q + i)) (0, 1)
def pattern (a : Array Nat) : Nat × Nat := a.foldl (fun (p, q) x => (q + x, p + 1)) (0, 1)
def filtered (a : Array Nat) : Nat × Nat := Id.run do
  let mut p := 0
  let mut q := 0
  for x in a.filter (· % 3 != 1) do
    p := p + x
    q := q + p % 5
  return (p, q)
def inState (a : Array Nat) : StateM Nat (Nat × Nat) := do
  let mut p := 0
  let mut q := 0
  for x in a do
    modify (· + p % 3)
    p := p + x
    q := q + (← get)
  return (p, q)
def maybe (a : Array Nat) : Option (Nat × Nat) := do
  let mut p := 0
  let mut q := 0
  for x in a do
    guard (x < 90)
    p := p + x
    q := q + p % 7
  return (p, q)
def oneVar (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in a do s := s * 3 + x
  return s
@[noinline] def next (s : Nat × Nat) (x : Nat) : Nat × Nat := (s.2 + x, s.1)
def handedOver (a : Array Nat) : Nat × Nat := a.foldl (fun s x => next s x) (0, 1)
def kept (a : Array Nat) : Array (Nat × Nat) × Nat :=
  let r := a.foldl (fun (s : List (Nat × Nat) × Nat) x => if x % 2 == 0 then s else next2 s x) ([], 0)
  (r.1.toArray, r.2)
where @[noinline] next2 (s : List (Nat × Nat) × Nat) (x : Nat) := ((x, s.2) :: s.1, s.2 + 1)
def nine (a : Array Nat) : Nat := Id.run do
  let mut (p, q, r, s) := (0, 1, 2, 3)
  let mut (t, u, v, w) := (4, 5, 6, 7)
  let mut z := 8
  for x in a do
    p := p + x; q := q + p % 7; r := r + q % 5; s := s + r % 3
    t := t + s % 11; u := u + t % 13; v := v + u % 17; w := w + v % 19; z := z + w % 23
  return p + q + r + s + t + u + v + w + z
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [0, 1, 2, 15, 16, 17, 100] do
    let ns := (Array.range n).map (· * 7 + k)
    let st := structure' ns
    IO.println s!"{minMax (ns.map (·.toUInt64))} {three ns} {eight ns} {stops ns} {returns ns} {nested ns}"
    IO.println s!"{← prints ns} {loudBody ns} {loudStart ns} {arrays ns} {sharedArray ns} {bigNat ns}"
    try IO.println s!"{← fails ns}" catch e => IO.println s!"caught {e}"
    IO.println s!"{st.count} {st.total} {st.big} {indexed ns} {bytes ⟨ns.map (·.toUInt8)⟩} {floats ⟨ns.map (·.toFloat)⟩}"
    IO.println s!"{stepped n} {natFold n} {pattern ns} {filtered ns} {(inState ns).run 5} {maybe ns}"
    IO.println s!"{oneVar ns} {handedOver ns} {kept ns} {nine ns} {ns}"
"##

run_cmd FuseLoops.check [program] split whole

/-- The same over lists. `rows` writes into the elements of a list, `parts` moves its nodes. -/
def splitLists : List String := ["lStats", "lFold", "lEight", "lStops", "lReturns", "lNested",
  "lPrints", "lFails", "lBig", "parts", "rows", "sharedRows", "words", "lMaybe", "lState", "anyType"]
def wholeLists : List String := ["lOneVar", "lHanded"]

def listProgram : String := r##"def lStats (a : List UInt64) : UInt64 × UInt64 × UInt64 := Id.run do
  let mut n := 0
  let mut s := 0
  let mut h := 7
  for x in a do
    n := n + 1
    s := s + x
    h := h * 31 + (x ^^^ s)
  return (n, s, h)
def lFold (a : List Nat) : Nat × Nat := a.foldl (fun (p, q) x => (q + x, p + 1)) (0, 1)
def lEight (a : List Nat) : Nat := Id.run do
  let mut (p, q, r, s) := (0, 1, 2, 3)
  let mut (t, u, v, w) := (4, 5, 6, 7)
  for x in a do
    p := p + x; q := q + p % 7; r := r + q % 5; s := s + r % 3
    t := t + s % 11; u := u + t % 13; v := v + u % 17; w := w + v % 19
  return p + 3 * q + 5 * r + 7 * s + 11 * t + 13 * u + 17 * v + 19 * w
def lStops (a : List Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x > 60 then break
    if x % 3 == 0 then continue
    n := n + 1
    s := s + x
  return (n, s)
def lReturns (a : List Nat) : Nat := Id.run do
  let mut n := 0
  let mut s := 1
  for x in a do
    if s > 5000 then return n
    n := n + 1
    s := s * 2 + x
  return 1000 + n + s
def lNested (a : List Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut s := 0
  for x in a do
    for y in a do
      if y > x then break
      n := n + 1
      s := (s * 3 + y) % 1000003
  return (n, s)
def lPrints (a : List Nat) : IO (Nat × Nat) := do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x % 5 == 0 then IO.println s!"at {n}: {s}"
    if x % 11 == 10 then IO.eprintln s!"err {x}"
    n := n + 1
    s := s + x
  return (n, s)
def lFails (a : List Nat) : IO Nat := do
  let mut n := 0
  let mut s := 0
  for x in a do
    if x > 100 then throw <| IO.userError s!"stopped at {n} with {s}"
    n := n + 1
    s := s + #[1, 2][x]!
  return n + s
def lBig (a : List Nat) : Nat × Nat := Id.run do
  let mut p := 1
  let mut q := 1
  for x in a do
    p := p * (x + 1)
    q := p + q * 3
  return (p, q)
def parts (a : List Nat) : List Nat × List Nat := Id.run do
  let mut p := []
  let mut q := []
  for x in a do
    if x % 2 == 0 then p := x :: p else q := x :: q
  return (p, q)
def rows (a : List (Array Nat)) : Array (Array Nat) × Nat := Id.run do
  let mut p := #[]
  let mut n := 0
  for x in a do
    p := p.push ((dbgTraceIfShared "row" x).push n)
    n := n + 1
  return (p, n)
def sharedRows (a : List (Array Nat)) : Array (Array Nat) × Nat × Nat := Id.run do
  let mut p := #[]
  let mut n := 0
  for x in a do
    p := p.push (x.push n)
    n := n + 1
  return (p, n, a.foldl (· + ·.size) 0)
def words (a : List String) : String × Nat := Id.run do
  let mut p := ""
  let mut n := 0
  for x in a do
    p := p ++ x.push ' '
    n := n + x.length
  return (p, n)
def lMaybe (a : List Nat) : Option (Nat × Nat) := do
  let mut p := 0
  let mut q := 0
  for x in a do
    guard (x < 90)
    p := p + x
    q := q + p % 7
  return (p, q)
def lState (a : List Nat) : StateM Nat (Nat × Nat) := do
  let mut p := 0
  let mut q := 0
  for x in a do
    modify (· + p % 3)
    p := p + x
    q := q + (← get)
  return (p, q)
def anyType {α : Type} [Inhabited α] (a : List α) (f : α → Nat) : Nat × α := Id.run do
  let mut n := 0
  let mut last := default
  for x in a do
    n := n * 3 + f x
    last := x
  return (n, last)
def lOneVar (a : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in a do s := s * 3 + x
  return s
@[noinline] def lNext (s : Nat × Nat) (x : Nat) : Nat × Nat := (s.2 + x, s.1)
def lHanded (a : List Nat) : Nat × Nat := a.foldl (fun s x => lNext s x) (0, 1)
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [0, 1, 2, 15, 16, 17, 100] do
    let ns := (List.range n).map (· * 7 + k)
    let table := fun (_ : Unit) => ns.map fun i => (Array.range (i % 5)).push i
    let kept := table ()
    IO.println s!"{lStats (ns.map (·.toUInt64))} {lFold ns} {lEight ns} {lStops ns} {lReturns ns} {lNested ns}"
    IO.println s!"{← lPrints ns} {lBig ns} {parts ns} {parts ((List.range n).map (· + k))}"
    try IO.println s!"{← lFails ns}" catch e => IO.println s!"caught {e}"
    IO.println s!"{rows (table ())} {sharedRows kept} {words (ns.map toString)} {kept}"
    IO.println s!"{lMaybe ns} {(lState ns).run 5} {anyType ns (· % 5)} {anyType (ns.map toString) (·.length)}"
    IO.println s!"{lOneVar ns} {lHanded ns} {ns}"
"##

run_cmd FuseLoops.check [listProgram] splitLists wholeLists

end LeanNative.Tests.SplitState
