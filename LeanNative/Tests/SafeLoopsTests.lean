import LeanNative.Transform.SafeLoops
import LeanNative.Tests.StockCodegenPrograms

/-! Programs compiled with `Transform/SafeLoops.lean` print what stock Lean prints: loops over 0, 1,
2, 15, 16, 17 and 100 elements, bounds outside the array, bounds near `2^31`, `2^32` and `2^64`,
other steps than 1, early exits, any monad, and the order of effects. The expected output comes from
`leanc` in the same run. -/
namespace LeanNative.Tests.SafeLoops
open LeanNative.Tests.StockCodegen

def edges : String := r##"def sizes : List Nat := [0, 1, 2, 15, 16, 17, 100]
def sumFrom (xs : Array Nat) (a b : Nat) : Nat := xs.foldl (fun s x => 3 * s + x) 1 a b
def sumW (xs : Array UInt64) : UInt64 := Id.run do
  let mut s := 7
  for x in xs do
    if x == 13 then continue
    if x == 77 then break
    s := s * 31 + x
  return s
def bytes (xs : ByteArray) (a b : Nat) : UInt32 := xs.foldl (fun s x => s * 33 + x.toUInt32) 5381 a b
def rng (a b c : Nat) (h : 0 < c) : Nat := Id.run do
  let mut s := 0
  for i in ({ start := a, stop := b, step := c, step_pos := h } : Std.Legacy.Range) do s := s * 7 + i
  return s
def poly {m : Type → Type} [Monad m] (xs : Array Nat) (f : Nat → m Unit) : m Nat := do
  let mut n := 0
  for x in xs do f x; n := n + x
  for i in [2:xs.size] do f i; n := n + i
  xs.foldlM (init := n) fun a x => do f a; pure (a + x)
def firstBig (xs : Array Nat) : ExceptT String (StateM Nat) Nat := do
  for h : x in xs do
    modify (· + 1)
    if x > 12 then throw s!"big {x}"
  return xs.size
def nested (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    for j in [i:n] do
      if j == 9 then break
      s := s + i * j
  return s
def pushAll (xs : Array String) : Array String := Id.run do
  let mut r := #[]
  for x in xs do r := r.push (x ++ "!")
  return r
def big : Nat := 2 ^ 64
/-- Every step prints, so that the order and the end of each search are seen. -/
def seek (xs : Array Nat) (a b : Nat) : IO Unit := do
  let p := fun (x : Nat) => do IO.print s!"[{x}]"; pure (x % 7 == 0)
  let q ← xs.anyM p a b
  let r ← xs.allM p a b
  let s ← xs.foldrM (fun x n => do IO.print s!"({x})"; pure (n * 3 + x)) 1 b a
  let t ← xs.filterMapM (fun x => do IO.print s!"|{x}"; pure (if x % 3 == 0 then some (x * 2) else none)) a b
  IO.println s!" {q} {r} {s} {t}"
def pures (xs : Array Nat) (a b : Nat) : String :=
  s!"{xs.any (· > 20) a b} {xs.all (· > 4) a b} {xs.foldr (fun x s => 3 * s + x) 1 a b} {xs.countP (· % 2 == 0)} {xs.filter (· % 3 != 0) a b} {xs.filterMap (fun x => if x > 9 then some s!"{x}" else none) a b}"
def floats (xs : FloatArray) (a b : Nat) : Float := Id.run do
  let mut s := xs.foldl (fun s x => s * 0.5 + x) 1.25 a b
  for x in xs do
    if x > 40 then break
    s := s * 1.5 - x
  return s
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in sizes do
    let xs := (Array.range (n + k)).map (· + 3)
    let shared := xs
    IO.println s!"{n} {sumFrom xs 0 n} {sumFrom xs 3 9} {sumFrom xs 9 3} {sumFrom xs 5 big} {sumFrom xs big big} {sumFrom xs big 3}"
    IO.println s!"{sumW (xs.map (·.toUInt64))} {bytes (ByteArray.mk (xs.map (·.toUInt8))) 0 n} {bytes (ByteArray.mk (xs.map (·.toUInt8))) 2 big}"
    let mut b : UInt64 := 0
    for x in ByteArray.mk (xs.map (·.toUInt8)) do
      if x == 90 then break
      b := b * 5 + x.toUInt64
    IO.println s!"{b} {rng 0 n 1 (by decide)} {rng 3 n 1 (by decide)} {rng n 3 1 (by decide)} {rng 1 n 4 (by decide)} {nested n}"
    IO.println s!"{rng (big - 3) (big + 2) 1 (by decide)} {rng 2147483640 (2147483640 + n % 9) 1 (by decide)} {rng 4294967290 (4294967290 + n % 9) 1 (by decide)} {rng big n 1 (by decide)}"
    let (r, c) := (firstBig xs).run.run 0
    IO.println s!"{match r with | .ok v => toString v | .error e => e} {c} {Nat.fold n (fun i _ a => a * 3 + i) 1} {pushAll (shared.map toString)}"
    for (lo, hi) in [(0, n), (2, 9), (9, 2), (3, big), (big, 0), (big, big), (n, 0)] do
      IO.println (pures xs lo hi)
      IO.println s!"{floats (FloatArray.mk (xs.map (·.toFloat))) lo hi}"
      seek xs lo hi
    if n < 5 then
      IO.println s!"{← poly xs (fun x => IO.print s!"<{x}>")}"
  try
    for i in [0:5] do
      IO.println s!"step {i}"
      if i == 3 then throw (IO.userError "stop here")
  catch e => IO.println s!"caught {e}"
"##

run_cmd withHarness fun h => do
  IO.FS.writeFile (h.path "Edges.lean") edges
  let c ← IO.Process.output {
    cmd := h.lean, cwd := some h.dir, args := #["-c", "Edges.c", "Edges.lean"] }
  unless c.exitCode == 0 do throw <| IO.userError s!"stock: {c.stdout}{c.stderr}"
  let leanc := ((System.FilePath.mk h.lean).withFileName "leanc").toString
  let l ← IO.Process.output { cmd := leanc, args := #["-O2", "-o", h.path "stock", h.path "Edges.c"] }
  unless l.exitCode == 0 do throw <| IO.userError s!"leanc: {l.stderr}"
  let want ← IO.Process.output { cmd := h.path "stock", args := #["5"] }
  unless want.exitCode == 0 && want.stdout.length > 1000 do throw <| IO.userError "stock run"
  let r ← h.build [h.path "Edges.lean"] "Edges" (dataflow := false)
  if r.exitCode != 0 then h.fail s!"build failed: {r.stderr.take 600}"
  else
    h.printsAs "with the safe loops" "Edges" (want.stderr ++ want.stdout)
    -- The loops over arrays are native, not left to stock C, and none of them is the unsafe one.
    unless (r.stdout.splitOn "SafeLoops_foldUpto___at").length > 1 do h.fail "no safe loop was compiled"
    for u in ["foldlMUnsafe", "foldrMUnsafe", "anyMUnsafe", "forInUnsafe"] do
      if (r.stdout.splitOn u).length > 1 then h.fail s!"an unsafe loop is left: {u}"
  -- A file of the module system cannot import the loops; it is compiled as before.
  IO.FS.writeFile (h.path "Mod.lean")
    "module\npublic def main : IO Unit := do\n  for i in [0:3] do IO.println s!\"{i}\"\n"
  let m ← h.build [h.path "Mod.lean"] "Mod" (dataflow := false)
  if m.exitCode != 0 then h.fail s!"module file: build failed: {m.stderr.take 600}"
  else h.printsAs "module file" "Mod" "0\n1\n2\n"

end LeanNative.Tests.SafeLoops
