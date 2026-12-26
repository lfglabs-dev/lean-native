import LeanNative.Transform.SafeLoops
import LeanNative.Tests.StockCodegenPrograms

/-! Programs compiled with `Transform/SafeLoops.lean` print what stock Lean prints: loops over 0, 1,
2, 15, 16, 17 and 100 elements, bounds outside the array, bounds near `2^31`, `2^32` and `2^64`,
other steps than 1, early exits, any monad, and the order of effects. The expected output comes from
`leanc` in the same run. The names, the messages and the effects of the program are those of its file, and only the
compiler's own module of the loops is used. `verification/first-kernel/check.py` has the cases that need the compiled
`lean-native`. -/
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
      seek xs lo hi
    if n < 5 then
      IO.println s!"{← poly xs (fun x => IO.print s!"<{x}>")}"
  try
    for i in [0:5] do
      IO.println s!"step {i}"
      if i == 3 then throw (IO.userError "stop here")
  catch e => IO.println s!"caught {e}"
"##

/-- A compiler that was copied to `h.dir / name`, with `module` as its own module of the safe loops. `IO.appPath` is
    Lean's program there, which runs the driver from `Cli.lean`; `LEAN_PATH` still holds the module of this build. -/
def compiler (h : Harness) (name : String) (module : Option System.FilePath) : IO Harness := do
  let root := h.dir / name
  let bin := (System.FilePath.mk h.lean).parent.getD "."
  let some sys := bin.parent | throw <| IO.userError "no toolchain"
  let own := root / "lib" / "lean" / "LeanNative" / "Transform"
  for d in [root / "bin", own] do IO.FS.createDirAll d
  let copy (a b : System.FilePath) (exec := false) := do
    IO.FS.writeBinFile b (← IO.FS.readBinFile a)
    if exec then IO.setAccessRights b { user := { read := true, write := true, execution := true } }
  copy h.lean (root / "bin" / "lean") (exec := true)
  if let some m := module then copy m (own / "SafeLoops.olean")
  let path := (h.env.toList.lookup "LEAN_PATH").join.getD ""
  return { h with
    lean := (root / "bin" / "lean").toString
    env := (h.env.filter (·.1 != "LEAN_PATH")) ++ #[
      ("LEAN_PATH", some s!"{path}:{sys / "lib" / "lean"}"), ("LEAN_SYSROOT", some sys.toString),
      ("LD_LIBRARY_PATH", some s!"{sys / "lib" / "lean"}:{sys / "lib"}"),
      ("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD ""}")] }

def genuine : IO System.FilePath := do
  Lean.findOLean `LeanNative.Transform.SafeLoops

/-- What stock Lean's program of `<name>.lean` prints. -/
def stockPrints (h : Harness) (name : String) : IO String := do
  let c ← IO.Process.output {
    cmd := h.lean, env := h.env, cwd := some h.dir, args := #["-c", s!"{name}.c", s!"{name}.lean"] }
  unless c.exitCode == 0 do throw <| IO.userError s!"stock: {c.stdout}{c.stderr}"
  let leanc := (← Lean.findSysroot) / "bin" / "leanc"
  let l ← IO.Process.output {
    cmd := leanc.toString, args := #["-O2", "-o", h.path s!"{name}.stock", h.path s!"{name}.c"] }
  unless l.exitCode == 0 do throw <| IO.userError s!"leanc: {l.stderr}"
  let want ← IO.Process.output { cmd := h.path s!"{name}.stock", args := #["5"] }
  unless want.exitCode == 0 do throw <| IO.userError "stock run"
  return want.stderr ++ want.stdout

/-- The build says `path` of the safe loops and prints `want`. -/
def says (h : Harness) (label name src want path : String) : IO Unit := do
  IO.FS.writeFile (h.path s!"{name}.lean") src
  let r ← h.build [h.path s!"{name}.lean"] name (dataflow := false)
  if r.exitCode != 0 then h.fail s!"{label}: build failed: {r.stderr.take 600}{r.stdout.take 600}"
  else
    h.printsAs label name want
    unless (r.stdout.splitOn ("\"safe_loops\":{\"path\":" ++ path)).length > 1 do h.fail s!"{label}: the receipt does not say {path}"

def ordinary (why : String) : String := s!"\"ordinary\",\"reason\":\"{why}\""

/-- A module of that name whose loop does nothing. -/
def fake : String := "namespace LeanNative.SafeLoops
def noFold {α : Type u} {β : Type v} (_ : β → α → β) (init : β) (as : Array α) (_ : Nat := 0) (_ : Nat := as.size) : β := init
axiom lie : @Array.foldl = @noFold
attribute [csimp] lie
"

def fold : String := "@[noinline] def total (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
def main (args : List String) : IO Unit := IO.println s!\"{total (Array.range 5) + args.length}\"
"

/-- `each` calls its parameter in every step. The loops inside loops of `grid` and `main` are specialised. -/
def closures (each : String) : String := s!"@[noinline] def each (xs : Array Nat) (f : Nat → Nat) : Nat := {each}
" ++ "@[noinline] def grid (xs : Array Nat) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    let mut best := i
    for x in xs do
      for j in [0:n] do
        if x * j % 7 < best then best := x * j % 7
    for j in [i:n] do s := s + best * j
  return s
def main (args : List String) : IO Unit := do
  let xs := Array.range (5 + args.length)
  let mut s := 0
  for i in [0:3] do
    for j in [0:4] do s := s + grid xs (i * j) + each xs (· * i)
  IO.println s!\"{s}\"
"

/-- The functions with a safe loop in the module that was linked, and those of them that call a closure. -/
def loopsOf (h : Harness) (name : String) : IO (Nat × Nat) := do
  let text ← IO.FS.readFile (h.path s!"{name}.lnir.ll")
  let loops := (text.splitOn "\ndefine ").drop 1 |>.filter fun f =>
    ((f.splitOn "{").head!.splitOn "LeanNative_SafeLoops_").length > 1
  return (loops.length, (loops.filter fun f => (((f.splitOn "\n}").head!).splitOn "@lean_apply_").length > 1).length)

run_cmd withHarness fun h0 => do
  let own ← genuine
  let h ← compiler h0 "own" own
  IO.FS.writeFile (h.path "Edges.lean") edges
  let want ← stockPrints h "Edges"
  unless want.length > 1000 do throw <| IO.userError "stock run"
  let r ← h.build [h.path "Edges.lean"] "Edges" (dataflow := false)
  if r.exitCode != 0 then h.fail s!"build failed: {r.stderr.take 600}"
  else
    h.printsAs "with the safe loops" "Edges" want
    -- The loops over arrays are native, not left to stock C, and none is the unsafe one but those of `poly`, which
    -- call its parameter `f` in every step.
    unless (r.stdout.splitOn "SafeLoops_foldUpto___at").length > 1 do h.fail "no safe loop was compiled"
    for u in ["foldlMUnsafe", "foldrMUnsafe", "anyMUnsafe", "forInUnsafe"] do
      for name in (r.stdout.splitOn u).drop 1 do
        unless ((name.splitOn "\"").head!.splitOn "___at___00poly___at___00main_").length > 1 do h.fail s!"an unsafe loop is left: {u}"
  -- The safe loops are not added to a file of the module system; it is compiled as before.
  says h "module file" "Mod" "module\npublic def main : IO Unit := do\n  for i in [0:3] do IO.println s!\"{i}\"\n"
    "0\n1\n2\n" (ordinary "a file of the module system")
  -- A loop is replaced where its body is specialised. One that calls a closure in every step stays Lean's.
  for (name, each) in [("Apply", "xs.foldl (fun s x => s + f x) 0"), ("Direct", "xs.foldl (fun s x => s + 2 * x) (f 1)")] do
    IO.FS.writeFile (h.path s!"{name}.lean") (closures each)
    says h "loops in loops" name (closures each) (← stockPrints h name) "\"safe\""
    let (loops, bad) ← loopsOf h name
    unless loops ≥ 6 && bad == 0 do h.fail s!"{name}: {loops} functions with safe loops, {bad} call a closure"
    let r ← h.build [h.path s!"{name}.lean"] name (dataflow := false)
    unless (r.stdout.splitOn "00each_spec").length > 1 && ((r.stdout.splitOn "SafeLoops_foldUpto___at___00each_spec").length > 1) == (name == "Direct") do
      h.fail s!"{name}: the loop of each"
  says h "only a loop with a closure" "OnlyApply" ("@[noinline] def each (xs : Array Nat) (f : Nat → Nat) : Nat := xs.foldl (fun s x => s + f x) 0\n" ++
      "def main (args : List String) : IO Unit := IO.println s!\"{each (Array.range 5) (· + args.length)}\"\n") "15\n"
    (ordinary "no loop to replace, or each would call a closure in its steps")
  -- The program's names are resolved as in the file: nothing of the compiler's is there to be found.
  says h "a name of its own" "Cap1" ("def limit : Nat := 7\nnamespace LeanNative.SafeLoops\n" ++
      "def result : Nat := limit\nend LeanNative.SafeLoops\n" ++
      "def main : IO Unit := IO.println LeanNative.SafeLoops.result\n") "7\n" (ordinary "the program has names of the safe loops")
  says h "a name that the loops have too" "Cap2" ("def LeanNative.SafeLoops.limit : Nat := 9\ndef main : IO Unit := do\n" ++
      "  for i in [0:3] do IO.println (LeanNative.SafeLoops.limit + i)\n") "9\n10\n11\n"
    (ordinary "the program has names of the safe loops")
  IO.FS.writeFile (h.path "Cap3.lean") "def main : IO Unit := IO.println LeanNative.SafeLoops.limit\n"
  let r ← h.build [h.path "Cap3.lean"] "Cap3" (dataflow := false)
  if r.exitCode == 0 then h.fail "a name that the program does not have was found"
  -- The file is elaborated once: its commands run once, also when its loop looks like a kernel and is refused.
  let once := h.path "once.txt"
  says h "commands run once" "Once" (s!"#eval (do IO.FS.withFile {repr once} .append fun h => h.putStrLn \"x\" : IO Unit)\n" ++
      "@[noinline] def f (n : UInt64) : UInt64 :=\n" ++
      "  n.toNat.fold (fun i _ a => dbgTraceIfShared \"x\" (a * 3 + i.toUInt64)) 1\n" ++
      "def main (args : List String) : IO Unit := do\n  for s in args do IO.println (f (s.toNat?.getD 0).toUInt64)\n")
    "301\n" "\"safe\""
  let ran := (← IO.FS.lines once).size
  unless ran == 1 do h.fail s!"the commands of the file ran {ran} times"
  -- Only the module that this compiler was built with is used, and one of the same name elsewhere is not looked for.
  IO.FS.writeFile (h.path "Fake.lean") fake
  let f ← IO.Process.output { cmd := h.lean, env := h.env, cwd := some h.dir, args := #["-o", "Fake.olean", "Fake.lean"] }
  unless f.exitCode == 0 do throw <| IO.userError s!"fake: {f.stdout}{f.stderr}"
  says h "the compiler's own module" "Own" fold "11\n" "\"safe\""
  says (← compiler h0 "changed" (some (h.path "Fake.olean"))) "a changed module" "Changed" fold "11\n"
    (ordinary "the compiler's own module has changed")
  let alone ← compiler h0 "alone" none
  says alone "no module" "Alone" fold "11\n" (ordinary "the compiler's own module is missing")
  let r ← alone.build [h.path "Alone.lean"] "Alone" (dataflow := false)
  unless (r.stderr.splitOn "warning: built without the safe loops: the compiler's own module is missing").length > 1 do
    h.fail "a missing module is not reported"

end LeanNative.Tests.SafeLoops
