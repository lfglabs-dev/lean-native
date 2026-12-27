import LeanNative.Tests.FlatLoopsPrograms

/-! Programs built with flat loops print what stock Lean's do, to both streams, with the same exit code, and are accepted or
refused with the same messages. -/
namespace LeanNative.Tests.FlatLoops
open Lean LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.FlatLoops LeanNative.Transform.FlatLoops
open LeanNative.Tests.StockCodegen

def program := "
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def two (n : Nat) : Nat × UInt64 := Id.run do
  let mut a := 0
  let mut s : UInt64 := 1
  for i in [0:n] do
    s := next s
    a := a + i * (s >>> 60).toNat
  return (a, s)

def three (lo hi : Nat) : String := Id.run do
  let mut a : UInt64 := 0
  let mut x : Float := 0.5
  let mut text := \"\"
  for i in [lo:hi:3] do
    if i % 4 == 1 then continue
    a := a + i.toUInt64
    x := x * 1.5 + a.toFloat
    text := text ++ toString i ++ \",\"
    if text.length > 40 then break
  return s!\"{a} {x} {text}\"

def early (d : ByteArray) (want : UInt8) : Option Nat := Id.run do
  let mut seen := 0
  let mut sum : UInt64 := 0
  for i in [0:d.size] do
    sum := sum + d[i]!.toUInt64
    if d[i]! == want then return some (i + 1000 * seen + sum.toNat)
    if sum % 2 == 0 then seen := seen + 1
  return none

def collatz (n : Nat) : Nat × Nat × UInt64 := Id.run do
  let mut x := n
  let mut steps := 0
  let mut mix : UInt64 := 7
  while x != 1 do
    if x % 2 == 0 then x := x / 2 else x := 3 * x + 1
    steps := steps + 1
    mix := mix * 31 + x.toUInt64
    if steps > 1000 then break
  return (x, steps, mix)

def nested (n : Nat) : Array Nat × Nat := Id.run do
  let mut out := #[]
  let mut total := 0
  let mut i := 0
  while i < n do
    let mut j := i
    let mut acc := 0
    while j > 0 do
      acc := acc + j
      j := j - 2
    out := out.push acc
    total := total + acc
    i := i + 1
  return (out, total)

def rows (n : Nat) : Nat × Nat := Id.run do
  let mut total := 1
  let mut last := 0
  for i in [0:n] do
    last := 0
    for j in [0:i] do last := last * 2 + total % (j + 2)
    total := total + last
  return (total, last)

def ten (n : Nat) : List Nat := Id.run do
  let mut a := 0; let mut b := 1; let mut c := 2; let mut d := 3; let mut e := 4
  let mut f := 5; let mut g := 6; let mut h := 7; let mut i := 8; let mut j := 9
  for k in [0:n] do
    (a, b, c, d, e, f, g, h, i, j) := (b, c + k, d, e, f, g, h, i, j, a)
  return [a, b, c, d, e, f, g, h, i, j]

def effects (n : Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    IO.println s!\"round {i} {a} {b}\"
    if i == 5 then throw <| IO.userError s!\"stopped at {a}\"
    (a, b) := (b, a + b)
  return a

def told (n : Nat) (sum : IO.Ref Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    IO.println s!\"told {i} {a}\"
    sum.modify (· * 3 + a)
    (a, b) := (b, a + b)
  return a

def stops (n : Nat) (sum : IO.Ref Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    if i == 5 then throw (IO.userError \"stops\")
    sum.modify (· * 3 + a)
    (a, b) := (b, a + b)
  return a

def checked (n : Nat) : ExceptT String (StateM Nat) Nat := do
  let mut a := 0
  let mut b := 1
  for i in [2:n:2] do
    modify (· + i)
    if i > 9 then throw s!\"{i} {a} {b}\"
    (a, b) := (b + i, a)
  return a + b

def shared (n : Nat) : Array Nat × Array Nat := Id.run do
  let mut a := Array.range 4
  let mut b := a
  for i in [0:n] do
    let t := a
    a := b.set! (i % 4) i
    b := t
  return (a, b)

def overArray (xs : Array Float) (stop : Float) : IO (Float × Nat) := do
  let mut sum : Float := 0
  let mut count := 0
  for x in xs do
    if x == stop then break
    IO.println s!\"{x} {sum}\"
    sum := sum + x * count.toFloat
    count := count + 1
  return (sum, count)

def overList (xs : List String) : Option (String × UInt64) := do
  let mut text := \"\"
  let mut hash : UInt64 := 3
  let mut last := none
  for x in xs do
    if x == \"skip\" then continue
    if last == some x then failure
    text := x ++ text
    hash := hash * 31 + x.length.toUInt64
    last := some x
  return (text, hash)

@[inline] def inlined (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do (a, b) := (b, a + b)
  return a

def recursive : Nat → Nat
  | 0 => 0
  | n + 1 => Id.run do
    let mut a := recursive n
    let mut b := 1
    for _ in [0:n] do (a, b) := (b, a + b % 7)
    return a

partial def unproved (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := if n > 9 then unproved (n / 2) else 1
  for _ in [0:n] do (a, b) := (b, a + b % 5)
  return a

def folded (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    let mut k := i
    while k > 3 do k := k / 2
    (a, b) := (b, a + xs.foldl (· * 3 + ·) k)
  return a

def folded2 (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    let mut k := i
    while k > 3 do k := k / 2
    (a, b) := (b, a + xs.foldl (· * 4 + ·) k)
  return a

def main : IO Unit := do
  for n in [0:7] do IO.println s!\"{folded n #[n, 1, 2]} {folded2 n #[n, 1, 2]} {two n} {collatz (n + 1)} {nested n} {rows n} {ten n} {shared n}\"
  IO.println s!\"{three 0 100}|{three 7 8}|{three 9 9}|{three 9 2}|{collatz 27}\"
  IO.println s!\"{early \"hello world\".toUTF8 119} {early \"hello\".toUTF8 119} {inlined 30} {recursive 9} {unproved 40}\"
  IO.println s!\"{← effects 3} {repr ((checked 7).run.run 3)} {repr ((checked 20).run.run 3)}\"
  IO.println s!\"{← overArray #[1, 2, 3.5, 4] 4} {← overArray #[] 1} {← overArray #[5, 6] 7}\"
  IO.println s!\"{overList [\"a\", \"skip\", \"bcd\"]} {overList [\"a\", \"skip\", \"a\", \"b\"]} {overList []}\"
  let sum ← IO.mkRef 1
  IO.println s!\"{← told 4 sum} {← sum.get}\"
  try discard <| stops 9 sum catch e => IO.println s!\"{e} {← sum.get}\"
  discard <| effects 9
"

def mainOf (what : String) := s!"def main : IO Unit := IO.println s!\"\{{what}}\"\n"

/-- `(name, program, a part of what the receipt says)`: attributes, order and effects that a replacement could get wrong. -/
def attributes : List (String × String × String) :=
  let lean := "import Lean\nopen Lean Compiler\n"
  let flat := "\"path\":\"flat\""
  let ordinary := "\"path\":\"ordinary\""
  let using' (f by' : String) := (loop f).replace "a + b" s!"{by'} (a + b)"
  [ ("a name of the future", lean ++ "def g (_ : Nat) : Nat := 777\n" ++ loop "f" ++
      "run_cmd modifyEnv fun env => (implementedByAttr.setParam env (.num `f._flat 0) `g).toOption.getD env\n" ++ mainOf "f 10", flat)
  , ("late theorem", "def beta (n : Nat) : Nat := n + 200\n@[noinline] def aa_1 (n : Nat) : Nat := n + 1\n" ++
      "@[noinline, implemented_by beta] def aa_2 (n : Nat) : Nat := n + 1\n" ++ using' "first" "aa_1" ++ using' "second" "aa_2" ++
      "@[csimp] theorem late : @aa_1 = @aa_2 := rfl\n" ++ using' "third" "aa_1" ++ mainOf "(first 5, second 5, third 5)", "{\"first\":")
  , ("late implementation", "def alpha (n : Nat) : Nat := n + 100\ndef beta (n : Nat) : Nat := n + 200\n" ++
      "@[inline] def tA (n : Nat) : Nat := n + 1\n@[inline] def tB (n : Nat) : Nat := n + 2\n" ++ using' "first" "tA" ++ using' "second" "tB" ++
      "attribute [implemented_by beta] tA\nattribute [implemented_by alpha] tB\n" ++ loop "k" ++ mainOf "(first 5, second 5, k 5)",
      flat)
  , ("a helper replaced", lean ++ "@[export planted] def other (_ _ _ : Nat) (_ : Nat × Nat) : Nat × Nat := (900, 1)\n" ++ loop "f" ++
      "run_cmd do\n  for (n, _) in (LCNF.impureExt.getState (← getEnv)).toList do\n    if (n.toString.splitOn \"_at_\").length > 1 then\n" ++
      "      modifyEnv fun env => (implementedByAttr.setParam env n `other).toOption.getD env\n" ++ mainOf "f 10", ordinary)
  , ("startup", "def startup : IO Unit := do\n  let mut a := 0\n  let mut b := 1\n  for i in [0:3] do\n    IO.println s!\"start {i} {a}\"\n" ++
      "    (a, b) := (b, a + b)\nattribute [init] startup\n" ++ loop "k" ++ mainOf "k 10", "\"definitions\":[\"k\"]")
  , ("a value made at the start", "def mkVal : IO Nat := do\n  let mut a := 0\n  let mut b := 1\n  for i in [0:3] do\n    IO.println s!\"make {i}\"\n" ++
      "    (a, b) := (b, a + b)\n  return a\n@[init mkVal] opaque g : Nat\n" ++ (loop "f").replace "let mut b := 1" "let mut b := g" ++
      mainOf "(g, f 10)", "\"definitions\":[\"f\",\"mkVal\"]")
  , ("the symbol, imported", loop "f" ++ "@[extern \"l_f\"] opaque h (n : Nat) : Nat\n" ++ mainOf "(f 10, h 11)", "\"definitions\":[\"f\"]")
  , ("an exported function", "@[export f_in_c] " ++ loop "f" ++ "@[extern \"f_in_c\"] opaque h (n : Nat) : Nat\n" ++ mainOf "(f 10, h 11)", "\"definitions\":[\"f\"]")
  , ("another instance", "def noisy (r : Std.Legacy.Range) (b : Nat × Nat) (f : Nat → Nat × Nat → Id (ForInStep (Nat × Nat))) : Id (Nat × Nat) :=\n" ++
      "  dbgTrace \"mine\" fun _ => forIn r b f\n@[reducible, implemented_by noisy] def quietly (r : Std.Legacy.Range) (b : Nat × Nat)\n" ++
      "  (f : Nat → Nat × Nat → Id (ForInStep (Nat × Nat))) : Id (Nat × Nat) := forIn r b f\n" ++
      "@[reducible] def mine : ForIn Id Std.Legacy.Range Nat := { (inferInstance : ForIn Id Std.Legacy.Range Nat) with }\n" ++
      "def f (n : Nat) : Nat := (Id.run (quietly [0:n] (0, 1) fun _ s => .yield (s.2, s.1 + s.2))).1\n" ++
      "def e (n : Nat) : Nat := (Id.run (@forIn Id _ _ mine _ [0:n] (0, 1) fun _ s => .yield (s.2, s.1 + s.2))).1\n" ++ mainOf "(f 10, e 10)", "")
  -- a function that calls one with an effect stays in C; `FlatLoopsTests` looks at the code that it would get
  , ("an effect in the range", "@[never_extract, noinline] def mkRange (n : Nat) : Std.Legacy.Range := dbgTrace \"range\" fun _ => [0:n]\n" ++
      "@[never_extract, noinline] def mkArray (n : Nat) : Array Nat := dbgTrace \"array\" fun _ => Array.range n\n" ++
      "@[never_extract, noinline] def mkStart (n : Nat) : Nat := dbgTrace \"value\" fun _ => n\n" ++
      ((loop "f").replace "[0:n]" "mkRange n").replace "a := 0" "a := mkStart n" ++ (loop "g").replace "[0:n]" "mkArray n" ++
      mainOf "(f 10, g 10)", ordinary) ]

/-- Programs that could tell the difference if the step were done while they are elaborated. `~` is a file of their own that
    their commands append to; then a word that the receipt has. -/
def tellTales : List (String × String × String) :=
  let say (what : String) := s!"#eval (do IO.FS.withFile \"~\" .append fun h => h.putStrLn {what} : IO Unit)\n"
  let main (what : String) := s!"def main : IO Unit := IO.println s!\"\{{what}}\"\n"
  [ ("names of the step", loop "f" ++ "def f._flat (n : Nat) := n + 100\ndef LeanNative.Flat.x := 5\n" ++
      say "s!\"{f 10} {f._flat 10} {LeanNative.Flat.x}\"" ++ main "(f 10, f._flat 10, LeanNative.Flat.x)", "\"path\":\"flat\"")
  , ("names of the loops", loop "f" ++ "def LeanNative.Flat.range2P (n : Nat) := n + 7\ndef LeanNative.Flat.range2M (n : Nat) := n + 8\n" ++
      "open LeanNative.Flat in\n" ++ main "(f 10, range2P 1, range2M 1)", "\"path\":\"")
  , ("a name of the step that is not there", loop "f" ++ say "\"x\"" ++ main "(f 10, f._flat 10)", "")
  , ("an error after effects", loop "f" ++ say "s!\"once {f 10}\"" ++ "#eval f 11\ndef g : Nat := \"\"\n" ++ say "\"twice\"" ++ main "f 10", "")
  , ("a syntax error", loop "f" ++ say "s!\"once {f 10}\"" ++ "def g : Nat := )\n" ++ main "f 10", "")
  , ("a warning and output", loop "f" ++ "theorem t : 1 = 2 := sorry\n" ++ say "s!\"once {f 10}\"" ++ "#print axioms f\n#check f\n#eval f 11\n" ++
      main "f 10", "\"path\":\"flat\"")
  , ("the helpers of a proof", "@[specialize] def each {α β : Type} (r : Array α) (f : α → β → Id (ForInStep β)) (b : β) (i : Nat) : Id β :=\n" ++
      "  if h : i < r.size then do\n    match ← f r[i] b with\n    | .done b => pure b\n    | .yield b => each r f b (i + 1)\n" ++
      "  else pure b\ntermination_by r.size - i\n" ++ loop "f" ++ main "(f 10, Id.run (each #[1, 2] (fun a b => .yield (a + b)) 0))",
      "\"path\":\"flat\"")
  , ("the environment", "import Lean\nopen Lean Elab Command\n" ++ loop "f" ++ "def g := f\n" ++
      "run_cmd do\n  let env ← getEnv\n  let own := env.constants.foldStage2 (s := #[]) fun s n _ => s.push n.toString\n" ++
      "  logInfo m!\"{own.qsort (· < ·)}\"\n  logInfo m!\"{(Compiler.CSimp.ext.getState env).map.toList.length}\"\n" ++
      "  logInfo m!\"{env.allImportedModuleNames.contains `LeanNative.Transform.FlatLoops}\"\n" ++
      "macro \"flat?\" : term => do return if (← Macro.resolveGlobalName `f._flat).isEmpty then ← `(\"no\") else ← `(\"yes\")\n" ++
      "def answer := flat?\n" ++ main "(answer, g 10)", "\"path\":\"flat\"")
  , ("implemented by, later", loop "f" ++ say "s!\"{f 10}\"" ++ "def g (n : Nat) := n + 1\nattribute [implemented_by g] f\n" ++
      loop "k" ++ say "s!\"{f 10}\"" ++ main "(f 10, k 10)", "f has implemented_by")
  , ("a compiler pass", "import Lean\nopen Lean Compiler LCNF\n@[cpass] def own : PassInstaller := .append .base #[]\n" ++ loop "f" ++
      main "f 10", "the program extends the compiler")
  , ("a file of the module system", "module\npublic " ++ loop "f" ++ "public def main : IO Unit := IO.println s!\"{f 10}\"\n", "a file of the module system")
  , ("no loop", "def f (n : Nat) := n + 1\n" ++ main "f 10", "") ]

/-- Exit code, output and errors of the build, with and without flat loops, are those of stock's program. `--enable-dataflow` rewrites
    `sumSquares` too, and threads that are refused leave the same loops flat. -/
def checkProgram (h : Harness) : IO Unit := do
  let summed := program.replace "def main : IO Unit := do\n" (fn ++ "\ndef main : IO Unit := do\n  IO.println s!\"{sumSquares 1000}\"\n")
  let workers := if System.Platform.target.startsWith "aarch64" then [] else
    [("workers", program, ["--enable-dataflow", "--dataflow-workers=4"], some 0)]
  for (out, text, args, rewritten) in [("flat", program, [], none), ("ordinary", program, [offFlag], none),
      ("dataflow", summed, ["--enable-dataflow"], some 1)] ++ workers do
    let src := h.path s!"{out}.lean"
    IO.FS.writeFile src text
    let stock ← stockBuild h src s!"{out}-stock"
    unless stock.exitCode == 0 do throw <| IO.userError s!"stock: {stock.stdout}{stock.stderr}"
    let r ← h.build ([src] ++ args) out (dataflow := false)
    unless r.exitCode == 0 do h.fail s!"{out}: {r.stderr}"; continue
    sameRun h out out s!"{out}-stock"
    if let some n := rewritten then h.counted out r n
    if out == "workers" && !r.stderr.contains "built sequentially" then h.fail s!"workers: {r.stderr.take 600}"
    let text ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
    unless ((text.splitOn "_flat_").length > 1) == (out != "ordinary") do h.fail s!"{out}: the names in the LLVM text"
    if out != "ordinary" then for f in ["two", "early", "collatz", "rows", "ten", "checked", "shared", "told", "stops", "folded", "folded2"] do
      unless isFlat r.stdout f do h.fail s!"{out}, {f}: {flatField r.stdout}"
    -- the inner loop of `nested` would return a new pair each time, where stock's fills one pair again
    if out != "ordinary" then unless ((flatField r.stdout).splitOn "\"nested\":\"the new function allocates more").length > 1 do
      h.fail s!"{out}, nested: {flatField r.stdout}"

/-- Each program is accepted or refused with the messages of `lean`, has its effects once, and prints what stock's does. -/
def checkAgainstStock (h : Harness) (tag : String) (programs : List (String × String × String)) : IO Unit := do
  for (label, text, want) in programs, i in [0:100] do
    let src := h.path s!"{tag}{i}.lean"
    let (ours, theirs) := (s!"{tag}{i}-ours", s!"{tag}{i}-stock")
    let file (who : String) := h.path s!"{who}.effects"
    let effects (who : String) : IO String := do
      if ← System.FilePath.pathExists (file who) then IO.FS.readFile (file who) else return ""
    IO.FS.writeFile src (text.replace "~" (file theirs))
    let lean ← stockBuild h src theirs
    IO.FS.writeFile src (text.replace "~" (file ours))
    let r ← h.build [src] ours (dataflow := false)
    if (r.stderr.splitOn "PANIC").length > 1 then h.fail s!"{label}: {r.stderr.take 300}"
    unless (r.exitCode == 0) == (lean.exitCode == 0) do h.fail s!"{label}: exit {r.exitCode}, stock {lean.exitCode}: {r.stderr}{lean.stderr}"
    unless (r.stdout.replace (file ours) (file theirs)).startsWith lean.stdout do
      h.fail s!"{label}: says {r.stdout.take 2000}\nstock says {lean.stdout}"
    unless (← effects ours) == (← effects theirs) do h.fail s!"{label}: effects {← effects ours}, stock {← effects theirs}"
    if lean.exitCode == 0 && r.exitCode == 0 then
      unless want.isEmpty || ((flatField r.stdout).splitOn want).length > 1 do h.fail s!"{label}: the receipt says {flatField r.stdout}"
      sameRun h label ours theirs

run_cmd withHarness fun h => do
  let h ← compiler h "own" (← IO.FS.readBinFile (← findOLean pinned.moduleName))
  checkProgram h
  checkAgainstStock h "A" attributes
  checkAgainstStock h "T" tellTales

end LeanNative.Tests.FlatLoops
