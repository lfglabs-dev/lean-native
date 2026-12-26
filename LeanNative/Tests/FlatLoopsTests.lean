import LeanNative.Driver.BuildExe
import LeanNative.Tests.StockCodegenPrograms

/-! `FlatLoops`: loop variables as arguments. The program built with it prints what stock Lean prints; the definitions
that must keep their form do; the loops of every shape are proved, and a wrong loop is refused; and a program that looks
at itself, that has an error, or that has the names of this step behaves as with stock Lean. -/
namespace LeanNative.Tests.FlatLoops
open Lean Elab LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.FlatLoops LeanNative.Transform.FlatLoops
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

def main : IO Unit := do
  for n in [0:7] do IO.println s!\"{two n} {collatz (n + 1)} {nested n} {ten n} {shared n}\"
  IO.println s!\"{three 0 100}|{three 7 8}|{three 9 9}|{three 9 2}|{collatz 27}\"
  IO.println s!\"{early \"hello world\".toUTF8 119} {early \"hello\".toUTF8 119} {inlined 30} {recursive 9} {unproved 40}\"
  IO.println s!\"{← effects 3} {repr ((checked 7).run.run 3)} {repr ((checked 20).run.run 3)}\"
  IO.println s!\"{← overArray #[1, 2, 3.5, 4] 4} {← overArray #[] 1} {← overArray #[5, 6] 7}\"
  IO.println s!\"{overList [\"a\", \"skip\", \"bcd\"]} {overList [\"a\", \"skip\", \"a\", \"b\"]} {overList []}\"
  discard <| effects 9
"

/-- A definition with a loop of two variables. -/
def loop (f : String) : String := s!"def {f} (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do (a, b) := (b, a + b)
  return a
"

/-- `(name, program, the flat definitions)`: definitions that must keep the form they have. If code is replaced after its
    callers are compiled, a second compile differs from the first, and the whole program keeps stock's code. -/
def refusals : List (String × String × List Name) :=
  [ ("plain", loop "f", [`f])
  , ("no loop", "def f (n : Nat) : Nat := n\n", [])
  , ("attributes", "@[specialize] " ++ loop "f" ++ "@[export g_c] " ++ loop "g" ++ "@[never_extract] " ++ loop "h" ++
      "@[noinline] " ++ loop "i" ++ "@[reducible] " ++ loop "j" ++ loop "k", [`k])
  , ("implemented by, before", "def g (n : Nat) := n\n@[implemented_by g] " ++ loop "f" ++ loop "k", [`k])
  , ("implemented by, after", loop "f" ++ "def g (n : Nat) := n\nattribute [implemented_by g] f\n" ++ loop "k", [])
  , ("replaced", loop "g" ++ loop "f" ++ "@[csimp] theorem f_eq : @f = @g := rfl\n", [`g])
  , ("a similar name", "def f._flat := 0\n" ++ loop "f", [`f])
  , ("the name", "open Lean Elab Command in\nrun_cmd do\n  let n : Name := .num (.str `f \"_flat\") 0\n" ++
      "  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 3, hints := .abbrev, safety := .safe }\n" ++
      loop "f" ++ loop "k", [`k])
  , ("a name of the loops", "def LeanNative.Flat.range2P := 0\ndef LeanNative.Flat.range2M := 0\n" ++ loop "f", []) ]

/-- The definitions that get another form in the second compile of `src`; none if it does not take place. -/
def flatOf (src : String) : IO (List Name) := IO.FS.withTempFile fun _ path => do
  IO.FS.writeFile path (if (src.splitOn "run_cmd").length > 1 then "import Lean\n" ++ src else src)
  let file ← findOLean pinned.moduleName
  let act : CoreM (List Name) := do
    let told ← IO.mkRef []
    discard <| withFlat (fun r => told.set (r.toOption.elim [] (·.flat.toList))) (← Compiler.LCNF.emitC `Main) (pure ()) (pinned.loadFrom file)
    told.get
  withElaboratedFile path.toString `Main act

/-- Every shape is proved with Lean's own axioms, and four wrong loops are not. -/
def checkShapes : Command.CommandElabM Unit := do
  for s in shapes do
    let axioms ← Command.liftCoreM (collectAxioms s.eqName)
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{s.eqName}: {axioms}"
  let wrong (s : Shape) (old new : String) := do
    let text := s.kind.text ++ shapeText s
    unless (text.splitOn old).length == 2 do throwError "{old} is not there once"
    let text := (text.replace old new).replace "LeanNative.Flat" "LeanNative.Wrong"
    let saved ← get
    let refused ← try elabText text; pure (← get).messages.hasErrors catch _ => pure true
    set saved
    unless refused do throwError "accepted {new} for {old}"
  wrong { kind := .range, isMProd := false, vars := 2 } "range2P r f b0 b1 (i + r.step)" "range2P r f b0 b1 (i + r.step + 1)"
  wrong { kind := .while, isMProd := true, vars := 2 } "| .done s => ⟨s," "| .done s => ⟨⟨a0, a1⟩,"
  wrong { kind := .array, isMProd := false, vars := 2 } "array2PW r f r.usize h a0 a1 0 else" "array2PW r f r.usize h a0 a1 1 else"
  wrong { kind := .list, isMProd := false, vars := 2 } "| .done s => pure s" "| .done _ => pure ⟨a0, a1⟩"

def checkFlat : IO Unit := do
  let all := [`two, `three, `early, `collatz, `nested, `ten, `effects, `checked, `shared, `overArray, `overList]
  for (name, src, want) in ("the program", program, all) :: refusals do
    let got ← flatOf src
    unless got.length == want.length && want.all got.contains do
      throw <| IO.userError s!"{name}: flat are {got}, not {want}"

/-- What the receipt says of the flat loops of a build. -/
def flatField (stdout : String) : String :=
  match stdout.splitOn "\"flat_loops\":" with
  | [_, rest] => rest
  | _ => ""

/-- Exit code, output and errors of the build, with and without flat loops, are those of `lean --run`. -/
def checkProgram (h : Harness) : IO Unit := do
  let src := h.path "Loops.lean"
  IO.FS.writeFile src program
  let stock ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", src] }
  unless (stock.stdout.splitOn "round 5 5 8").length == 2 do h.fail s!"stock: {stock.stdout}{stock.stderr}"
  for (out, args) in [("flat", []), ("ordinary", [offFlag])] do
    let r ← h.build ([src] ++ args) out (dataflow := false)
    unless r.exitCode == 0 do h.fail s!"{out}: {r.stderr}"; continue
    let run ← IO.Process.output { cmd := h.path out }
    unless run.exitCode == stock.exitCode && run.stdout == stock.stdout && run.stderr == stock.stderr do
      h.fail s!"{out}: {run.exitCode} {run.stdout}{run.stderr}\nstock: {stock.exitCode} {stock.stdout}{stock.stderr}"
    let text ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
    unless ((text.splitOn "_flat").length > 1) == (out == "flat") do h.fail s!"{out}: the names in the LLVM text"

/-- Programs that could tell the difference if the step were done while they are elaborated. `~` is a file of their own that
    their commands append to; then a word that the receipt has. -/
def tellTales : List (String × String × String) :=
  let say (what : String) := s!"#eval (do IO.FS.withFile \"~\" .append fun h => h.putStrLn {what} : IO Unit)\n"
  let main (what : String) := s!"def main : IO Unit := IO.println s!\"\{{what}}\"\n"
  [ ("names of the step", loop "f" ++ "def f._flat (n : Nat) := n + 100\ndef LeanNative.Flat.x := 5\n" ++
      say "s!\"{f 10} {f._flat 10} {LeanNative.Flat.x}\"" ++ main "(f 10, f._flat 10, LeanNative.Flat.x)", "\"path\":\"flat\"")
  , ("names of the loops", loop "f" ++ "def LeanNative.Flat.range2P (n : Nat) := n + 7\ndef LeanNative.Flat.range2M (n : Nat) := n + 8\n" ++
      "open LeanNative.Flat in\n" ++ main "(f 10, range2P 1, range2M 1)", "\"path\":\"ordinary\"")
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
      loop "k" ++ say "s!\"{f 10}\"" ++ main "(f 10, k 10)", "compiled again, the program differs")
  , ("a compiler pass", "import Lean\nopen Lean Compiler LCNF\n@[cpass] def own : PassInstaller := .append .base #[]\n" ++ loop "f" ++
      main "f 10", "the program extends the compiler")
  , ("a file of the module system", "module\npublic " ++ loop "f" ++ "public def main : IO Unit := IO.println s!\"{f 10}\"\n", "a file of the module system")
  , ("no loop", "def f (n : Nat) := n + 1\n" ++ main "f 10", "no loop with several variables") ]

/-- Each program is accepted or refused with the messages of `lean`, has its effects once, and prints what stock's does. -/
def checkTellTales (h : Harness) : IO Unit := do
  for (label, text, want) in tellTales, i in [0:100] do
    let src := h.path s!"T{i}.lean"
    let file (who : String) := h.path s!"T{i}.{who}"
    let write (who : String) := IO.FS.writeFile src (text.replace "~" (file who))
    let effects (who : String) : IO String := do
      if ← System.FilePath.pathExists (file who) then IO.FS.readFile (file who) else return ""
    write "stock"
    let lean ← IO.Process.output { cmd := h.lean, env := h.env, args := #[src] }
    write "ours"
    let r ← h.build [src] s!"t{i}" (dataflow := false)
    let r := { r with stdout := r.stdout.replace (file "ours") (file "stock") }
    if (r.stderr.splitOn "PANIC").length > 1 then h.fail s!"{label}: {r.stderr.take 300}"
    unless (r.exitCode == 0) == (lean.exitCode == 0) do h.fail s!"{label}: exit {r.exitCode}, stock {lean.exitCode}: {r.stderr}"
    unless r.stdout.startsWith lean.stdout do h.fail s!"{label}: says {r.stdout.take 2000}\nstock says {lean.stdout}"
    unless (← effects "ours") == (← effects "stock") do h.fail s!"{label}: effects {← effects "ours"}, stock {← effects "stock"}"
    if lean.exitCode == 0 && r.exitCode == 0 then
      unless ((flatField r.stdout).splitOn want).length > 1 do h.fail s!"{label}: the receipt says {flatField r.stdout}"
      let stock ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", src] }
      let run ← IO.Process.output { cmd := h.path s!"t{i}" }
      unless run.exitCode == 0 && stock.stdout.endsWith run.stdout && run.stdout.length > 2 do
        h.fail s!"{label}: prints {run.stdout}, stock {stock.stdout}"

/-- A compiler that was copied to `h.dir / name`, with `module` as its own module of the loops. `IO.appPath` is Lean's
    program there, which runs the driver from `Cli.lean`; `LEAN_PATH` still holds the module of this build. -/
def compiler (h : Harness) (name : String) (module : Option ByteArray) : IO Harness := do
  let root := h.dir / name
  let bin := (System.FilePath.mk h.lean).parent.getD "."
  let some sys := bin.parent | throw <| IO.userError "no toolchain"
  let own := root / "lib" / "lean" / "LeanNative" / "Transform"
  for d in [root / "bin", own] do IO.FS.createDirAll d
  IO.FS.writeBinFile (root / "bin" / "lean") (← IO.FS.readBinFile h.lean)
  IO.setAccessRights (root / "bin" / "lean") { user := { read := true, write := true, execution := true } }
  if let some m := module then IO.FS.writeBinFile (own / "FlatLoops.olean") m
  let path := (h.env.toList.lookup "LEAN_PATH").join.getD ""
  return { h with
    lean := (root / "bin" / "lean").toString
    env := (h.env.filter (·.1 != "LEAN_PATH")) ++ #[
      ("LEAN_PATH", some s!"{path}:{sys / "lib" / "lean"}"), ("LEAN_SYSROOT", some sys.toString),
      ("LD_LIBRARY_PATH", some s!"{sys / "lib" / "lean"}:{sys / "lib"}"),
      ("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD ""}")] }

/-- With its module changed or missing, the compiler builds stock's program and says why. -/
def checkModule (h : Harness) (own : ByteArray) : IO Unit := do
  let src := h.path "M.lean"
  IO.FS.writeFile src (loop "f" ++ "def main : IO Unit := IO.println s!\"{f 10}\"\n")
  for (name, module, why) in [("changed", some (own.push 0), "has changed"), ("missing", none, "is missing")] do
    let r ← (← compiler h name module).build [src] s!"m-{name}" (dataflow := false)
    unless r.exitCode == 0 && ((flatField r.stdout).splitOn s!"the compiler's own module {why}").length > 1 do
      h.fail s!"{name}: {r.exitCode} {flatField r.stdout}{r.stderr}"; continue
    let run ← IO.Process.output { cmd := h.path s!"m-{name}" }
    unless run.stdout == "55\n" do h.fail s!"{name}: prints {run.stdout}"

set_option Elab.async false in
run_cmd checkShapes
#eval checkFlat
run_cmd withHarness fun h => do
  let own ← IO.FS.readBinFile (← findOLean pinned.moduleName)
  checkModule h own
  let h ← compiler h "own" own
  checkProgram h
  checkTellTales h

end LeanNative.Tests.FlatLoops
