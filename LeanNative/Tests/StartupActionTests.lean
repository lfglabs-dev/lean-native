import LeanNative.Tests.StockCodegenPrograms

/-! No start-up action is skipped. The program that `--backend=lnir` builds runs no initializer of its module, so the build must
refuse every module that has something to do there. Stock Lean and `hybrid` run `initialize`, `@[init]` and `@[builtin_init]`, and
compute each constant that is not made by the compiler, before `main`. The programs here end with exit code 7 for two arguments if
nothing runs before `main`, and mostly with an uncaught exception otherwise. -/
namespace LeanNative.Tests.StartupAction
open LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

private def main' := "public def main (args : List String) : IO UInt32 := return len args 5\n"

/-- `bad 3` throws and `bad 1` does nothing. -/
private def program (middle : String) (head := "") : String :=
  head ++ "def len : List String → UInt32 → UInt32\n  | [], n => n\n  | _ :: t, n => len t (n + 1)\n" ++
  "@[noinline] def bad (n : UInt32) : IO Unit := if n == 3 then throw .unexpectedEof else pure ()\n" ++ middle ++ main'

/-- It would run for years. Without `never_extract` the compiler makes a closed term of the call, and `lnir` refuses that. -/
private def slow (constant : String) : String :=
  "@[noinline, never_extract] def slow (n x : UInt32) : UInt32 :=\n" ++
  "  if h : n = 0 then x * 3 + 1 else slow (n - 1) (slow (n - 1) x)\n" ++
  "termination_by n.toNat\ndecreasing_by all_goals (\n  have h0 : n.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)\n" ++
  "  have h1 := UInt32.toNat_sub_of_le n 1 (by show 1 ≤ n.toNat; omega)\n" ++
  s!"  rw [h1]; show n.toNat - 1 < n.toNat; omega)\ndef {constant} : UInt32 := slow 60 5\n"

/-- Native code can print this, so only the missing output shows that the action did not run. -/
private def say (action : String) : String := program ("@[noinline] def say (c d : Char) : IO Unit := do\n" ++
  "  (← IO.getStdout).putStr (String.ofList (c :: d :: []))\n" ++ action)

/-- `main` does not read the constant `c`, whose action throws. -/
private def unreadBool (constant : String) : String := program ("@[noinline] def mkC (n : UInt32) : IO Bool :=\n" ++
  "  if n == 3 then throw .unexpectedEof else pure false\ndef initC : IO Bool := mkC 3\n" ++ constant)

private def init := "has the attribute [init]"
private def builtin := "has the attribute [builtin_init]"
private def constant := "(nullary_or_closed_const)"

/-- Name, source and the reason. The compiler before this check built all of them for `lnir` but `prints`, `plain` and the two with
    `Macro` in the name, which it refused for another reason. -/
private def refused : List (String × String × String) := [
  ("command", program "initialize bad 3\n", init),
  ("builtinCommand", program "builtin_initialize bad 3\n", builtin),
  ("noEffect", program "initialize bad 1\n", init),
  ("second", program "initialize bad 1\ninitialize bad 3\n", init),
  ("two", program "initialize throw .unexpectedEof\ninitialize bad 1\n", init),
  ("prints", program "initialize IO.println \"hi\"\n", init),
  ("hidden", program "@[init] private def act : IO Unit := bad 3\n", init),
  ("inSection", program "section\ninitialize bad 3\nend\n", init),
  ("inNamespace", program "namespace A.B\n@[init] def act : IO Unit := bad 3\nend A.B\n", init),
  ("inMutual", program "mutual\n@[init] def act : IO Unit := bad 3\ndef other : IO Unit := bad 1\nend\n", init),
  ("later", program "def act : IO Unit := bad 3\nattribute [init] act\n", init),
  ("onDef", program "@[builtin_init] def act : IO Unit := bad 3\n", builtin),
  ("onOpaque", program "@[init] opaque act : IO Unit := bad 3\n", init),
  ("unread", program "def mk : IO Nat := do bad 3; return 9\n@[init mk] opaque x : Nat\n", init),
  ("unreadBuiltin", program "def mk : IO Nat := do bad 3; return 9\n@[builtin_init mk] opaque x : Nat\n", builtin),
  ("says", say "initialize say 'X' '\\n'\n", init),
  ("saysBuiltin", say "builtin_initialize say 'X' '\\n'\n", builtin),
  ("saysPrivate", say "@[init] private def act : IO Unit := say 'X' '\\n'\n", init),
  ("saysMacro", say "macro \"gen\" : command => `(@[init] def act : IO Unit := say 'X' '\\n')\ngen\n", init),
  ("unreadBool", unreadBool "@[init initC] opaque c : Bool\n", init),
  ("unreadBoolBuiltin", unreadBool "@[builtin_init initC] opaque c : Bool\n", builtin),
  ("unreadBoolPrivate", unreadBool "@[init initC] private opaque c : Bool\n", init),
  ("unreadBoolMacro", unreadBool "macro \"gen\" : command => `(@[init initC] opaque c : Bool)\ngen\n", init),
  ("unreadBoolCommand", unreadBool "initialize c : Bool ← mkC 3\n", init),
  ("moduleFile", program "initialize bad 3\n" "module\n", init),
  ("plain", program (slow "my_set"), constant),
  ("closedName", program (slow "my_closed_set"), constant),
  ("initName", program (slow "a___init_b"), constant),
  ("closedNumber", program (slow "none._closed_0"), constant),
  ("closedBox", program (slow "none._closed_0._boxed_const_x"), constant)]

/-- Nothing to do at start-up, so these still build. `import Std` is no such program: `lnir` refuses every import but `Init`. -/
private def honest : List (String × String) := [
  ("honest", program ""),
  ("importsInit", program "" "import Init\n"),
  ("honestModule", program "" "module\n")]

private def has (text part : String) : Bool := part.isEmpty || (text.splitOn part).length > 1

run_cmd withHarness fun h => do
  let cli (args : List String) : IO IO.Process.Output := IO.FS.withTempDir fun tmp => IO.Process.output {
    cmd := h.lean, args := (["--run", h.path "Cli.lean"] ++ args).toArray, env := h.env.push ("TMPDIR", some tmp.toString) }
  let ends (label : String) (input : List String) (code : UInt32) (err : String) (out := "") : IO Unit := do
    let r ← cli (["build-exe"] ++ input ++ ["-o", h.path "out"])
    if r.exitCode != 0 then h.fail s!"{label}: {r.stderr}" else
      let run ← IO.Process.output { cmd := h.path "out", args := #["a", "b"] }
      unless run.exitCode == code && run.stdout == out && has run.stderr err do
        h.fail s!"{label}: exit {run.exitCode}, {run.stdout}, {run.stderr}"
  let stops (label : String) (args : List String) (want : String) : IO Unit := do
    let r ← cli args
    unless r.exitCode != 0 && has r.stderr want do h.fail s!"{label}: want {want}, got exit {r.exitCode}, {r.stderr}"
  -- No backend given is `lnir`. Each in its own process, because a process keeps about 400 MB for every source that it reads.
  for (name, src, want) in refused do
    let file := h.path s!"{name}.lean"
    IO.FS.writeFile file src
    stops name ["build-exe", file, "-o", h.path "out", "--backend=lnir"] want
    stops s!"{name}, default" ["build-exe", file, "-o", h.path "out"] want
    let plan ← cli ["backend-plan", file, "--backend=hybrid"]
    unless plan.exitCode == 0 do h.fail s!"{name}: hybrid refuses it: {plan.stderr}"
  for (name, src) in honest do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    ends name [h.path s!"{name}.lean", "--backend=lnir"] 7 ""
  IO.FS.writeFile (h.path "throws.lean") ((program "").replace "return len args 5" "do bad 3; return len args 5")
  ends "throws" [h.path "throws.lean", "--backend=lnir"] 1 "end of file"
  -- The actions do run where the build does not refuse them.
  let command := h.path "command.lean"
  stops "plan" ["backend-plan", command, "--backend=lnir"] init
  IO.FS.writeFile (h.path "importsStd.lean") (program "" "import Std\n")
  stops "plan, import" ["backend-plan", h.path "importsStd.lean", "--backend=lnir"] "supports only Init imports"
  ends "hybrid" [command, "--backend=hybrid"] 1 "end of file"
  ends "lake-llvm" [command, "--backend=lake-llvm"] 1 "end of file"
  for backend in ["--backend=hybrid", "--backend=lake-llvm"] do
    ends s!"says, {backend}" [h.path "says.lean", backend] 7 "" "X\n"
    ends s!"unreadBool, {backend}" [h.path "unreadBool.lean", backend] 1 "end of file"
  -- Constants that the compiler made for a closed term are no start-up work. A user's constant with such a name is refused for the name.
  let scan := "@[inline] def scan (l : List String) : Nat × UInt32 := Id.run do\n" ++
    "  let mut m : UInt32 := 1\n  let mut p := 0\n  for s in l do\n    m := m + 1\n    p := p + s.length\n  return (p, m)\n" ++
    "def go (l : List String) : Nat × UInt32 := scan l\n"
  IO.FS.writeFile (h.path "boxed.lean") (program scan)
  let plan ← cli ["backend-plan", h.path "boxed.lean", "--backend=hybrid"]
  unless plan.exitCode == 0 && !has plan.stdout "_boxed__const_" do h.fail s!"boxed: {plan.stdout}, {plan.stderr}"
  IO.FS.writeFile (h.path "boxedMacro.lean") (program ("macro \"gen\" : command => `(\n" ++ scan ++ ")\ngen\n"))
  let plan ← cli ["backend-plan", h.path "boxedMacro.lean", "--backend=hybrid"]
  unless plan.exitCode == 0 && !has plan.stdout "_boxed__const_" do h.fail s!"boxedMacro: {plan.stdout}, {plan.stderr}"
  IO.FS.writeFile (h.path "taken.lean") (program (scan ++ slow "scan._closed_0._boxed_const_9"))
  for backend in ["--backend=lnir", "--backend=hybrid"] do
    stops s!"taken, {backend}" ["backend-plan", h.path "taken.lean", backend] "has a name that Lean's compiler gives to parts"
  -- From a compiled module, whose attributes are those of an import. Importing it runs `[init]`, so these do nothing there.
  for (name, src, want) in [
      ("Quiet", program "initialize bad 1\n", some init),
      ("QuietModule", program "initialize bad 1\n" "module\n", some init),
      ("Builtin", program "@[builtin_init] private def act : IO Unit := bad 3\n" "module\n", some builtin),
      ("Honest", program "", none),
      ("ClosedTerm", program "@[noinline] def less (x : UInt32) : UInt32 := x - 5\n@[noinline] def mk (y : UInt32) : UInt32 := y + less 8\n", none),
      ("ClosedName", program (slow "my_closed_set"), some constant),
      ("ClosedNumber", program (slow "none._closed_0") "module\n", some constant)] do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let olean ← IO.Process.output { cmd := h.lean, args := #["-o", h.path s!"{name}.olean", h.path s!"{name}.lean", s!"--root={h.dir}"] }
    unless olean.exitCode == 0 do h.fail s!"{name}: {olean.stderr}{olean.stdout}"
    match want with
    | some want => stops name ["build-exe", "--from-olean", name, "--backend=lnir", "-o", h.path "out"] want
    | none => ends name ["--from-olean", name, "--backend=lnir"] 7 ""

end LeanNative.Tests.StartupAction
