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

private def init := "has the attribute [init]"
private def builtin := "has the attribute [builtin_init]"
private def constant := "(nullary_or_closed_const)"

/-- Name, source and the reason. The compiler before this check built all of them for `lnir` but `prints` and `plain`. -/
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
  ("moduleFile", program "initialize bad 3\n" "module\n", init),
  ("plain", program (slow "my_set"), constant),
  ("closedName", program (slow "my_closed_set"), constant),
  ("initName", program (slow "a___init_b"), constant)]

/-- Nothing to do at start-up, so these still build. `import Std` is no such program: `lnir` refuses every import but `Init`. -/
private def honest : List (String × String) := [
  ("honest", program ""),
  ("importsInit", program "" "import Init\n"),
  ("honestModule", program "" "module\n")]

private def has (text part : String) : Bool := part.isEmpty || (text.splitOn part).length > 1

private def reason {α : Type} (act : IO α) : IO (Option String) := do
  try discard act; return none catch e => return some (toString e)

run_cmd withHarness fun h => do
  for (name, src, want) in refused do
    let file := h.path s!"{name}.lean"
    IO.FS.writeFile file src
    let got ← reason (classifyAndEmitSource file .lnir (strict := true))
    unless got.any (fun e => has e "--backend=lnir fail-closed" && has e want) do h.fail s!"{name}: want {want}, got {got}"
    if let some e ← reason (classifyAndEmitSource file .hybrid (strict := true)) then h.fail s!"{name}: hybrid refuses it: {e}"
  let cli (args : List String) : IO IO.Process.Output := IO.FS.withTempDir fun tmp => IO.Process.output {
    cmd := h.lean, args := (["--run", h.path "Cli.lean"] ++ args).toArray, env := h.env.push ("TMPDIR", some tmp.toString) }
  let ends (label : String) (input : List String) (code : UInt32) (err : String) : IO Unit := do
    let r ← cli (["build-exe"] ++ input ++ ["-o", h.path "out"])
    if r.exitCode != 0 then h.fail s!"{label}: {r.stderr}" else
      let run ← IO.Process.output { cmd := h.path "out", args := #["a", "b"] }
      unless run.exitCode == code && has run.stderr err do h.fail s!"{label}: exit {run.exitCode}, {run.stderr}"
  let stops (label : String) (args : List String) (want : String) : IO Unit := do
    let r ← cli args
    unless r.exitCode != 0 && has r.stderr want do h.fail s!"{label}: want {want}, got exit {r.exitCode}, {r.stderr}"
  for (name, src) in honest do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    ends name [h.path s!"{name}.lean", "--backend=lnir"] 7 ""
  IO.FS.writeFile (h.path "throws.lean") ((program "").replace "return len args 5" "do bad 3; return len args 5")
  ends "throws" [h.path "throws.lean", "--backend=lnir"] 1 "end of file"
  -- No backend given is `lnir`. The actions do run where the build does not refuse them.
  let command := h.path "command.lean"
  stops "default" ["build-exe", command, "-o", h.path "out"] init
  stops "plan" ["backend-plan", command, "--backend=lnir"] init
  ends "hybrid" [command, "--backend=hybrid"] 1 "end of file"
  ends "lake-llvm" [command, "--backend=lake-llvm"] 1 "end of file"
  -- Constants that the compiler made for a closed term are no start-up work. A user's constant is, also with such a name.
  IO.FS.writeFile (h.path "boxed.lean") (program ("@[inline] def scan (l : List String) : Nat × UInt32 := Id.run do\n" ++
    "  let mut m : UInt32 := 1\n  let mut p := 0\n  for s in l do\n    m := m + 1\n    p := p + s.length\n  return (p, m)\n" ++
    "def go (l : List String) : Nat × UInt32 := scan l\n" ++ slow "scan._closed_0._boxed_const_9"))
  let plan ← cli ["backend-plan", h.path "boxed.lean", "--backend=hybrid"]
  let boxed := (plan.stdout.splitOn "\"").eraseDups.filter (has · "___boxed__const__")
  unless plan.exitCode == 0 && boxed == ["l_scan___closed__0___boxed__const__9"] do h.fail s!"boxed: {boxed}, {plan.stderr}"
  -- From a compiled module, whose attributes are those of an import. Importing it runs `[init]`, so these do nothing there.
  for (name, src, want) in [
      ("Quiet", program "initialize bad 1\n", some init),
      ("QuietModule", program "initialize bad 1\n" "module\n", some init),
      ("Builtin", program "@[builtin_init] private def act : IO Unit := bad 3\n" "module\n", some builtin),
      ("Honest", program "", none)] do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let olean ← IO.Process.output { cmd := h.lean, args := #["-o", h.path s!"{name}.olean", h.path s!"{name}.lean", s!"--root={h.dir}"] }
    unless olean.exitCode == 0 do h.fail s!"{name}: {olean.stderr}{olean.stdout}"
    match want with
    | some want => stops name ["build-exe", "--from-olean", name, "--backend=lnir", "-o", h.path "out"] want
    | none => ends name ["--from-olean", name, "--backend=lnir"] 7 ""

end LeanNative.Tests.StartupAction
