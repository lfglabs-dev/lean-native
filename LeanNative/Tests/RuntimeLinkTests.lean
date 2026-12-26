import LeanNative.Tests.StockCodegenPrograms

/-! How `build-exe` links the Lean runtime: from the static libraries, as stock Lean does, but from
`libleanshared` for a program whose import closure has a toolchain module outside `Init` and `Std`.
Such a program can interpret Lean code, which finds compiled functions by symbol name; in a static link
stock Lean needs `supportInterpreter` for that. The link does not see the caller's environment. -/
namespace LeanNative.Tests.RuntimeLink
open LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- Runtime calls, big numbers, `Std` and a task. -/
def plain := "
import Std.Data.HashMap
def main (args : List String) : IO Unit := do
  let mut m : Std.HashMap Nat Nat := {}
  for i in [0:40] do m := m.insert (i % 3) (m.getD (i % 3) 0 + i * 2 ^ 70)
  let t ← IO.asTask (pure args.length)
  IO.println s!\"{m.getD 1 0} {← IO.ofExcept t.get}\"
"

/-- Elaborates a file whose `#eval` calls `IO.getRandomBytes`, found by its symbol name, in a program
    that imports `imported`. -/
def interprets (imported : String) := s!"
import {imported}
open Lean Elab
def main (args : List String) : IO Unit := do
  initSearchPath args.head!
  unsafe enableInitializersExecution
  let env ← importModules #[\{ module := `Init }] \{} (loadExts := true)
  let src := \"#eval do let b ← IO.getRandomBytes 3; return b.size\"
  let st ← IO.processCommands (Parser.mkInputContext src \"x\") \{} (Command.mkState env \{} \{})
  for m in st.commandState.messages.toList do IO.print (← m.toString)
"

/-- Variables that `clang` reads, each set to break the link if it got them: an extra argument, a
    linker of the caller's and libraries of the caller's. -/
private def callerEnv (h : Harness) : IO (Array (String × Option String)) := do
  let bad := h.dir / "caller"
  IO.FS.createDirAll bad
  for f in ["ld.lld", "libInit.a", "libleanrt.a", "libc.so"] do
    IO.FS.writeFile (bad / f) "not what it claims to be"
  IO.setAccessRights (bad / "ld.lld") { user := { read := true, write := true, execution := true } }
  return #[("LEAN_CC", some "/does/not/exist"), ("CCC_OVERRIDE_OPTIONS", some "+-lln_no_such_library"),
    ("COMPILER_PATH", some bad.toString), ("LIBRARY_PATH", some bad.toString)]

run_cmd withHarness fun h => do
  let root := (← resolveLeanSysroot).toString
  let h := { h with env := h.env ++ (← callerEnv h) }
  for (name, src, arg, expected, static) in
      [ ("Plain", plain, "x", "291606130317200591945728 1\n", true)
      , ("Interprets", interprets "Lean", root, "3\n", false)
      -- `Lean` is reached through `Lake`: the program names no module of `Lean` to initialize.
      , ("ThroughLake", interprets "Lake.Load.Lean.Elab", root, "3\n", false) ] do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let r ← h.build [h.path s!"{name}.lean"] name
    if r.exitCode.toNat != 0 then throw <| IO.userError s!"{name}: {r.stderr}"
    h.printsAs name name expected arg
    unless System.Platform.isOSX do
      let needed ← IO.Process.run { cmd := "ldd", args := #[h.path name] }
      if decide ((needed.splitOn "libleanshared").length > 1) == static then
        h.fail s!"{name}: want static={static}, linked with {needed}"

end LeanNative.Tests.RuntimeLink
