import LeanNative.Tests.StockCodegenPrograms

/-! How `build-exe` links the Lean runtime: from the static libraries, as stock Lean does, but from
`libleanshared` for a program that imports `Lean`. Such a program can interpret Lean code, which finds
compiled functions by symbol name; in a static link stock Lean needs `supportInterpreter` for that. -/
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

/-- Elaborates a file whose `#eval` calls `IO.getRandomBytes`, found by its symbol name. -/
def interprets := "
import Lean
open Lean Elab
def main (args : List String) : IO Unit := do
  initSearchPath args.head!
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let src := \"#eval do let b ← IO.getRandomBytes 3; return b.size\"
  let st ← IO.processCommands (Parser.mkInputContext src \"x\") {} (Command.mkState env {} {})
  for m in st.commandState.messages.toList do IO.print (← m.toString)
"

run_cmd withHarness fun h => do
  let root := (← resolveLeanSysroot).toString
  -- `LEAN_CC` belongs to stock `leanc` and must not reach the link.
  let h := { h with env := h.env.push ("LEAN_CC", some "/does/not/exist") }
  for (name, src, arg, expected, static) in
      [ ("Plain", plain, "x", "291606130317200591945728 1\n", true)
      , ("Interprets", interprets, root, "3\n", false) ] do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let r ← h.build [h.path s!"{name}.lean"] name
    if r.exitCode.toNat != 0 then throw <| IO.userError s!"{name}: {r.stderr}"
    h.printsAs name name expected arg
    unless System.Platform.isOSX do
      let needed ← IO.Process.run { cmd := "ldd", args := #[h.path name] }
      if decide ((needed.splitOn "libleanshared").length > 1) == static then
        h.fail s!"{name}: want static={static}, linked with {needed}"

/-! The symbol check sees the machine code of a fat LTO object, also where `nm` would read the bitcode, and an object
without symbols is an error, not a pass. -/
run_cmd withHarness fun h => do
  if System.Platform.isOSX then return
  let sysroot ← resolveLeanSysroot
  let clang := (sysroot / "bin" / "clang").toString
  for (name, src) in [("some", "int f(void) { return 1; }"), ("none", "")] do
    IO.FS.writeFile (h.path s!"{name}.c") src
    let _ ← runCheckedCmd clang #["-c", "-O3", "-flto=thin", "-ffat-lto-objects", h.path s!"{name}.c", "-o",
      h.path s!"{name}.o"]
  let syms ← machineSymbols sysroot (h.path "some.o") true #["--defined-only"] false
  unless syms.contains ("T", "f") do h.fail s!"fat object: {syms}"
  let empty ← try let _ ← machineSymbols sysroot (h.path "none.o") true #["--defined-only"] false; pure true
    catch _ => pure false
  if empty then h.fail "an object without symbols was accepted"

end LeanNative.Tests.RuntimeLink
