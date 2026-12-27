/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# `build-exe --lto=thin`: the default, the toolchain probe, the symbol checks and the two compiles

The symbol checks read the machine code of `stock.o` and `lnir.o`. Each mutant puts the forbidden symbol
into one of the two objects and must be refused by the check itself, before the link.
-/

namespace LeanNative.Tests.ThinLto

open LeanNative.IR LeanNative.Driver LeanNative.Driver.BuildExe

private def require (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"ThinLTO: {what}"

private def linux : Bool := !System.Platform.isOSX

-- thin only for a hybrid build from source, and only where the toolchain can
run_cmd do
  let host := TargetArch.hostDefault
  -- the toolchain that `lean-toolchain` names has a `clang` on Linux; one without it uses `off`
  let can := linux && (← ((← resolveLeanSysroot) / "bin" / "clang").pathExists)
  require "probe" ((← canFatLto host) == can)
  require "hybrid" ((← defaultLtoMode .hybrid host false) == if can then "thin" else "off")
  require "lnir" ((← defaultLtoMode .lnir host false) == "off")
  require "lake-llvm" ((← defaultLtoMode .lakeLlvm host false) == "off")
  require "--from-olean" ((← defaultLtoMode .hybrid host true) == "off")
  require "macOS" ((← defaultLtoMode .hybrid .macosArm64 false) == "off")
  require "policy of thin" ((← policyLtoMode .hybrid "thin" host) == if can then "thin+stock" else "thin")
  require "policy of thin without stock.o" ((← policyLtoMode .lnir "thin" host) == "thin")
  for mode in [.hybrid, .lnir] do
    require "policy of off" ((← policyLtoMode mode "off" host) == "off")

-- the probe answers from what the tools do
run_cmd do
  let clang := ((← resolveLeanSysroot) / "bin" / "clang").toString
  require "no compiler" !(← fatLtoLinks "/nonexistent/clang")
  unless linux do return
  require "bundled clang" (← fatLtoLinks clang)
  require "GNU ld" !(← fatLtoLinks clang #["-fuse-ld=bfd"])
  -- both link without an error and without using bitcode
  require "no bitcode in the object" !(← fatLtoLinks clang #["-fno-lto"])
  require "bitcode not used" !(← fatLtoLinks clang #["-Wl,--no-fat-lto-objects"])
  -- the linker may drop unused functions and symbol names without reading bitcode
  require "unused sections dropped" !(← fatLtoLinks clang #["-fno-lto", "-ffunction-sections", "-Wl,--gc-sections"])
  require "equal functions merged" !(← fatLtoLinks clang #["-fno-lto", "-Wl,--icf=all"])
  require "no symbol names" !(← fatLtoLinks clang #["-fno-lto", "-Wl,-s"])

-- an object that defines nothing is an error, not a pass, also when it is a fat LTO object
run_cmd do
  unless linux do return
  let clang := ((← resolveLeanSysroot) / "bin" / "clang").toString
  IO.FS.withTempDir fun dir => do
    for (name, src) in [("some", "int f(void) { return 1; }"), ("none", "extern int g(void);")] do
      IO.FS.writeFile (dir / s!"{name}.c") src
      let _ ← runCheckedCmd clang (fatLtoFlags ++ #["-c", "-O3", (dir / s!"{name}.c").toString, "-o",
        (dir / s!"{name}.o").toString])
    require "fat object" ((← machineSymbols clang (dir / "some.o").toString true false).contains ("T", "f"))
    let accepted ← try
        let _ ← machineSymbols clang (dir / "none.o").toString true false
        pure true
      catch _ => pure false
    require "an object without definitions was accepted" !accepted

private def stockC : String :=
  "#include <lean/lean.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  s!"extern uint64_t {sampleScalarDecl.name}(uint64_t, uint64_t);\n" ++
  "LEAN_EXPORT lean_object* initialize_Main(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }\n" ++
  "LEAN_EXPORT lean_object* _lean_main(void) {\n" ++
  s!"  printf(\"%d\\n\", (int){sampleScalarDecl.name}(8, 50)); exit(7);\n}\n"

-- a definition that `stripOverriddenCDefs` does not see
private def duplicate : String :=
  s!"void duplicate(void) __asm__(\"{sampleScalarDecl.name}\");\nvoid duplicate(void) \{}\n"

/-- For `--backend=lnir` the module holds a `_lean_main` instead; the refusal comes before it is linked. -/
private def decl (mode : BackendMode) : LNIR0.Decl :=
  if mode == .lnir then
    { sampleScalarDecl with name := "_lean_main", params := sampleScalarDecl.params.take 1, body := .ret 0 }
  else sampleScalarDecl

/-- The error of the build, or `""`. -/
private def build (dir : System.FilePath) (lto stock leak : String) (mode : BackendMode := .hybrid)
    (text? : Option String := none) (runtime? : Option RuntimeArtifact := none) : IO String := do
  let mod : LNIR0.Module := { moduleName := "Main", decls := [decl mode] }
  let summary : BackendDeclSummary := { name := (decl mode).name, proved := true, compiledNative := true }
  let recp ← IO.ofExcept (planBackendDispatch mode "Main" [summary] lto)
  let some ll := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? mod TargetArch.hostDefault
    | throw <| IO.userError "ThinLTO: not lowered"
  try
    let _ ← buildExecutableFromClassified mod recp stock (dir / "exe").toString
      (ltoMode := lto) (preEmittedLLVM? := some (text?.getD (ll ++ leak))) (runtime? := runtime?)
    return ""
  catch e => return toString e

run_cmd do
  IO.FS.withTempDir fun dir => do
    for lto in ["off", "thin"] do
      let clean ← build dir lto stockC ""
      require s!"{lto}: {clean}" (clean == "")
      let out ← IO.Process.output { cmd := (dir / "exe").toString }
      require s!"{lto}, run: {out.exitCode} {out.stdout}{out.stderr}" (out.exitCode == 7 && out.stdout == "42\n")
      let dup ← build dir lto (stockC ++ duplicate) ""
      require s!"{lto}, duplicate: {dup}"
        ((dup.splitOn s!"stock.o still defines overridden symbol {sampleScalarDecl.name}").length == 2)
      for sym in ["_init_l_leak", "l_x___closed__0"] do
        let got ← build dir lto stockC s!"\ndefine void @{sym}() \{\n  ret void\n}\n"
        require s!"{lto}, {sym}: {got}"
          ((got.splitOn s!"forbidden init/closed symbol {sym} leaked into lnir.o").length == 2)
      -- `nm` marks an undefined weak symbol with `w`, and the link would accept it
      let weak ← build dir lto "" "\ndeclare extern_weak void @l_missing()\ndefine ptr @weakref() {\n  ret ptr @l_missing\n}\n" .lnir
      require s!"{lto}, weak: {weak}"
        ((weak.splitOn "references external stock-EmitC Lean symbol l_missing").length == 2)

-- `together` waits for both, also when one fails: it throws the error of the first and returns that of the second
run_cmd do
  let slow (done : IO.Ref Bool) (fails : Bool) : IO Nat := do
    IO.sleep 200
    done.set true
    if fails then throw <| IO.userError "slow" else return 1
  let quick (fails : Bool) : IO Nat := if fails then throw <| IO.userError "quick" else return 2
  for slowFirst in [true, false] do
    for slowFails in [true, false] do
      for quickFails in [true, false] do
        let done ← IO.mkRef false
        let both := if slowFirst then together (slow done slowFails) (quick quickFails)
          else together (quick quickFails) (slow done slowFails)
        let got := match ← both.toBaseIO with
          | .ok (a, .ok b) => s!"{a}{b}"
          | .ok (a, .error e) => s!"{a} {e}"
          | .error e => s!"thrown {e}"
        let slowGot := if slowFails then "slow" else "1"
        let quickGot := if quickFails then "quick" else "2"
        let (first, second) := if slowFirst then (slowGot, quickGot) else (quickGot, slowGot)
        let firstFails := if slowFirst then slowFails else quickFails
        let secondFails := if slowFirst then quickFails else slowFails
        let want := if firstFails then s!"thrown {first}" else if secondFails then s!"{first} {second}" else first ++ second
        require s!"together {slowFirst} {slowFails} {quickFails}: {got}" (got == want)
        require s!"together {slowFirst} {slowFails} {quickFails}: did not wait" (← done.get)

-- `together` runs both at the same time: each ends only after it has seen the other start
run_cmd do
  let one ← IO.mkRef false
  let two ← IO.mkRef false
  let meet (mine other : IO.Ref Bool) : IO Bool := do
    mine.set true
    for _ in [0:3000] do
      if ← other.get then return true
      IO.sleep 10
    return false
  let (a, b) ← together (meet one two) (meet two one)
  require "together: one after the other" (a && (b matches .ok true))

-- `stock.o` and `lnir.o` are compiled at the same time. A failure leaves what it left when `stock.o` came first: no program,
-- and new LLVM text beside the program only if `stock.o` was compiled
run_cmd do
  IO.FS.withTempDir fun dir => do
    for lto in ["off", "thin"] do
      let badStock := stockC ++ "#error stock\n"
      let badLnir := "\ndefine void @broken(\n"
      let text := dir / "exe.lnir.ll"
      for (what, stock, leak, part, textKept) in [("stock.o", badStock, "", "error: stock", true),
          ("lnir.o", stockC, badLnir, "exe.lnir.ll:", false), ("both", badStock, badLnir, "error: stock", true)] do
        IO.FS.writeFile text "earlier"
        let got ← build dir lto stock leak
        require s!"{lto}, {what} fails: {got}" ((got.splitOn part).length > 1)
        require s!"{lto}, {what} fails: a program was written" !(← (dir / "exe").pathExists)
        let now ← IO.FS.readFile text
        require s!"{lto}, {what} fails: LLVM text {now}"
          (if textKept then now == "earlier" else (now.splitOn "define void @broken(").length == 2)

-- the symbols of both objects are read at the same time, but what is wrong with `stock.o` is reported first.
-- The runtime is compiled from its C text also where a prebuilt object is found: with that one `lnir.o` has no symbol (next test).
run_cmd do
  let runtime? := some (RuntimeArtifact.cSource (← resolveRuntimeCPath))
  IO.FS.withTempDir fun dir => do
    for lto in ["off", "thin"] do
      let nothing := some "declare void @nothing()\n"
      for (what, stock, part) in [("lnir.o", stockC, s!"expected exact T symbol {sampleScalarDecl.name}"),
          ("both", stockC ++ duplicate, s!"stock.o still defines overridden symbol {sampleScalarDecl.name}")] do
        let got ← build dir lto stock "" (text? := nothing) (runtime? := runtime?)
        require s!"{lto}, symbols of {what}: {got}" ((got.splitOn part).length == 2)

-- With a prebuilt `lean_native_rt.o`, `lnir.o` holds only the program. So a module that defines nothing leaves no symbol in it;
-- what is wrong with `stock.o` still comes first. The program's symbol table names the LLVM text by the file beside the program.
run_cmd do
  unless linux do return
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  IO.FS.withTempDir fun dir => do
    let obj := dir / "rt.o"
    let _ ← runCheckedCmd clang #["-c", "-O3", "-DNDEBUG", "-I", (sysroot / "include").toString,
      "-isystem", (sysroot / "include" / "clang").toString, (← resolveRuntimeCPath).toString, "-o", obj.toString]
    let runtime? := some (RuntimeArtifact.prebuiltObject obj)
    let clean ← build dir "off" stockC "" (runtime? := runtime?)
    require s!"prebuilt object: {clean}" (clean == "")
    let names ← runCheckedCmd "nm" #["-a", (dir / "exe").toString]
    require s!"prebuilt object, name of the text: {names}"
      ((names.splitOn " a exe.lnir.ll\n").length == 2 && (names.splitOn "stdin>").length == 1)
    let nothing := some "declare void @nothing()\n"
    for (what, stock, part) in [("lnir.o", stockC, "nm verification failed: no defined symbol in"),
        ("both", stockC ++ duplicate, s!"stock.o still defines overridden symbol {sampleScalarDecl.name}")] do
      let got ← build dir "off" stock "" (text? := nothing) (runtime? := runtime?)
      require s!"prebuilt object, symbols of {what}: {got}" ((got.splitOn part).length == 2)

/-- Runs `build-exe` with a toolchain whose `clang` first does `onTest`, in `dir`, when it is started for `fatLtoLinks`.
    The answer: exit code, output, how often that was, and what is left in the folder for temporary files. The build starts
    in `dir` with a relative `TMPDIR`. `oneCore`: it may use only the first core that is allowed here. -/
private def cli (dir : System.FilePath) (source onTest : String) (flags : Array String) (oneCore : Bool := false) :
    IO (UInt32 × String × Nat × Nat) := do
  let real ← resolveLeanSysroot
  let root := dir / "toolchain"
  let tmp := dir / "tmp"
  let _ ← runCheckedCmd "sh" #["-c", "rm -rf \"$2\" && mkdir -p \"$2/toolchain/bin\" \"$2/tmp\" && ln -s \"$1\"/* \"$2/toolchain\" 2> \"$2/ln\"; " ++
    "rm -f \"$2/toolchain/bin/bin\"; ln -s \"$1\"/bin/* \"$2/toolchain/bin\" && rm \"$2/toolchain/bin/clang\"",
    "sh", real.toString, dir.toString]
  let clang := (root / "bin" / "clang").toString
  IO.FS.writeFile clang (s!"#!/bin/sh\ncase \"$*\" in *callee.c*)\n  cd '{dir}' && echo test >> tests\n  {onTest}\n  cd - > /dev/null\nesac\n" ++
    s!"exec '{real / "bin" / "clang"}' \"$@\"\n")
  let _ ← runCheckedCmd "chmod" #["+x", clang]
  IO.FS.writeFile (dir / "main.lean") source
  -- the compiler runs from the modules this test was built against, so it needs no `lean-native` and never uses an old one
  IO.FS.writeFile (dir / "Cli.lean") "import LeanNative.Driver.Main\n"
  IO.FS.createDirAll (dir / "other")
  let here ← IO.currentDir
  let path := (← Lean.searchPathRef.get).map fun p => (here / p).toString
  let out ← IO.Process.output {
    cmd := "sh"
    cwd := dir
    args := #["-c", (if oneCore then "taskset -cp $(sed -n 's/^Cpus_allowed_list:[^0-9]*\\([0-9]*\\).*/\\1/p' /proc/self/status) $$ > /dev/null && " else "") ++
      "exec \"$0\" --run Cli.lean build-exe \"$@\"", (real / "bin" / "lean").toString, (dir / "main.lean").toString, "-o", (dir / "exe").toString] ++ flags
    env := #[("LEAN_SYSROOT", some root.toString), ("TMPDIR", some "tmp"), ("LEAN_NATIVE_TELEMETRY", some "off"),
      ("LEAN_PATH", some (":".intercalate path)), ("LEAN_NATIVE_RUNTIME_DIR", some (here / "runtime").toString),
      ("LEAN_NATIVE_CACHE_DIR", some (dir / "cache").toString)] }
  let tests ← if ← (dir / "tests").pathExists then pure (← IO.FS.lines (dir / "tests")).size else pure 0
  let moved := dir / "other" / "tmp"   -- where a relative `TMPDIR` leads after a change to `other`
  let mut left := (← tmp.readDir).size
  if ← moved.pathExists then left := left + (← moved.readDir).size
  return (out.exitCode, out.stdout ++ out.stderr, tests, left)

/-- A command that ends when the file `name` exists, or fails after 20 seconds. -/
private def waitsFor (name : System.FilePath) : String :=
  s!"for _ in [0:1000] do\n    if ← System.FilePath.pathExists {name.toString.quote} then return\n    IO.sleep 20\n" ++
  s!"  throw <| IO.userError \"no file\""

-- `build-exe` tests the toolchain while the file is elaborated, only if the answer is needed, and never ends before the test
run_cmd do
  unless linux do return
  IO.FS.withTempDir fun top => do
    let dir := (← IO.FS.realPath top) / "work"
    let hello := "def main : IO Unit := IO.println \"hello\"\n"
    -- each of the two ends only after it has seen the other start; a test that fails means `off`
    let meets := s!"#eval (do\n  IO.FS.writeFile {(dir / "elaborating").toString.quote} \"\"\n  {waitsFor (dir / "tests")} : IO Unit)\n"
    let sees := "i=0; until [ -e elaborating ]; do i=$((i+1)); [ $i -lt 1000 ] || exit 1; sleep 0.02; done"
    let one ← onOneCore
    let glibc ← Par.glibcHost
    -- the source file leaves the folder the build began in. The answer and the clean-up stay right, whenever the test runs
    let leaves := s!"  IO.Process.setCurrentDir {(dir / "other").toString.quote}\n"
    for (what, start, onTest, flags, oneCore, runs) in [
        ("during the test", s!"#eval (do\n  {waitsFor (dir / "tests")} : IO Unit)\n", "i=0; until [ -e left ]; do i=$((i+1)); [ $i -lt 1000 ] || exit 1; sleep 0.02; done",
          #["--backend=hybrid"], false, !one),
        ("before the test", "", "", #["--backend=hybrid"], true, true),
        ("before a refused parallel build", "", "", #["--backend=hybrid", "--enable-dataflow", "--dataflow-workers=4"], false, glibc)] do
      if runs then
        let source := s!"{start}#eval (do\n{leaves}  IO.FS.writeFile {(dir / "left").toString.quote} \"\" : IO Unit)\n"
        let (code, out, tests, left) ← cli dir (source ++ hello) onTest flags oneCore
        require s!"another folder {what}: {code} {tests} {left} {out}"
          (code == 0 && tests == 1 && left == 0 && (out.splitOn "\"lto_mode\":\"thin\"").length == 2)
    unless one do
      let (code, out, tests, left) ← cli dir (meets ++ hello) sees #["--backend=hybrid"]
      require s!"beside elaboration: {code} {tests} {left} {out}"
        (code == 0 && tests == 1 && left == 0 && (out.splitOn "\"lto_mode\":\"thin\"").length == 2)
      -- the source is refused while the test still runs
      let refused := s!"#eval (do\n  {waitsFor (dir / "tests")} : IO Unit)\n#eval (throw (IO.userError \"refused\") : IO Unit)\n"
      let (code, out, tests, left) ← cli dir (refused ++ hello) "sleep 2; echo > ended" #["--backend=hybrid"]
      require s!"refused source: {code} {tests} {left} {out}"
        (code == 1 && tests == 1 && left == 0 && (out.splitOn "refused").length > 1 && (← (dir / "ended").pathExists))
    -- on one core the test comes after elaboration; earlier it would fail here
    let slow := s!"#eval (do\n  IO.sleep 2000\n  IO.FS.writeFile {(dir / "elaborated").toString.quote} \"\" : IO Unit)\n"
    let (code, out, tests, left) ← cli dir (slow ++ hello) "[ -e elaborated ] || exit 1" #["--backend=hybrid"] (oneCore := true)
    require s!"one core: {code} {tests} {left} {out}"
      (code == 0 && tests == 1 && left == 0 && (out.splitOn "\"lto_mode\":\"thin\"").length == 2)
    -- the answer of the test decides
    let (code, out, tests, left) ← cli dir hello "exit 1" #["--backend=hybrid"]
    require s!"a toolchain that cannot: {code} {tests} {left} {out}"
      (code == 0 && tests == 1 && left == 0 && (out.splitOn "\"lto_mode\":\"off\"").length == 2)
    -- how often, and the exit code. `--backend=lnir` refuses `hello`; with `--lto=thin` the test has begun by then
    let sum := "def sum (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i =>\n  let x := UInt64.ofNat i\n  acc + x * x) 0\n" ++
      "def main (args : List String) : IO Unit := IO.println s!\"{sum args.length.toUInt64}\"\n"
    -- the last two need a host that `--dataflow-workers` accepts: one build is parallel, the other is refused and built without
    let all := [(hello, #["--backend=hybrid", "--lto=off"], 0, 0), (hello, #["--backend=hybrid", "--lto=thin"], 1, 0),
      (hello, #["--backend=hybrid", "--lto="], 0, 1), (hello, #["--backend=lnir"], 0, 1),
      (hello, #["--backend=lnir", "--lto=thin"], if one then 0 else 1, 1)] ++ if !glibc then [] else
      [(sum, #["--backend=hybrid", "--enable-dataflow", "--dataflow-workers=4"], 0, 0),
        (hello, #["--backend=hybrid", "--enable-dataflow", "--dataflow-workers=4"], 1, 0)]
    for (source, flags, want, exit) in all do
      let (code, out, tests, left) ← cli dir source "" flags
      require s!"{flags}: {code} {tests} {left} {out}" (code == exit && tests == want && left == 0)

end LeanNative.Tests.ThinLto
