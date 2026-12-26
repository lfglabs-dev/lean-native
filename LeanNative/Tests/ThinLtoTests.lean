/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# `build-exe --lto=thin`: the default, the toolchain probe and the symbol checks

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
  require "bundled toolchain refused" (!linux || (← canFatLto host))
  require "hybrid" ((← defaultLtoMode .hybrid host false) == if ← canFatLto host then "thin" else "off")
  require "lnir" ((← defaultLtoMode .lnir host false) == "off")
  require "lake-llvm" ((← defaultLtoMode .lakeLlvm host false) == "off")
  require "--from-olean" ((← defaultLtoMode .hybrid host true) == "off")
  require "macOS" ((← defaultLtoMode .hybrid .macosArm64 false) == "off")
  require "policy of thin" (!linux || (← policyLtoMode "thin" host) != "thin")
  require "policy of off" ((← policyLtoMode "off" host) == "off")

-- the probe answers from what the tools do
run_cmd do
  let clang := ((← resolveLeanSysroot) / "bin" / "clang").toString
  require "no compiler" !(← fatLtoLinks "/nonexistent/clang")
  if linux then require "GNU ld" !(← fatLtoLinks clang #["-fuse-ld=bfd"])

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
  "#include <lean/lean.h>\n" ++
  "LEAN_EXPORT lean_object* initialize_Main(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }\n" ++
  "LEAN_EXPORT lean_object* _lean_main(void) { return lean_io_result_mk_ok(lean_box(0)); }\n"

-- a definition that `stripOverriddenCDefs` does not see
private def duplicate : String :=
  s!"void duplicate(void) __asm__(\"{sampleScalarDecl.name}\");\nvoid duplicate(void) \{}\n"

private def mod : LNIR0.Module := { moduleName := "Main", decls := [sampleScalarDecl] }

/-- The error of the build, or `""`. -/
private def build (dir : System.FilePath) (lto stock leak : String) : IO String := do
  let summary : BackendDeclSummary := { name := sampleScalarDecl.name, proved := true, compiledNative := true }
  let recp ← IO.ofExcept (planBackendDispatch .hybrid "Main" [summary] lto)
  let some (ll, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? mod TargetArch.hostDefault lto
    | throw <| IO.userError "ThinLTO: not lowered"
  try
    let _ ← buildExecutableFromClassified mod recp stock (dir / "exe").toString
      (ltoMode := lto) (preEmittedLLVM? := some (ll ++ leak))
    return ""
  catch e => return toString e

run_cmd do
  IO.FS.withTempDir fun dir => do
    for lto in ["off", "thin"] do
      let clean ← build dir lto stockC ""
      require s!"{lto}: {clean}" (clean == "")
      let dup ← build dir lto (stockC ++ duplicate) ""
      require s!"{lto}, duplicate: {dup}"
        ((dup.splitOn s!"stock.o still defines overridden symbol {sampleScalarDecl.name}").length == 2)
      for sym in ["_init_l_leak", "l_x___closed__0"] do
        let got ← build dir lto stockC s!"\ndefine void @{sym}() \{\n  ret void\n}\n"
        require s!"{lto}, {sym}: {got}"
          ((got.splitOn s!"forbidden init/closed symbol {sym} leaked into lnir.o").length == 2)

end LeanNative.Tests.ThinLto
