import Lean.Elab.Command
import LeanNative.Driver.ReplaceGate
import LeanNative.Transform.Replace.Kernel

/-! # The base of the replacement gate, as it was when this compiler was built

The gate compares the files of `Init`, `Std` and `Kernel` with these digests, so a base that changed since then is
refused, wherever `PATH` or `LEAN_PATH` point. A build that cannot record them gives an empty manifest, which accepts
nothing. -/

namespace LeanNative.Driver.KernelBase
open Lean Elab Term LeanNative.Replace

/-- The toolchain that elaborates this file, and a manifest line for each base file. -/
def record : IO (String × String) := do
  let some bin := (← IO.appPath).parent | throw (.userError "no toolchain")
  let some toolchain := bin.parent | throw (.userError "no toolchain")
  let olean ← findOLean Gate.kernelMod
  let mut lib := olean
  for _ in Gate.kernelMod.components do lib := lib.parent.getD lib
  let a : Gate.Args := { toolchain, lib, manifest := "", table := "", fn := "", thm := "" }
  let files := (← Gate.findBase a).files
  let root (t : Bool) := if t then Gate.sysLib a else lib
  let ds ← Gate.digests (files.map fun (_, t, rel) => root t / rel)
  let lines := (files.zip ds).map fun ((_, t, rel), d) => s!"{d}\t{if t then "T" else "L"}\t{rel}\n"
  return (toolchain.toString, String.join lines.toList)

elab "record_base%" : term => do
  let (toolchain, manifest) ← try record catch _ => pure ("", "")
  return toExpr (toolchain, manifest)

/-- Root of the toolchain and text of the manifest. -/
def recorded : String × String := record_base%

end LeanNative.Driver.KernelBase
