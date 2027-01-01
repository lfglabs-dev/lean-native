import ImageGate
import LeanNative.Driver.KernelBase

/-! `base-gate LIB TABLE FN THM DIGEST DIR`: the other form of the statement step. `LIB/ImageLibrary.olean`, with the digest DIGEST, is part of the
gate's base, so the statement and the theorems for the class are not checked again for each program. The steps are those of `Gate.check`, in its order, with one more file
in the base; what `check` only needs for `BASE` messages and for its result is left out. -/

open Lean LeanNative.Replace LeanNative.Driver Gate

def memory : IO String := do
  let lines := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
  return (lines.find? (·.startsWith "VmHWM")).getD ""

unsafe def check (digest : String) (manifest : System.FilePath) (a : Args) (dir : System.FilePath) : G (ImageGate.Code × Nat × Nat) := do
  let fn ← constName "--fn" a.fn
  let thm ← constName "--thm" a.thm
  let memo ← IO.mkRef {}
  let files ← findBase a
  let files := { files := files.files.push (`ImageLibrary, false, "ImageLibrary.olean"), names := files.names.insert `ImageLibrary : BaseFiles }
  let lines ← baseLines (← readTsv "manifest" manifest)
  let lines := { lines with digest := lines.digest.insert (false, "ImageLibrary.olean") digest }
  let mods ← loadTable memo a.table files.names.contains dir
  let t0 ← IO.monoMsNow
  let base ← loadBase a files lines (dir / "base")
  let t1 ← IO.monoMsNow
  let u ← rebuildAll memo base mods
  checkConstants base u fn thm
  replayUser base u
  let k ← ImageGate.computes none none `Main dir base u fn thm
  checkAttributes memo base u mods fn
  return (k, t1 - t0, (← IO.monoMsNow) - t1)

unsafe def main (args : List String) : IO UInt32 := do
  let [lib, table, fn, thm, digest, dir] := args | throw (.userError "usage")
  let (toolchain, manifest) := KernelBase.recorded
  IO.FS.createDirAll dir
  let file := (dir : System.FilePath) / "manifest.tsv"
  IO.FS.writeFile file manifest
  let t0 ← IO.monoMsNow
  let r ← Gate.answer (check digest file { toolchain, lib, manifest := file, table, fn, thm } dir)
  let took := (← IO.monoMsNow) - t0
  match r with
  | .ok (k, load, rest) => IO.println s!"ACCEPTED {fn}: {k.size} bytes, mask {k.mask}; base loaded in {load} ms, the rest {rest} ms"
  | .error e => IO.println s!"REFUSED {e}"
  IO.println s!"  {took} ms, {← memory}"
  return if r matches .ok _ then 0 else 1
