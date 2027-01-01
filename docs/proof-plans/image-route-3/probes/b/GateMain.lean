import ImageGate
import LeanNative.Driver.KernelBase

/-! `gate LIB TABLE FN THM DIGEST DIGEST_CHECK DIR`: the product's gate with the statement step of `ImageGate.lean`. It prints the verdict, the time and the
most memory it had. -/

open LeanNative.Replace LeanNative.Driver

def memory : IO String := do
  let lines := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
  return (lines.find? (·.startsWith "VmHWM")).getD ""

unsafe def main (args : List String) : IO UInt32 := do
  let [lib, table, fn, thm, want, wantCheck, dir] := args | throw (.userError "usage")
  let (toolchain, manifest) := KernelBase.recorded
  IO.FS.createDirAll dir
  let file := (dir : System.FilePath) / "manifest.tsv"
  IO.FS.writeFile file manifest
  let t0 ← IO.monoMsNow
  let r ← Gate.answer (Gate.check (ImageGate.computes (some want) (some wantCheck) `Main dir) { toolchain, lib, manifest := file, table, fn, thm } dir)
  let took := (← IO.monoMsNow) - t0
  match r with
  | .ok a => IO.println s!"ACCEPTED {fn}: {a.k.size} bytes, mask {a.k.mask}, meaning of {a.k.constants} constants"
  | .error e => IO.println s!"REFUSED {e}"
  IO.println s!"  {took} ms, {← memory}"
  return if r matches .ok _ then 0 else 1
