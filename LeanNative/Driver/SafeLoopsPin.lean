import Lean.Elab.Term
import LeanNative.Transform.SafeLoops

/-! # The one `.olean` of the safe loops that this compiler accepts

`Transform/SafeLoops.lean` is compiled with the compiler, and the digest of its `.olean` is recorded here while the
compiler is built. `load` takes the file of this name beside the compiler, never one that `LEAN_PATH` or the project
holds, and reads it only if it has that digest. A build that cannot record a digest accepts no file. -/

namespace LeanNative.Driver.SafeLoops
open Lean

/-- The module with safe, proved replacements for the library's loops. -/
def moduleName : Name := `LeanNative.Transform.SafeLoops

/-- The flag that leaves the library's loops alone. -/
abbrev offFlag := "--no-safe-loops"

/-- `/usr/bin/sha256sum` by absolute path with an empty environment. -/
def sha256 (file : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "/usr/bin/sha256sum", args := #["--", file.toString], inheritEnv := false }
  let digest := (out.stdout.take 64).copy
  unless out.exitCode == 0 && digest.length == 64 && digest.all Char.isHexDigit do
    throw <| .userError s!"no digest of {file}"
  return digest

/-- The constant `n` that is private to Lean's module `m`: two of the compiler's tables have no public name. -/
elab "private_of% " m:ident n:ident : term => return mkConst (mkPrivateNameCore m.getId n.getId)

elab "record_safe_loops%" : term => do
  return toExpr (← try sha256 (← findOLean moduleName) catch _ => pure "")

/-- The digest of the `.olean` that was compiled with this compiler. -/
def recorded : String := record_safe_loops%

/-- Where that file lies: in the build this program comes from. -/
def artifact : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no library beside the compiler")
  return modToFilePath (build / "lib" / "lean") moduleName "olean"

/-- The declarations in `file`, or why they are refused. The digest is that of a private copy, and the copy is read. -/
def load (file : System.FilePath) : IO (Except String ModuleData) := do
  let bytes ← try IO.FS.readBinFile file catch _ => return .error "the compiler's own module is missing"
  let dir ← IO.FS.createTempDir
  try
    let own := dir / "SafeLoops.olean"
    IO.FS.writeBinFile own bytes
    unless recorded != "" && (← sha256 own) == recorded do return .error "the compiler's own module has changed"
    return .ok (← readModuleData own).1
  finally IO.FS.removeDirAll dir

end LeanNative.Driver.SafeLoops
