import Lean
import LeanNative.Transform.SafeLoops

/-! # The one `.olean` of the safe loops that this compiler accepts

`Transform/SafeLoops.lean` is compiled with the compiler, and the digest of its `.olean` is recorded here while the
compiler is built. `load` takes the file of this name beside the compiler, never one that `LEAN_PATH` or the project
holds, and reads it only if it has that digest. A build that cannot record a digest says so and accepts no file. -/

namespace LeanNative.Driver.SafeLoops
open Lean Compiler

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
  let file ← findOLean moduleName
  unless ← file.pathExists do throwError "{file} is missing: build {moduleName} first"
  try return toExpr (← sha256 file) catch e =>
    logWarning m!"this compiler will build every program without the safe loops: {e.toMessageData}"
    return toExpr ""

deriving instance ToExpr for CSimp.Entry
deriving instance ToExpr for InlineAttributeKind
deriving instance ToExpr for Meta.Match.DiscrInfo
deriving instance ToExpr for Meta.Match.AltParamInfo

/-- What the attributes in that module say about its declarations. -/
structure Notes where
  /-- The `@[csimp]` theorems. -/
  rules : Array CSimp.Entry
  /-- Parameters, matched values, alternatives, universe and matched values again, of every matcher. -/
  matchers : Array (Name × Nat × Nat × Array Meta.Match.AltParamInfo × Option Nat × Array Meta.Match.DiscrInfo)
  inlined : Array (Name × InlineAttributeKind)
  specialized : Array (Name × Array Nat)
  /-- The instances, all `implicit_reducible`. -/
  instances : Array Name
  deriving ToExpr

elab "record_notes%" : term => do
  let env ← getEnv
  let some i := env.getModuleIdx? moduleName | throwError "{moduleName} is not imported"
  let matchers ← (Meta.Match.Extension.extension.getModuleEntries env i).mapM fun ⟨n, m⟩ => do
    unless m.overlaps.map.isEmpty do throwError "{n}: overlapping alternatives are not recorded"
    return (n, m.numParams, m.numDiscrs, m.altInfos, m.uElimPos?, m.discrInfos)
  let instances := (env.header.moduleData[i]!.constNames).filter (Meta.isInstanceCore env)
  for n in instances do
    unless (← getReducibilityStatus n) matches .implicitReducible do throwError "{n} is not implicit_reducible"
  return toExpr ({
    matchers, instances
    rules := (CSimp.ext.ext.getModuleEntries env i).filterMap fun | .global e => some e | _ => none
    inlined := inlineAttrs.ext.getModuleEntries env i
    specialized := specializeAttr.ext.getModuleEntries env i } : Notes)

/-- The digest of the `.olean` that was compiled with this compiler. -/
def recorded : String := record_safe_loops%

/-- Its attributes, read by Lean when this compiler was built: the `.olean` holds them untyped. -/
def notes : Notes := record_notes%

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
