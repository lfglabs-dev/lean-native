import Lean
import LeanNative.Transform.SafeLoops
import LeanNative.Transform.FlatLoops

/-! # The one `.olean` of the safe loops that this compiler accepts, and that of the flat loops

`Transform/SafeLoops.lean` and `Transform/FlatLoops.lean` are compiled with the compiler, and the digests of their
`.olean`s are recorded here while the compiler is built. `load` takes the file of this name beside the compiler, never one that `LEAN_PATH` or the project
holds, and reads it only if it has that digest. A build that cannot record a digest accepts no file. -/

namespace LeanNative.Driver.SafeLoops
open Lean Compiler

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

elab "record_digest% " m:ident : term => do
  return toExpr (← try sha256 (← findOLean m.getId) catch _ => pure "")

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
  deriving ToExpr

elab "record_notes% " m:ident : term => do
  let env ← getEnv
  let moduleName := m.getId
  let some i := env.getModuleIdx? moduleName | throwError "{moduleName} is not imported"
  let matchers ← (Meta.Match.Extension.extension.getModuleEntries env i).mapM fun ⟨n, m⟩ => do
    unless m.overlaps.map.isEmpty do throwError "{n}: overlapping alternatives are not recorded"
    return (n, m.numParams, m.numDiscrs, m.altInfos, m.uElimPos?, m.discrInfos)
  return toExpr ({
    matchers
    rules := (CSimp.ext.ext.getModuleEntries env i).filterMap fun | .global e => some e | _ => none
    inlined := inlineAttrs.ext.getModuleEntries env i
    specialized := specializeAttr.ext.getModuleEntries env i } : Notes)

/-- A module that was compiled with this compiler. -/
structure Pin where
  moduleName : Name
  /-- The digest of its `.olean`. -/
  recorded : String
  /-- Its attributes, read by Lean when this compiler was built: the `.olean` holds them untyped. -/
  notes : Notes

/-- The module with safe, proved replacements for the library's loops. -/
def safePin : Pin where
  moduleName := `LeanNative.Transform.SafeLoops
  recorded := record_digest% LeanNative.Transform.SafeLoops
  notes := record_notes% LeanNative.Transform.SafeLoops

/-- The module with the loops that pass their variables as arguments. -/
def flatPin : Pin where
  moduleName := `LeanNative.Transform.FlatLoops
  recorded := record_digest% LeanNative.Transform.FlatLoops
  notes := record_notes% LeanNative.Transform.FlatLoops

/-- Where that file lies: in the build this program comes from. -/
def Pin.artifact (pin : Pin) : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no library beside the compiler")
  return modToFilePath (build / "lib" / "lean") pin.moduleName "olean"

/-- The declarations in `file`, or why they are refused. The digest is that of a private copy, and the copy is read. -/
def Pin.loadFrom (pin : Pin) (file : System.FilePath) : IO (Except String ModuleData) := do
  let bytes ← try IO.FS.readBinFile file catch _ => return .error "the compiler's own module is missing"
  let dir ← IO.FS.createTempDir
  try
    let own := dir / "Loops.olean"
    IO.FS.writeBinFile own bytes
    unless pin.recorded != "" && (← sha256 own) == pin.recorded do return .error "the compiler's own module has changed"
    return .ok (← readModuleData own).1
  finally IO.FS.removeDirAll dir

/-- The declarations of the module beside the compiler, or why they are refused. -/
def Pin.load (pin : Pin) : IO (Except String ModuleData) := do pin.loadFrom (← pin.artifact)

end LeanNative.Driver.SafeLoops
