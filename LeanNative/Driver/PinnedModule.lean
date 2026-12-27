import Lean

/-! # A module that is compiled with this compiler (`LeanNative/Driver/PinnedModule.lean`)

The digest of its `.olean`, and what its attributes say, are recorded while the compiler is built. `load` takes the file
of that name beside the compiler, never one that `LEAN_PATH` or the project holds, and reads it only if it has that
digest. A build that cannot record a digest accepts no file. -/

namespace LeanNative.Driver
open Lean Compiler

/-- `/usr/bin/sha256sum` by absolute path with an empty environment. -/
def sha256 (file : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "/usr/bin/sha256sum", args := #["--", file.toString], inheritEnv := false }
  let digest := (out.stdout.take 64).copy
  unless out.exitCode == 0 && digest.length == 64 && digest.all Char.isHexDigit do
    throw <| .userError s!"no digest of {file}"
  return digest

elab "record_digest% " m:ident : term => do
  return toExpr (← try sha256 (← findOLean m.getId) catch _ => pure "")

deriving instance ToExpr for InlineAttributeKind
deriving instance ToExpr for Meta.Match.DiscrInfo
deriving instance ToExpr for Meta.Match.AltParamInfo

/-- What the attributes in that module say about its declarations. -/
structure Notes where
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
    inlined := inlineAttrs.ext.getModuleEntries env i
    specialized := specializeAttr.ext.getModuleEntries env i } : Notes)

/-- A module that was compiled with this compiler. -/
structure PinnedModule where
  moduleName : Name
  /-- The digest of its `.olean`. -/
  recorded : String
  /-- Its attributes, read by Lean when this compiler was built: the `.olean` holds them untyped. -/
  notes : Notes

/-- Where that file lies: in the build this program comes from. -/
def PinnedModule.artifact (pin : PinnedModule) : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no library beside the compiler")
  return modToFilePath (build / "lib" / "lean") pin.moduleName "olean"

/-- The declarations in `file`, or why they are refused. The digest is that of a private copy, and the copy is read. -/
def PinnedModule.loadFrom (pin : PinnedModule) (file : System.FilePath) : IO (Except String ModuleData) := do
  let bytes ← try IO.FS.readBinFile file catch _ => return .error "the compiler's own module is missing"
  let dir ← IO.FS.createTempDir
  try
    let own := dir / "Pinned.olean"
    IO.FS.writeBinFile own bytes
    unless pin.recorded != "" && (← sha256 own) == pin.recorded do return .error "the compiler's own module has changed"
    return .ok (← readModuleData own).1
  finally IO.FS.removeDirAll dir

/-- The declarations of the module beside the compiler, or why they are refused. -/
def PinnedModule.load (pin : PinnedModule) : IO (Except String ModuleData) := do pin.loadFrom (← pin.artifact)

/-- `n` and what it needs of `own`, every constant after those it mentions. A path from one constant to another meets
    each at most once, so the number of constants is enough for `depth`. -/
private def visit (own : NameMap ConstantInfo) (depth : Nat) (n : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  let depth + 1 := depth | return
  let some info := own.find? n | return
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  -- the code of a recursive definition is that of this partner
  visit own depth (mkUnsafeRecName n)
  for m in info.getUsedConstantsAsSet do visit own depth m
  modify fun s => (s.1, s.2.push info)

private def toDeclaration : ConstantInfo → CoreM Declaration
  | .defnInfo v => return if v.safety matches .safe then .defnDecl v else .mutualDefnDecl [v]
  | .thmInfo v => return .thmDecl v
  | .opaqueInfo v => return .opaqueDecl v
  | c => throwError "unexpected kind of declaration: {c.name}"

/-- What `own` declares privately, under a name that no file can declare. Lean gives the helpers of a proof the same private
    name in every module, and an environment has room for one such name in all that is not imported. -/
private def unlikeAny (own : NameMap ConstantInfo) (n : Name) : Name :=
  if isPrivateName n && own.contains n then .num `LeanNative._pinned 0 ++ n else n

private def renamed (f : Name → Name) (info : ConstantInfo) : ConstantInfo :=
  let on (e : Expr) := e.replace fun | .const n us => some (.const (f n) us) | _ => none
  match info with
  | .defnInfo v => .defnInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | .thmInfo v => .thmInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | .opaqueInfo v => .opaqueInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | c => c

/-- Whether Lean's own library declares `n`. -/
private def ofLibrary (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => [`Init, `Std, `Lean].contains env.header.moduleNames[i]!.getRoot

/-- Adds `roots` and what they need of `d`, each checked by the kernel, and compiles them. -/
def addPinned (d : ModuleData) (notes : Notes) (roots : Array Name) : CoreM Unit := do
  let own : NameMap ConstantInfo := d.constants.foldl (fun m c => m.insert c.name c) {}
  let (_, needed, infos) := (roots.forM (visit own (d.constants.size + 1))).run ({}, #[])
  -- helpers that Lean made here for a definition of the library, and made there too
  let there (info : ConstantInfo) : CoreM Bool := do
    let some old := (← getEnv).find? info.name | return false
    unless ofLibrary (← getEnv) info.name && old.type == info.type && old.value? == info.value? do
      throwError "{info.name} is declared already"
    return true
  let infos ← infos.filterM fun info => return !(← there info)
  let name := unlikeAny own
  let infos := infos.map (renamed name)
  for info in infos do
    let decl ← toDeclaration info
    match (← getEnv).addDeclCore 0 defaultMaxRecDepth.toUSize decl none with
    | .ok env => setEnv env
    | .error e => throwKernelException e
  let mut env ← getEnv
  for (n, numParams, numDiscrs, altInfos, uElimPos?, discrInfos) in notes.matchers do
    if needed.contains n then
      env := Meta.Match.Extension.addMatcherInfo env (name n) { numParams, numDiscrs, altInfos, uElimPos?, discrInfos, overlaps := {} }
  for (n, kind) in notes.inlined do
    if needed.contains n then env := inlineAttrs.ext.addEntry (asyncDecl := name n) env (name n, kind)
  for (n, args) in notes.specialized do
    if needed.contains n then env ← ofExcept (specializeAttr.setParam env (name n) args)
  setEnv env
  for info in infos do
    if (info matches .defnInfo _ && (isUnsafeRecName? info.name).isNone) || infos.any (·.name == mkUnsafeRecName info.name) then
      LCNF.main #[info.name] {}

end LeanNative.Driver
