import LeanNative.Driver.ReplaceGate
import CleanBuild.Hidden
import Lean.Elab.PreDefinition

/-! What the extension entries of a user's `.olean` claim. The process that wrote them ran code of the user, so each is a
claim and no fact. This file only reads them; `Clean.lean` decides which are used, and how.

An entry is read by a cast, as in the gate (`ReplaceGate.replaced`): a file whose bytes have another shape than Lean's own
type can crash the process or show it wrong data. Names, strings and numbers are built again. -/

namespace CleanBuild
open Lean LeanNative.Replace.Gate

structure Claims where
  /-- steer the optimizer or the order, and nothing else -/
  inline : Array (Name × Nat) := #[]
  reducibility : Array (Name × Nat) := #[]
  specialize : Array (Name × Array Nat) := #[]
  tags : Array (Name × Name) := #[]
  instances : Array (Name × Nat) := #[]
  classes : Array Name := #[]
  /-- which functions have code: a wrong claim leaves code out, and what needs it does not compile -/
  compiled : Array Name := #[]
  /-- line and column of the end -/
  position : Array (Name × Nat × Nat) := #[]
  /-- made again, or checked against the constants -/
  matchers : Array Name := #[]
  /-- projection, constructor, index, whether of a class -/
  projections : Array (Name × Name × Nat × Bool) := #[]
  csimp : Array Name := #[]
  /-- change what a name means in the program -/
  implementedBy : Array (Name × Name) := #[]
  init : Array (Name × Name) := #[]
  builtinInit : Array (Name × Name) := #[]
  exports : Array (Name × Name) := #[]
  /-- refused whenever there is one: the extension and how many -/
  refused : Array (Name × Nat) := #[]
  /-- not read at all -/
  ignored : Array (Name × Nat) := #[]

/-- Attributes without a parameter that the compiler asks for. -/
def tagNames : List Name := [Compiler.nospecializeAttr.ext.name, Compiler.weakSpecializeAttr.ext.name, neverExtractAttr.ext.name]

/-- Extensions through which a module adds to the compiler itself, or gives a function another body or calling convention. -/
def refusedNames : List Name := [externAttr.ext.name, Compiler.LCNF.passManagerExt.name,
  Compiler.LCNF.Simp.ConstantFold.folderExt.name, (hidden% Lean.Compiler.LCNF.ToImpure Lean.Compiler.LCNF.taggedReturnAttr : TagAttribute).ext.name]

unsafe def readClaims (d : ModuleData) : R Claims := do
  let mut c : Claims := {}
  let names (es : Array EnvExtensionEntry) : R (Array Name) := (unsafeCast es : Array Name).mapM (reName ·)
  let pairs (es : Array EnvExtensionEntry) : R (Array (Name × Name)) :=
    (unsafeCast es : Array (Name × Name)).mapM fun (a, b) => return (← reName a, ← reName b)
  -- a constructor without fields is a small number at run time
  let kinds (es : Array EnvExtensionEntry) : R (Array (Name × Nat)) :=
    (unsafeCast es : Array (Name × Nat)).mapM fun (a, k) => return (← reName a, reNat k)
  for (ext, es) in d.entries do
    if es.isEmpty then continue
    let ext ← reName ext
    if ext == Compiler.inlineAttrs.ext.name then c := { c with inline := ← kinds es }
    else if ext == reducibilityCoreExt.name then c := { c with reducibility := ← kinds es }
    else if ext == Compiler.specializeAttr.ext.name then
      let es ← (unsafeCast es : Array (Name × Array Nat)).mapM fun (n, a) => return (← reName n, a.map reNat)
      c := { c with specialize := es }
    else if tagNames.contains ext then
      c := { c with tags := c.tags ++ (← names es).map (·, ext) }
    else if ext == Meta.instanceExtension.ext.name then
      for e in (unsafeCast es : Array (ScopedEnvExtension.Entry Meta.InstanceEntry)) do
        let e := match e with | .global e => e | .scoped _ e => e
        if let some n := e.globalName? then c := { c with instances := c.instances.push (← reName n, reNat e.priority) }
    else if ext == classExtension.name then
      c := { c with classes := ← (unsafeCast es : Array ClassEntry).mapM fun e => reName e.name }
    else if ext == declRangeExt.name then
      let es ← (unsafeCast es : Array (Name × DeclarationRanges)).mapM fun (n, r) =>
        return (← reName n, reNat r.range.endPos.line, reNat r.range.endPos.column)
      c := { c with position := es }
    else if ext == Meta.Match.Extension.extension.name then
      c := { c with matchers := ← (unsafeCast es : Array Meta.Match.Extension.Entry).mapM fun e => reName e.name }
    else if ext == Compiler.LCNF.baseExt.name then
      c := { c with compiled := (← (unsafeCast es : Array (Compiler.LCNF.Decl .pure)).mapM fun d => reName d.name) }
    else if ext == projectionFnInfoExt.name then
      let es ← (unsafeCast es : Array (Name × ProjectionFunctionInfo)).mapM fun (n, i) =>
        return (← reName n, ← reName i.ctorName, reNat i.i, i.fromClass)
      c := { c with projections := es }
    else if ext == Compiler.CSimp.ext.ext.name then
      let es ← (unsafeCast es : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry)).mapM fun e =>
        reName (match e with | .global e => e | .scoped _ e => e).thmName
      c := { c with csimp := es }
    else if ext == Compiler.implementedByAttr.ext.name then c := { c with implementedBy := ← pairs es }
    else if ext == regularInitAttr.ext.name then c := { c with init := ← pairs es }
    else if ext == builtinInitAttr.ext.name then c := { c with builtinInit := ← pairs es }
    else if ext == exportAttr.ext.name then c := { c with exports := ← pairs es }
    else if refusedNames.contains ext then c := { c with refused := c.refused.push (ext, es.size) }
    else c := { c with ignored := c.ignored.push (ext, es.size) }
  return c

end CleanBuild
