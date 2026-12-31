import CleanBuild.Decode
import CleanBuild.Hidden
import Lean.Elab.PreDefinition

/-! What the extension entries of a user's `.olean` claim. The process that wrote them ran code of the user, so each is a
claim and no fact. This file only reads them; `Clean.lean` decides which are used, and how. The entries that are read go through
`Decode`, so an entry of another shape is refused. -/

namespace CleanBuild
open Lean Decode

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

def readClaims (d : Decode.Module) : D Claims := do
  let mut c : Claims := {}
  let kind : Obj → D Nat | .small n => pure n | _ => throw "a small number was expected"
  let pair (o : Obj) : D (Name × Obj) := do let xs ← ctor o 0 2; return (← name xs[0]!, xs[1]!)
  let names (es : Array Obj) : D (Array Name) := es.mapM fun e => name e
  let pairs (es : Array Obj) : D (Array (Name × Name)) := es.mapM fun e => do let (a, b) ← pair e; return (a, ← name b)
  let kinds (es : Array Obj) : D (Array (Name × Nat)) := es.mapM fun e => do let (a, k) ← pair e; return (a, ← kind k)
  -- an entry of an extension with scopes: whether it holds everywhere or in a namespace does not matter here
  let inner (o : Obj) : D Obj := do
    match ← tagOf o with
    | 0 => return (← ctor o 0 1)[0]!
    | _ => return (← ctor o 1 2)[1]!
  for (ext, es) in d.entries do
    if es.isEmpty then continue
    if ext == Compiler.inlineAttrs.ext.name then c := { c with inline := ← kinds es }
    else if ext == reducibilityCoreExt.name then c := { c with reducibility := ← kinds es }
    else if ext == Compiler.specializeAttr.ext.name then
      let es ← es.mapM fun e => do let (n, a) ← pair e; return (n, ← (← array a).mapM nat)
      c := { c with specialize := es }
    else if tagNames.contains ext then
      c := { c with tags := c.tags ++ (← names es).map (·, ext) }
    else if ext == Meta.instanceExtension.ext.name then
      for e in es do
        let xs ← ctor (← inner e) 0 5 1
        if let some n ← option xs[3]! then c := { c with instances := c.instances.push (← name n, ← nat xs[2]!) }
    else if ext == classExtension.name then
      c := { c with classes := ← es.mapM fun e => do name (← ctor e 0 3)[0]! }
    else if ext == declRangeExt.name then
      let es ← es.mapM fun e => do
        let (n, r) ← pair e
        let range ← ctor (← ctor r 0 2)[0]! 0 4
        let stop ← ctor range[2]! 0 2
        return (n, ← nat stop[0]!, ← nat stop[1]!)
      c := { c with position := es }
    else if ext == Meta.Match.Extension.extension.name then
      c := { c with matchers := ← es.mapM fun e => do return (← pair e).1 }
    else if ext == Compiler.LCNF.baseExt.name then
      -- a function: its signature first, the name first in that
      let es ← es.mapM fun e => do
        let .at off := (← ctor e 0 3 1)[0]! | throw "a signature was expected"
        name (← ref off (off + 8))
      c := { c with compiled := es }
    else if ext == projectionFnInfoExt.name then
      let es ← es.mapM fun e => do
        let (n, i) ← pair e
        let xs ← ctor i 0 3 1
        return (n, ← name xs[0]!, ← nat xs[2]!, ← flag i 3)
      c := { c with projections := es }
    else if ext == Compiler.CSimp.ext.ext.name then
      c := { c with csimp := ← es.mapM fun e => do name (← ctor (← inner e) 0 3)[2]! }
    else if ext == Compiler.implementedByAttr.ext.name then c := { c with implementedBy := ← pairs es }
    else if ext == regularInitAttr.ext.name then c := { c with init := ← pairs es }
    else if ext == builtinInitAttr.ext.name then c := { c with builtinInit := ← pairs es }
    else if ext == exportAttr.ext.name then c := { c with exports := ← pairs es }
    else if refusedNames.contains ext then c := { c with refused := c.refused.push (ext, es.size) }
    else c := { c with ignored := c.ignored.push (ext, es.size) }
  return c

end CleanBuild
