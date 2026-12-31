import CleanBuild.Decode
import CleanBuild.Clean

/-! `check-decode <file.olean>…`: Lean's own reader and `Decode` give the same imports and constants, to the last binder name and
remark. Of the remarks that are syntax only the key is read: the value is emptied in Lean's constants first, and the names are printed. Of all
extension entries the names and the numbers are compared, and of those that `Claims.lean` uses the contents: every field that it takes
is the one that Lean gives, in the same order. -/

open Lean CleanBuild CleanBuild.Decode LeanNative.Replace.Gate

/-- The values of a remark that `remarks` replaces by an empty one. -/
def isDropped : DataValue → Bool | .ofSyntax _ => true | _ => false

def terms (c : ConstantInfo) : List Expr :=
  c.type :: (c.value? (allowOpaque := true)).toList ++ match c with | .recInfo r => r.rules.map (·.rhs) | _ => []

def dropped (c : ConstantInfo) : List Name := (terms c).flatMap fun e =>
  match e.find? fun | .mdata d _ => d.entries.any (isDropped ·.2) | _ => false with
  | some (.mdata d _) => d.entries.filter (isDropped ·.2) |>.map (·.1)
  | _ => []

partial def strip (e : Expr) : Expr := e.replace fun
  | .mdata d b => some (.mdata ⟨d.entries.map fun kv => if isDropped kv.2 then (kv.1, .ofSyntax .missing) else kv⟩ (strip b))
  | _ => none

def stripped (c : ConstantInfo) : ConstantInfo :=
  let val (v : ConstantVal) := { v with type := strip v.type }
  match c with
  | .axiomInfo v => .axiomInfo { v with toConstantVal := val v.toConstantVal }
  | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .quotInfo v => .quotInfo { v with toConstantVal := val v.toConstantVal }
  | .inductInfo v => .inductInfo { v with toConstantVal := val v.toConstantVal }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := val v.toConstantVal }
  | .recInfo v => .recInfo { v with toConstantVal := val v.toConstantVal, rules := v.rules.map fun r => { r with rhs := strip r.rhs } }

/-- What `readClaims` has to give, from Lean's own typed entries. The types are those with which Lean registers the extensions. -/
unsafe def typed (entries : Array (Name × Array EnvExtensionEntry)) : Claims := Id.run do
  let get (ext : Name) (α : Type) : Array α := unsafeCast (((entries.find? (·.1 == ext)).map (·.2)).getD #[])
  let inner {α : Type} : ScopedEnvExtension.Entry α → α | .global a => a | .scoped _ a => a
  let read := [Compiler.inlineAttrs.ext.name, reducibilityCoreExt.name, Compiler.specializeAttr.ext.name, Meta.instanceExtension.ext.name,
    classExtension.name, declRangeExt.name, Meta.Match.Extension.extension.name, Compiler.LCNF.baseExt.name, projectionFnInfoExt.name,
    Compiler.CSimp.ext.ext.name, Compiler.implementedByAttr.ext.name, exportAttr.ext.name] ++ tagNames
  return {
    inline := (get Compiler.inlineAttrs.ext.name (Name × Compiler.InlineAttributeKind)).map fun (n, k) => (n, match k with
      | .inline => 0 | .noinline => 1 | .macroInline => 2 | .inlineIfReduce => 3 | .alwaysInline => 4)
    reducibility := (get reducibilityCoreExt.name (Name × ReducibilityStatus)).map fun (n, k) => (n, match k with
      | .reducible => 0 | .semireducible => 1 | .irreducible => 2 | .implicitReducible => 3 | .instanceReducible => 4)
    specialize := get Compiler.specializeAttr.ext.name (Name × Array Nat)
    tags := entries.flatMap fun (e, _) => if tagNames.contains e then (get e Name).map (·, e) else #[]
    instances := (get Meta.instanceExtension.ext.name (ScopedEnvExtension.Entry Meta.InstanceEntry)).filterMap fun e =>
      (inner e).globalName?.map (·, (inner e).priority)
    classes := (get classExtension.name ClassEntry).map (·.name)
    compiled := (get Compiler.LCNF.baseExt.name (Compiler.LCNF.Decl .pure)).map (·.name)
    position := (get declRangeExt.name (Name × DeclarationRanges)).map fun (n, r) => (n, r.range.endPos.line, r.range.endPos.column)
    matchers := (get Meta.Match.Extension.extension.name Meta.Match.Extension.Entry).map (·.name)
    projections := (get projectionFnInfoExt.name (Name × ProjectionFunctionInfo)).map fun (n, i) => (n, i.ctorName, i.i, i.fromClass)
    csimp := (get Compiler.CSimp.ext.ext.name (ScopedEnvExtension.Entry Compiler.CSimp.Entry)).map fun e =>
      ((inner e).fromDeclName, (inner e).toDeclName, (inner e).thmName)
    implementedBy := get Compiler.implementedByAttr.ext.name (Name × Name)
    exports := get exportAttr.ext.name (Name × Name)
    others := entries.filterMap fun (e, es) => if read.contains e || es.isEmpty then none else some (e, es.size) }

/-- Every field of `Claims`, by its text: a field that is added to `Claims` and not here is an error of the pattern. -/
def fields : Claims → List (String × Array String)
  | ⟨inline, reducibility, specialize, tags, instances, classes, compiled, position, matchers, projections, csimp, implementedBy, exports, others⟩ =>
    let t {α : Type} [Repr α] (xs : Array α) : Array String := xs.map fun x => (repr x).pretty 1000000
    [("inline", t inline), ("reducibility", t reducibility), ("specialize", t specialize), ("tags", t tags), ("instances", t instances),
     ("classes", t classes), ("compiled", t compiled), ("position", t position), ("matchers", t matchers), ("projections", t projections),
     ("csimp", t csimp), ("implementedBy", t implementedBy), ("exports", t exports), ("others", t others)]

deriving instance BEq for Claims

unsafe def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut constants := 0
  let mut counts : Std.HashMap String Nat := {}
  for a in args do
    let (d, _) ← readModuleData a
    match module (← IO.FS.readBinFile a) with
    | .error e => IO.println s!"{a}: {e}"; bad := bad + 1
    | .ok (file, m, read) =>
      constants := constants + m.constants.size
      let mut same := d.isModule == m.isModule && d.imports == m.imports && d.constants.size == m.constants.size &&
        d.entries.map (fun (n, es) => (n, es.size)) == m.entries.map (fun (n, es) => (n, es.size))
      for x in d.constants, y in m.constants do
        let out := dropped x
        unless out.isEmpty do IO.println s!"{x.name}: syntax not read {out}"
        unless sameConst (if out.isEmpty then x else stripped x) y do
          IO.println s!"{a}: {x.name} is not the same"
          same := false
      match ((readClaims tagNames m).run file).run read with
      | .error e _ => IO.println s!"{a}: entries: {e}"; same := false
      | .ok c _ =>
        unless typed d.entries == c do same := false
        for (what, xs) in fields (typed d.entries), (_, ys) in fields c do
          counts := counts.insert what (counts.getD what 0 + xs.size)
          unless xs == ys do
            IO.println s!"{a}: entries of {what} are not the same"
            same := false
      unless same do IO.println s!"{a}: differs"; bad := bad + 1
  for (what, _) in fields {} do IO.println s!"entries of {what}: {counts.getD what 0} compared"
  IO.println s!"{args.length} files, {constants} constants, {bad} not the same"
  return if bad == 0 then 0 else 1
