import Lean
/-! `Forge.lean <dir with the .olean files> <out>`: files with a name that the toolchain's compiler knows, or with a false claim in an extension entry. -/
open Lean
unsafe def entries (ext : Name) (f : Array EnvExtensionEntry → Array EnvExtensionEntry) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, es) => if n == ext then (n, f es) else (n, es) }
  else { d with entries := d.entries.push (ext, f #[]) }
/-- No entry of `ext`, which has some. -/
unsafe def without (ext : Name) (d : ModuleData) : ModuleData :=
  if d.entries.any fun (n, es) => n == ext && !es.isEmpty then entries ext (fun _ => #[]) d else panic! s!"no entries of {ext}"
/-- The file does not say that `f` has code. -/
unsafe def noCode (f : Name) : ModuleData → ModuleData := entries Compiler.LCNF.baseExt.name
  (·.filter fun e => (unsafeCast e : Compiler.LCNF.Decl .pure).name != f)
/-- Another name for the definition `f`, in the constants alone. -/
def called (f g : Name) (d : ModuleData) : ModuleData :=
  let name (n : Name) := if n == f then g else n
  let term (e : Expr) := e.replace fun | .const n us => if n == f then some (.const g us) else none | _ => none
  let val (v : ConstantVal) : ConstantVal := { v with name := name v.name, type := term v.type }
  { d with
    constNames := d.constNames.map name
    constants := d.constants.map fun
      | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := term v.value, all := v.all.map name }
      | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := term v.value, all := v.all.map name }
      | c => c }
/-- The trees of names beside the lists, as Lean writes them. -/
def trees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }
def safety (s : DefinitionSafety) (f : Name) (d : ModuleData) : ModuleData :=
  { d with constants := d.constants.map fun | .defnInfo v => .defnInfo (if v.name == f then { v with safety := s, hints := .opaque } else v) | c => c }
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "Forge.lean <dir> <out>")
  initSearchPath (← findSysroot)
  for (file, name, f) in ([
    ("Taken", "honest_taken", id),
    ("Taken", "no_code", noCode `victim),
    ("Taken", "no_code_main", noCode `main),
    ("Taken", "taken", called `victim `List.lengthTR._redArg),
    ("Taken", "taken_boxed", called `victim `Nat.add._boxed),
    ("Spec", "spec", id),
    ("World", "world", id),
    ("RecName", "rec_name", id),
    ("Unsafe", "unsafe_source", id),
    ("Every", "honest_every", id),
    ("Every", "projection_foreign", entries projectionFnInfoExt.name (·.push (unsafeCast (`two, ({ ctorName := `Nat.succ, numParams := 0, i := 0, fromClass := false } : ProjectionFunctionInfo))))),
    ("Every", "projection_nowhere", entries projectionFnInfoExt.name (·.push (unsafeCast (`two, ({ ctorName := `no.such, numParams := 0, i := 0, fromClass := false } : ProjectionFunctionInfo))))),
    ("Every", "missing_inline", without Compiler.inlineAttrs.ext.name),
    ("Every", "missing_reducibility", without reducibilityCoreExt.name),
    ("Every", "missing_specialize", without Compiler.specializeAttr.ext.name),
    ("Every", "missing_nospecialize", without Compiler.nospecializeAttr.ext.name),
    ("Every", "missing_weakSpecialize", without Compiler.weakSpecializeAttr.ext.name),
    ("Every", "missing_neverExtract", without neverExtractAttr.ext.name),
    ("Every", "missing_instance", without Meta.instanceExtension.ext.name),
    ("Every", "missing_class", without classExtension.name),
    ("Every", "missing_position", without declRangeExt.name),
    ("Every", "missing_matcher", without Meta.Match.Extension.extension.name),
    ("Every", "missing_projection", without projectionFnInfoExt.name),
    ("Every", "missing_csimp", without Compiler.CSimp.ext.ext.name),
    ("Every", "missing_implemented_by", without Compiler.implementedByAttr.ext.name),
    -- what Lean never leaves in a file, and an `unsafe` definition
    ("Direct", "honest_direct", id),
    ("Direct", "direct_partial", safety .partial `main ∘ safety .partial `count),
    ("Direct", "direct_partial_main", safety .partial `main),
    ("Direct", "direct_unsafe", safety .unsafe `main ∘ safety .unsafe `count),
    ("Scoped", "scoped", id),
    ("Taken", "names_extra", fun d => { d with extraConstNames := d.extraConstNames.push `victim }),
    ("Taken", "names_extra_init", fun d => { d with extraConstNames := d.extraConstNames.push `Nat.add }),
    ("Taken", "names_extra_nowhere", fun d => { d with extraConstNames := d.extraConstNames.push `no.such })
    ] : List (String × String × (ModuleData → ModuleData))) do
    let d := (← readModuleData ((src : System.FilePath) / s!"{file}.olean")).1
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main (trees (f d))
  -- lists and trees of names that do not say the same
  let d := (← readModuleData ((src : System.FilePath) / "Taken.olean")).1
  for (name, d) in [
    ("names_other", trees { d with constNames := d.constNames.map fun n => if n == `victim then `other else n }),
    ("names_fewer", trees { d with constNames := d.constNames.pop }),
    ("names_tree", { d with constTrie? := some (.ofArrays d.constNames d.constants.reverse) }),
    ("names_tree_fewer", { d with constTrie? := some (.ofArrays d.constNames.pop d.constants.pop) }),
    ("names_extra_tree", { d with extraConstTrie? := some (.ofNames (d.extraConstNames.push `victim)) }),
    ("names_no_tree", { d with constTrie? := none })] do
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main d
