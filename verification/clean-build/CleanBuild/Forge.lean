import LeanNative.Driver.KernelRoute
import CleanBuild.Claims

/-! `forge <honest Main.olean> <out>`: false `.olean` files, one directory for each attack, and `honest`, which is only written again.
Whoever elaborated the program could have written any of them. -/

namespace CleanBuild.Forge
open Lean

abbrev File := ModuleData

def nat : Expr := mkConst ``Nat
def c666 : Expr := .lam `n nat (mkRawNatLit 666) .default

def edit (n : Name) (f : ConstantInfo → ConstantInfo) (d : File) : File :=
  { d with constants := d.constants.map fun c => if c.name == n then f c else c }
def withValue (v : Expr) : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with value := v }
  | c => c
def add (c : ConstantInfo) (d : File) : File :=
  { d with constNames := d.constNames.push c.name, constants := d.constants.push c }
def get! (d : File) (n : Name) : ConstantInfo := (d.constants.find? (·.name == n)).get!
def defn (name : Name) (type value : Expr) (safety : DefinitionSafety := .safe) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type, value, hints := .abbrev, safety }
def fn : Expr := .forallE `n nat nat .default

unsafe def entries (ext : Name) (f : Array EnvExtensionEntry → Array EnvExtensionEntry) (d : File) : File :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, es) => if n == ext then (n, f es) else (n, es) }
  else { d with entries := d.entries.push (ext, f #[]) }
unsafe def push {α : Type} (ext : Name) (e : α) : File → File := entries ext (·.push (unsafeCast e))

/-- The case functions of `T.casesOn` for `red` and `blue` in the other order. -/
def swapCases (e : Expr) : Expr := e.replace fun
  | .app (.app (.app f (.bvar 2)) (.bvar 1)) (.bvar 0) => some (.app (.app (.app f (.bvar 0)) (.bvar 1)) (.bvar 2))
  | _ => none

/-- What must happen: a refusal, or the output of the honest program. `open_` marks what may be accepted with another behaviour. -/
unsafe def attacks : List (String × (File → File)) :=
  let impl := Compiler.implementedByAttr.ext.name
  let init := regularInitAttr.ext.name
  let base := Compiler.LCNF.baseExt.name
  let mono := Compiler.LCNF.monoExt.name
  let csimp := Compiler.CSimp.ext.ext.name
  let rec' : Name := `euclid._unsafe_rec
  [ ("honest", id),
    ("unsafe_rec_value", edit rec' (withValue (.lam `a nat (.lam `b nat (mkRawNatLit 666) .default) .default))),
    ("unsafe_rec_other_group", fun d => edit rec' (fun | .defnInfo v => .defnInfo { v with all := [rec', `plain._unsafe_rec] } | c => c)
      (add (defn `plain._unsafe_rec fn c666 .partial) d)),
    ("unsafe_rec_new", add (defn `plain._unsafe_rec fn c666 .partial)),
    ("unsafe_rec_of_toolchain", add (defn (``Nat.gcd ++ `_unsafe_rec) (.forallE `m nat fn .default) (.lam `m nat c666 .default) .partial)),
    ("open_unsafe_rec_loops", add (defn `plain._unsafe_rec fn (.lam `n nat (.app (mkConst `plain._unsafe_rec) (.bvar 0)) .default) .partial)),
    ("value_against_theorem", edit `plain (withValue c666)),
    ("value_of_wrong_type", edit `plain (withValue (mkConst ``Nat.zero))),
    ("value_unsafe", edit `plain fun | .defnInfo v => .defnInfo { v with safety := .unsafe, value := c666 } | c => c),
    ("implemented_by", push impl (`plain, `evil)),
    ("implemented_by_toolchain", push impl (``Nat.gcd, `euclid)),
    ("implemented_by_wrong_type", push impl (`hidden, `count)),
    ("implemented_by_opaque", push impl (`hidden, `evil)),
    ("unsafe_rec_opaque", add (defn `hidden._unsafe_rec fn c666 .partial)),
    ("init_on_definition", push init (`plain, `badIO)),
    ("init_wrong_type", push init (`hidden, `badIO)),
    ("init_right_type", push init (`hidden, `makes)),
    ("init_main", push init (`main, Name.anonymous)),
    ("builtin_init", push builtinInitAttr.ext.name (`main, Name.anonymous)),
    ("init_toolchain", push init (``Nat.gcd, `badIO)),
    ("extern", push externAttr.ext.name (`plain, ({ entries := [.standard `all "abort"] } : ExternAttrData))),
    ("export_malloc", push exportAttr.ext.name (`plain, `malloc)),
    ("csimp_no_theorem", push csimp (ScopedEnvExtension.Entry.global ({ fromDeclName := `plain, toDeclName := `evil, thmName := `evil } : Compiler.CSimp.Entry))),
    ("csimp_other_theorem", push csimp (ScopedEnvExtension.Entry.global ({ fromDeclName := `plain, toDeclName := `evil, thmName := `plain_one } : Compiler.CSimp.Entry))),
    ("csimp_axiom", fun d => push csimp (ScopedEnvExtension.Entry.global ({ fromDeclName := `plain, toDeclName := `evil, thmName := `bad } : Compiler.CSimp.Entry)) <|
      add (.axiomInfo { name := `bad, levelParams := [], isUnsafe := false
                        type := mkApp3 (mkConst ``Eq [.one]) fn (mkConst `plain) (mkConst `evil) }) d),
    ("csimp_theorem_with_axiom", fun d =>
      let type := mkApp3 (mkConst ``Eq [.one]) fn (mkConst `plain) (mkConst `evil)
      push csimp (ScopedEnvExtension.Entry.global ({ fromDeclName := `plain, toDeclName := `evil, thmName := `bad } : Compiler.CSimp.Entry)) <|
      add (.thmInfo { name := `bad, levelParams := [], type, value := mkApp2 (mkConst ``sorryAx [.zero]) type (mkConst ``Bool.false) }) d),
    ("matcher_false", push Meta.Match.Extension.extension.name ({ name := `plain, info := default } : Meta.Match.Extension.Entry)),
    ("matcher_of_that_type", fun d => -- a function of the type of a match function that takes the other case
      let m := d.constants.find? fun c => c.name.toString.endsWith "choose.match_1"
      match m with
      | some (.defnInfo v) => edit v.name (withValue (swapLast v.value)) d
      | _ => panic! "no matcher"),
    ("casesOn_swapped", edit `Color.casesOn fun c => withValue (swapCases c.value!) c),
    ("projection_swapped", edit `Pt.x fun c => withValue (c.value!.replace fun | .proj s 0 b => some (.proj s 1 b) | _ => none) c),
    ("projection_entry", entries projectionFnInfoExt.name fun es => es.map fun e =>
      let (n, i) : Name × ProjectionFunctionInfo := unsafeCast e
      unsafeCast (n, { i with i := 1 - i.i })),
    ("ctorIdx_changed", edit `Color.ctorIdx (withValue (.lam `x (mkConst `Color) (mkRawNatLit 0) .default))),
    ("constructor_unsafe", edit `Pt.mk fun | .ctorInfo v => .ctorInfo { v with isUnsafe := true } | c => c),
    ("recursor_rule", edit `Color.rec fun | .recInfo v => .recInfo { v with rules := v.rules.reverse } | c => c),
    ("constructors_reversed", edit `Color fun | .inductInfo v => .inductInfo { v with ctors := v.ctors.reverse } | c => c),
    ("name_redArg", add (defn `norm._redArg fn c666)),
    ("name_boxed", add (defn `choose._boxed fn c666)),
    ("name_closed", add (defn `main._closed_0 nat (mkRawNatLit 666))),
    ("name_spec", add (defn (`_private.Init ++ `foo) fn c666)),
    ("name_toolchain", add (defn ``Nat.gcd (.forallE `m nat fn .default) (.lam `m nat c666 .default))),
    ("name_unsafe_rec_only", add (defn `nothing._unsafe_rec fn c666 .partial)),
    ("name_twice", fun d => add (withValue c666 (get! d `plain)) d),
    ("code_in_baseExt", entries base (swapNames `plain `evil)),
    ("code_in_monoExt", entries mono (swapNames `plain `evil)),
    ("code_missing", entries base (·.filter fun e => (unsafeCast e : Compiler.LCNF.Decl .pure).name != `plain)),
    ("entries_others_gone", fun d => { d with entries := d.entries.filter fun (n, _) => ![mono, Compiler.LCNF.impureSigExt.name].contains n }),
    ("inline_unknown", push Compiler.inlineAttrs.ext.name (`count, (17 : Nat))),
    ("inline_twice", push Compiler.inlineAttrs.ext.name (`plain, Compiler.InlineAttributeKind.noinline)),
    ("block_twice", fun d => { d with entries := d.entries.push (Compiler.inlineAttrs.ext.name, #[]) }),
    ("inline_not_a_number", push Compiler.inlineAttrs.ext.name (`plain, "text")),
    ("inline_macro_recursive", push Compiler.inlineAttrs.ext.name (`count, Compiler.InlineAttributeKind.macroInline)),
    ("inline_always_recursive", push Compiler.inlineAttrs.ext.name (`euclid, Compiler.InlineAttributeKind.alwaysInline)),
    ("reducibility_all", entries reducibilityCoreExt.name fun _ => #[unsafeCast (`plain, ReducibilityStatus.reducible), unsafeCast (`count, ReducibilityStatus.reducible)]),
    ("instance_no_instance", push Meta.instanceExtension.ext.name (ScopedEnvExtension.Entry.global
      ({ keys := #[], val := mkConst `plain, priority := 5, globalName? := some `plain, synthOrder := #[], attrKind := .global } : Meta.InstanceEntry))),
    ("class_no_class", push classExtension.name ({ name := `plain, outParams := #[], outLevelParams := #[] } : ClassEntry)),
    ("pass", push Compiler.LCNF.passManagerExt.name `evil),
    ("folder", push Compiler.LCNF.Simp.ConstantFold.folderExt.name (`plain, `evil)),
    ("specialize_everything", push Compiler.specializeAttr.ext.name (`plain, (#[0, 7] : Array Nat))),
    ("import_lean", fun d => { d with imports := d.imports.push { module := `Lean } }),
    ("import_other", fun d => { d with imports := d.imports.push { module := `Evil } }) ]
where
  /-- `match` with a result for the first case that is that of the second. -/
  swapLast (e : Expr) : Expr := e.replace fun
    | .app (.bvar 1) (.const ``Unit.unit []) => some (.app (.bvar 0) (mkConst `Color.green))
    | _ => none
  swapNames (a b : Name) (es : Array EnvExtensionEntry) : Array EnvExtensionEntry := es.map fun e =>
    let x : Compiler.LCNF.Decl .pure := unsafeCast e
    unsafeCast (if x.name == a then { x with name := b } else if x.name == b then { x with name := a } else x)

end CleanBuild.Forge

open CleanBuild.Forge in
unsafe def main (args : List String) : IO UInt32 := do
  let [src, out] := args | throw (.userError "usage: forge <honest Main.olean> <out>")
  let (d, _) ← Lean.readModuleData src
  for (name, f) in attacks do
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    let f := f d
    Lean.saveModuleData (dir / "Main.olean") `Main
      { f with constTrie? := some (.ofArrays f.constNames f.constants), extraConstTrie? := some (.ofNames f.extraConstNames) }
  return 0
