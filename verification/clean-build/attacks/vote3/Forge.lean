import Lean
/-! `Forge.lean <dir with Group.olean, Dummy.olean, Body.olean, Start.olean, Marks.olean, Names.olean> <out>`: the files of the third vote on the design. -/
open Lean
def nat : Expr := mkConst ``Nat
def fn : Expr := .forallE `n nat nat .default
def c666 : Expr := .lam `n nat (mkRawNatLit 666) .default
def defn (name : Name) (all : List Name) (safety : DefinitionSafety) (value := c666) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type := fn, value, hints := .opaque, safety, all }
def add (cs : Array ConstantInfo) (d : ModuleData) : ModuleData :=
  { d with constNames := d.constNames ++ cs.map (·.name), constants := d.constants ++ cs }
unsafe def entries (ext : Name) (f : Array EnvExtensionEntry → Array EnvExtensionEntry) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, es) => if n == ext then (n, f es) else (n, es) }
  else { d with entries := d.entries.push (ext, f #[]) }
unsafe def push {α : Type} (ext : Name) (e : α) : ModuleData → ModuleData := entries ext (·.push (unsafeCast e))
/-- `g` has code no more, and these have. -/
unsafe def code (names : List Name) : ModuleData → ModuleData := entries Compiler.LCNF.baseExt.name fun es =>
  let decls : Array (Compiler.LCNF.Decl .pure) := unsafeCast es
  let g := (decls.find? (·.name == `g)).get!
  unsafeCast (decls.filter (·.name != `g) ++ (names.map fun n => { g with name := n }).toArray)
unsafe def place (n : Name) (line : Nat) : ModuleData → ModuleData := push declRangeExt.name
  (n, ({ range := { pos := ⟨line, 0⟩, charUtf16 := 0, endPos := ⟨line, 1⟩, endCharUtf16 := 1 }, selectionRange := default } : DeclarationRanges))
partial def rename : Expr → Expr
  | .lam _ t b i => .lam (.num `_hyg 1) (rename t) (rename b) i
  | .forallE _ t b i => .forallE (.num `_hyg 1) (rename t) (rename b) i
  | .app f a => .app (rename f) (rename a)
  | .mdata d e => .mdata d (rename e)
  | e => e
/-- The trees of names beside the lists, as Lean writes them. -/
def trees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "Forge.lean <dir> <out>")
  let u := `g._unsafe_rec
  let group (s : DefinitionSafety) := add #[defn `evil [`evil, u] s, defn u [`evil, u] s]
  let macroInline (n : Name) := push Compiler.inlineAttrs.ext.name (n, Compiler.InlineAttributeKind.macroInline)
  let isMatch (n : Name) := push Meta.Match.Extension.extension.name ({ name := n, info := default } : Meta.Match.Extension.Entry)
  let plain := entries Compiler.inlineAttrs.ext.name fun _ => #[]
  for (file, name, f) in ([
    ("Group", "honest", id),
    ("Group", "group_partial_first", place `evil 0 ∘ code [`evil, u] ∘ group .partial),
    ("Group", "group_partial_second", place `evil 3 ∘ code [`evil, u] ∘ group .partial),
    ("Group", "group_unsafe_first", place `evil 0 ∘ code [`evil, u] ∘ group .unsafe),
    ("Group", "group_unsafe_second", place `evil 3 ∘ code [`evil, u] ∘ group .unsafe),
    ("Group", "group_of_one_name", place `evil 0 ∘ code [`evil, u] ∘ add #[defn `evil [`evil, u] .partial, defn u [u] .partial]),
    ("Group", "rec_no_code", code [] ∘ add #[defn u [u] .partial]),
    ("Group", "opaque_rec_partial", add #[defn `w._unsafe_rec [`w._unsafe_rec] .partial]),
    ("Group", "opaque_rec_unsafe", add #[defn `w._unsafe_rec [`w._unsafe_rec] .unsafe]),
    ("Group", "rec_unsafe", add #[defn u [u] .unsafe]),
    ("Group", "rec_unsafe_true", add #[defn u [u] .unsafe (.lam `n nat (mkNatAdd (.bvar 0) (mkRawNatLit 1)) .default)]),
    ("Dummy", "honest_partial", id),
    ("Dummy", "macro_inline_partial", macroInline `p ∘ plain),
    ("Dummy", "macro_inline_rec", macroInline `s ∘ plain),
    ("Dummy", "matcher_no_fields", isMatch `bare ∘ plain),
    ("Body", "honest_body", id),
    ("Body", "macro_inline_body", macroInline `k),
    ("Body", "matcher_body", isMatch `pick),
    ("Body", "macro_inline_value", macroInline `body),
    ("Start", "honest_start", id),
    ("Start", "init_unsafe", push regularInitAttr.ext.name (`v, `make)),
    ("Start", "builtin_init_unsafe", push builtinInitAttr.ext.name (`v, `make)),
    ("Marks", "honest_marks", id),
    ("Marks", "macro_inline_idle", macroInline `idle),
    ("Marks", "macro_inline_s", macroInline `s ∘ plain),
    ("Marks", "macro_inline_loop", macroInline `evil ∘ add #[defn `evil [`evil] .unsafe (mkConst `evil)]),
    ("Marks", "specialize_no_argument", push Compiler.specializeAttr.ext.name (`first, #[9])),
    ("Marks", "specialize_twice", push Compiler.specializeAttr.ext.name (`first, #[1, 1])),
    ("Marks", "matcher_first", isMatch `first),
    -- Lean's own code panics on such a name of a bound variable, when it proves the equation of `dot`
    ("Marks", "panic_name", fun d => { d with constants := d.constants.map fun
      | .defnInfo v => .defnInfo { v with type := rename v.type, value := rename v.value }
      | c => c }),
    ("Names", "honest_names", id),
    ("Names", "export_names", entries exportAttr.ext.name fun es => es ++ (unsafeCast #[(`table, `__lnir_const_l_l_table),
      (`l_table, `lean_native_rt_string_length), (`lean_nat_add, `lean_nat_add), (`table_once, `main), (`initialize_Main, `initialize_Init)]
      : Array EnvExtensionEntry)),
    ("Marks", "unknown_extension", push `Mine.ext (`s, 1))
    ] : List (String × String × (ModuleData → ModuleData))) do
    let (d, _) ← readModuleData ((src : System.FilePath) / s!"{file}.olean")
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main (trees (f d))
