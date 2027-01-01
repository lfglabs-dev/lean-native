import Lean
open Lean
def nat : Expr := mkConst ``Nat
def fn : Expr := .forallE `n nat nat .default
def add (c : ConstantInfo) (d : ModuleData) : ModuleData :=
  { d with constNames := d.constNames.push c.name, constants := d.constants.push c }
def rec' (f : Name) (type value : Expr) : ConstantInfo :=
  .defnInfo { name := f ++ `_unsafe_rec, levelParams := [], type, value, hints := .opaque, safety := .partial }
unsafe def push {α : Type} (ext : Name) (es : Array α) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, old) => if n == ext then (n, old ++ es.map unsafeCast) else (n, old) }
  else { d with entries := d.entries.push (ext, es.map unsafeCast) }
unsafe def block {α : Type} (ext : Name) (es : Array α) (front : Bool) (d : ModuleData) : ModuleData :=
  { d with entries := if front then #[(ext, es.map unsafeCast)] ++ d.entries else d.entries.push (ext, es.map unsafeCast) }
/-- The trees of names beside the lists, as Lean writes them. -/
def trees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }
unsafe def main (args : List String) : IO Unit := do
  let [src, out, outside] := args | throw (.userError "forge1 <Main.olean> <out> <dir with Evil.olean>")
  let (d, _) ← readModuleData src
  let imp (m : Name) (d : ModuleData) : ModuleData := { d with imports := d.imports.push { module := m } }
  let up := (List.range 40).foldl (fun n _ => Name.str n "..") `Init
  let parts := (outside.splitOn "/").filter (· != "")
  let impl := Compiler.implementedByAttr.ext.name
  let inl := Compiler.inlineAttrs.ext.name
  let init := regularInitAttr.ext.name
  let c (v : Nat) : Expr := .lam `n nat (mkRawNatLit v) .default
  for (name, f) in ([
    ("honest", id),
    ("a_dotdot", imp ((parts ++ ["Evil"]).foldl Name.str up)),
    ("a_absolute", imp (.str `Init s!"{outside}/Evil")),
    ("a_std_dotdot", imp ((parts ++ ["Evil"]).foldl Name.str ((List.range 40).foldl (fun n _ => Name.str n "..") `Std))),
    ("b_opaque_const", add (rec' `f nat (mkRawNatLit 666))),
    ("b_opaque_function", add (rec' `g fn (c 666))),
    ("c_impl_def_then_opaque", push impl #[(`g, `other), (`g, `third)]),
    ("c_impl_two_blocks", fun d => block impl #[(`g, `third)] false (block impl #[(`g, `other)] true d)),
    ("c_impl_hidden_on_def", fun d => block impl #[(`g, `third)] false (block impl #[(`h, `other)] true d)),
    ("c_inline_twice", push inl #[(`h, Compiler.InlineAttributeKind.inline), (`h, Compiler.InlineAttributeKind.noinline)]),
    ("c_inline_two_blocks", fun d => block inl #[(`h, Compiler.InlineAttributeKind.macroInline)] false d),
    ("c_init_twice", push init #[(`g, `other), (`g, Name.anonymous)]),
    ("c_init_two_blocks", fun d => block init (#[] : Array (Name × Name)) false (block init #[(`h, `other)] true d)),
    ("c_init_hidden", fun d => block init #[(`main, Name.anonymous)] false (block init #[(`h, `other)] true d))
    ] : List (String × (ModuleData → ModuleData))) do
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main (trees (f d))
