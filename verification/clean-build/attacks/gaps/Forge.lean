import Lean
/-! `Forge.lean <dir with Types.olean, Simp.olean> <out>`: files for the gaps that the vote on stage 1 found. -/
open Lean
def nat : Expr := mkConst ``Nat
def fn : Expr := .forallE `n nat nat .default
def c666 : Expr := .lam `n nat (mkRawNatLit 666) .default
def add (cs : Array ConstantInfo) (d : ModuleData) : ModuleData :=
  { d with constNames := d.constNames ++ cs.map (·.name), constants := d.constants ++ cs }
def edit (n : Name) (f : ConstantInfo → ConstantInfo) (d : ModuleData) : ModuleData :=
  if d.constants.any (·.name == n) then { d with constants := d.constants.map fun c => if c.name == n then f c else c }
  else panic! s!"no constant {n}"
def without (ns : List Name) (d : ModuleData) : ModuleData :=
  { d with constNames := d.constNames.filter (!ns.contains ·), constants := d.constants.filter (!ns.contains ·.name) }
def withType (f : Expr → Expr) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with type := f v.type }
  | .inductInfo v => .inductInfo { v with type := f v.type }
  | .ctorInfo v => .ctorInfo { v with type := f v.type }
  | .recInfo v => .recInfo { v with type := f v.type }
  | c => c
def withDefn (f : DefinitionVal → DefinitionVal) : ConstantInfo → ConstantInfo | .defnInfo v => .defnInfo (f v) | c => c
def body (e : Expr) : ConstantInfo → ConstantInfo := withDefn fun v => { v with value := e }
/-- A remark on the type of the first argument, and another mark for this argument. -/
def dom (f : Expr → Expr) : Expr → Expr | .forallE n t b i => .forallE n (f t) b i | e => e
def implicitDom : Expr → Expr | .forallE n t b _ => .forallE n t b .implicit | e => e
def remark (kv : List (Name × DataValue)) : Expr → Expr := dom (.mdata ⟨kv⟩)
unsafe def entries (ext : Name) (f : Array EnvExtensionEntry → Array EnvExtensionEntry) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, es) => if n == ext then (n, f es) else (n, es) }
  else { d with entries := d.entries.push (ext, f #[]) }
unsafe def push {α : Type} (ext : Name) (e : α) : ModuleData → ModuleData := entries ext (·.push (unsafeCast e))
/-- These have code too: a copy of the code that the file has for `like`. -/
unsafe def code (like : Name) (names : List Name) : ModuleData → ModuleData := entries Compiler.LCNF.baseExt.name fun es =>
  let decls : Array (Compiler.LCNF.Decl .pure) := unsafeCast es
  let g := (decls.find? (·.name == like)).get!
  unsafeCast (decls ++ (names.map fun n => { g with name := n }).toArray)
unsafe def place (n : Name) (line : Nat) : ModuleData → ModuleData := push declRangeExt.name
  (n, ({ range := { pos := ⟨line, 0⟩, charUtf16 := 0, endPos := ⟨line, 1⟩, endCharUtf16 := 1 }, selectionRange := default } : DeclarationRanges))
def defn (name : Name) (type value : Expr) (safety : DefinitionSafety := .safe) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type, value, hints := .abbrev, safety, all := [name] }
def thm (name : Name) (type value : Expr) : ConstantInfo := .thmInfo { name, levelParams := [], type, value, all := [name] }
def ctorOf (name ind : Name) (type : Expr) : ConstantInfo :=
  .ctorInfo { name, levelParams := [], type, induct := ind, cidx := 2, numParams := 0, numFields := 0, isUnsafe := false }
def recOf (name : Name) (all : List Name) (type : Expr) : ConstantInfo :=
  .recInfo { name, levelParams := [], type, all, numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0, rules := [], k := false, isUnsafe := false }
def eqn (f g : Name) : Expr := mkApp3 (mkConst ``Eq [1]) fn (mkConst f) (mkConst g)
def refl (f : Name) : Expr := mkApp2 (mkConst ``Eq.refl [1]) fn (mkConst f)
unsafe def simp (f g t : Name) : ModuleData → ModuleData :=
  push Compiler.CSimp.ext.ext.name (ScopedEnvExtension.Entry.global ({ fromDeclName := f, toDeclName := g, thmName := t } : Compiler.CSimp.Entry))
/-- The trees of names beside the lists, as Lean writes them. -/
def trees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "Forge.lean <dir> <out>")
  let yes : DataValue := .ofBool true
  let no : DataValue := .ofBool false
  let boxed := `Color.ctorIdx._impl._boxed
  let red := `Color.ctorElim._redArg
  let calls (n : Name) := edit `g (body (.lam `n nat (.app (mkConst n) (.bvar 0)) .default))
  for (file, name, f) in ([
    ("Types", "honest_types", id),
    -- 1. a constant that is never compared
    ("Types", "ctor_of_toolchain", add #[ctorOf `Nat.third ``Nat nat]),
    ("Types", "ctor_of_file", add #[ctorOf `Color.pink `Color (mkConst `Color)]),
    ("Types", "ctor_false", add #[ctorOf `boom ``Nat (mkConst ``False)]),
    ("Types", "ctor_false_used", add #[ctorOf `boom ``Nat (mkConst ``False),
      thm `never (mkApp3 (mkConst ``Eq [1]) nat (mkRawNatLit 0) (mkRawNatLit 1)) (mkApp2 (mkConst ``False.elim [0]) (mkApp3 (mkConst ``Eq [1]) nat (mkRawNatLit 0) (mkRawNatLit 1)) (mkConst `boom))]),
    ("Types", "ctor_with_code", calls `evil ∘ code `g [`evil] ∘ add #[ctorOf `evil ``Nat fn]),
    ("Types", "rec_of_toolchain", add #[recOf `Nat.rec2 [``Nat] nat]),
    ("Types", "rec_of_file", add #[recOf `Color.rec_1 [`Color] nat]),
    ("Types", "rec_with_code", calls `evil ∘ code `g [`evil] ∘ add #[recOf `evil [``Nat] fn]),
    ("Types", "missing_noConfusion", without [`Color.noConfusion]),
    ("Types", "missing_rec", without [`P.rec, `P.casesOn, `P.recOn, `P.noConfusionType, `P.noConfusion, `P.mk.noConfusion]),
    ("Types", "rec_of_nothing", add #[recOf `lost [] nat]),
    -- 2. code under the name of an earlier constant
    ("Types", "own_boxed", calls boxed ∘ place boxed 0 ∘ add #[defn boxed fn c666]),
    ("Types", "own_boxed_code", calls boxed ∘ place boxed 0 ∘ code `g [boxed] ∘ add #[defn boxed fn c666]),
    ("Types", "own_red", calls red ∘ place red 0 ∘ add #[defn red fn c666]),
    ("Types", "own_red_code", calls red ∘ place red 0 ∘ code `g [red] ∘ add #[defn red fn c666]),
    ("Types", "own_unused", place red 0 ∘ add #[defn red fn c666]),
    ("Types", "own_ctorIdx_first", place `Color.ctorIdx 0),
    ("Types", "own_elim_first", calls `Color.red.elim ∘ place `Color.red.elim 0 ∘ edit `Color.red.elim fun _ => defn `Color.red.elim fn c666),
    ("Types", "own_elim_alone", calls `Color.red.elim ∘ place `Color.red.elim 0 ∘ add #[defn `Color.red.elim fn c666] ∘
      without [`Color.ctorElim, `Color.ctorElimType, `Color.red.elim, `Color.green.elim, `Color.blue.elim]),
    -- 3. comparison
    ("Types", "projection_borrowed", edit `P.a (withType (remark [(`borrowed, yes)]))),
    ("Types", "projection_remark", edit `P.a (withType (remark [(`other, yes)]))),
    ("Types", "projection_binder", edit `P.a (withType implicitDom)),
    ("Types", "projection_hints", edit `P.a (withDefn fun v => { v with hints := .opaque })),
    ("Types", "projection_all", edit `P.a (withDefn fun v => { v with all := [`P.a, `P.b] })),
    ("Types", "projection_names", edit `P.a (withType fun | .forallE _ t b i => .forallE `other t b i | e => e)),
    ("Types", "projection_other_remark", edit `Q.f (withType fun | .forallE n t b i => .forallE n t (remark [(`other, yes)] (match b with
      | .forallE n (.mdata _ t) b i => .forallE n t b i | _ => panic! "no remark")) i | e => e)),
    ("Types", "casesOn_remark", edit `Color.casesOn (withType (remark [(`borrowed, yes)]))),
    ("Types", "constructor_remark", edit `P.mk (withType (remark [(`borrowed, yes)]))),
    ("Types", "borrowed", edit `keep (withType (remark [(`borrowed, yes)]))),
    ("Types", "rec_type_borrowed", edit `s._unsafe_rec (withType (remark [(`borrowed, yes)]))),
    ("Types", "both_borrowed", edit `s._unsafe_rec (withType (remark [(`borrowed, yes)])) ∘ edit `s (withType (remark [(`borrowed, yes)]))),
    ("Types", "remark_twice", edit `keep (withType (remark [(`borrowed, yes), (`borrowed, yes)]))),
    ("Types", "remark_no_and_yes", edit `keep (withType (remark [(`borrowed, no), (`borrowed, yes)]))),
    ("Types", "remark_beside_dropped", edit `keep (withType (remark [(`borrowed, yes), (`other, .ofInt 3)]))),
    ("Types", "remark_beside_syntax", edit `keep (withType (remark [(`borrowed, yes), (`other, .ofSyntax .missing)]))),
    ("Types", "remark_only_syntax", edit `keep (withType (remark [(`borrowed, .ofSyntax .missing)]))),
    ("Types", "remark_dropped", edit `keep (withType (remark [(`other, .ofInt 3)]))),
    ("Types", "remark_beside_kept", edit `keep (withType (remark [(`borrowed, yes), (`other, .ofNat 3)]))),
    -- 4. extensions
    ("Types", "noncomputable_with_code", push noncomputableExt.name `g),
    ("Types", "postponed", push `Lean.Compiler.LCNF.postponedCompileDeclsExt `g),
    ("Types", "entry_made_again", push `Lean.Compiler.LCNF.monoExt `g),
    ("Types", "entry_without_effect", push `Lean.protectedExt `g),
    ("Types", "no_such_extension", push `Mine.ext `g),
    ("Types", "computed_fields", push `Lean.Elab.ComputedFields.computedFieldAttr `P.b),
    -- 5. csimp
    ("Simp", "honest_simp", id),
    ("Simp", "simp_theorem", simp `slow `fast `slow_fast),
    ("Simp", "simp_by_opaque", simp `slow `fast `by_opaque),
    ("Simp", "simp_opaque", simp `slow `fast `hidden),
    ("Simp", "simp_definition", simp `slow `fast `d ∘ add #[defn `d (eqn `slow `fast) (refl `slow)]),
    ("Simp", "simp_axiom", simp `slow `bad `t ∘ add #[.axiomInfo { name := `ax, levelParams := [], type := eqn `slow `bad, isUnsafe := false }, thm `t (eqn `slow `bad) (mkConst `ax)]),
    ("Simp", "simp_sorry", simp `slow `bad `t ∘ add #[thm `t (eqn `slow `bad) (mkApp2 (mkConst ``sorryAx [0]) (eqn `slow `bad) (mkConst ``false))]),
    ("Simp", "simp_unsafe", simp `slow `bad `t ∘ add #[defn `u (eqn `slow `bad) (mkConst `u) .unsafe, thm `t (eqn `slow `bad) (mkConst `u)]),
    ("Simp", "simp_partial", simp `slow `bad `t ∘ add #[defn `u (eqn `slow `bad) (mkConst `u) .partial, thm `t (eqn `slow `bad) (mkConst `u)]),
    ("Simp", "simp_false_opaque", simp `slow `bad `t ∘ add #[.opaqueInfo { name := `u, levelParams := [], type := eqn `slow `bad, value := mkConst `u, isUnsafe := true, all := [`u] }, thm `t (eqn `slow `bad) (mkConst `u)]),
    ("Simp", "simp_unsafe_definition", simp `slow `bad `u ∘ add #[defn `u (eqn `slow `bad) (mkConst `u) .unsafe]),
    ("Simp", "simp_shape", simp `slow `fast `not_simp),
    ("Simp", "simp_nothing", simp `slow `bad `nothing),
    ("Simp", "simp_of_toolchain", simp `slow `bad ``Nat.pred_zero),
    ("Simp", "simp_other_names", simp `slow `bad `slow_fast)
    ] : List (String × String × (ModuleData → ModuleData))) do
    let (d, _) ← readModuleData ((src : System.FilePath) / s!"{file}.olean")
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main (trees (f d))
