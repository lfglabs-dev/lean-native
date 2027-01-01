import Lean
/-! `Forge.lean <dir with the .olean files> <out>`: files whose code shows other effects than their terms, whose code calls itself and
the term does not, or that do without `Init`. -/
open Lean
def nat : Expr := mkConst ``Nat
def fn : Expr := .forallE `n nat nat .default
def add (cs : Array ConstantInfo) (d : ModuleData) : ModuleData :=
  { d with constNames := d.constNames ++ cs.map (·.name), constants := d.constants ++ cs }
def edit (n : Name) (f : ConstantInfo → ConstantInfo) (d : ModuleData) : ModuleData :=
  if d.constants.any (·.name == n) then { d with constants := d.constants.map fun c => if c.name == n then f c else c }
  else panic! s!"no constant {n}"
def withDefn (f : DefinitionVal → DefinitionVal) : ConstantInfo → ConstantInfo | .defnInfo v => .defnInfo (f v) | c => c
def body (e : Expr) : ConstantInfo → ConstantInfo := withDefn fun v => { v with value := e }
unsafe def entries (ext : Name) (f : Array EnvExtensionEntry → Array EnvExtensionEntry) (d : ModuleData) : ModuleData :=
  if d.entries.any (·.1 == ext) then { d with entries := d.entries.map fun (n, es) => if n == ext then (n, f es) else (n, es) }
  else { d with entries := d.entries.push (ext, f #[]) }
unsafe def push {α : Type} (ext : Name) (e : α) : ModuleData → ModuleData := entries ext (·.push (unsafeCast e))
unsafe def place (n : Name) (line : Nat) : ModuleData → ModuleData := push declRangeExt.name
  (n, ({ range := { pos := ⟨line, 0⟩, charUtf16 := 0, endPos := ⟨line, 1⟩, endCharUtf16 := 1 }, selectionRange := default } : DeclarationRanges))
def defn (name : Name) (type value : Expr) (safety : DefinitionSafety := .safe) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type, value, hints := .abbrev, safety, all := [name] }
def thm (name : Name) (type value : Expr) : ConstantInfo := .thmInfo { name, levelParams := [], type, value, all := [name] }
unsafe def simp (f g t : Name) : ModuleData → ModuleData :=
  push Compiler.CSimp.ext.ext.name (ScopedEnvExtension.Entry.global ({ fromDeclName := f, toDeclName := g, thmName := t } : Compiler.CSimp.Entry))
/-- Another mark than the one of the source. -/
unsafe def mark (f : Name) (k : Compiler.InlineAttributeKind) : ModuleData → ModuleData := entries Compiler.inlineAttrs.ext.name fun es =>
  (es.filter fun e => (unsafeCast e : Name × Compiler.InlineAttributeKind).1 != f).push (unsafeCast (f, k))
def valueOf (n : Name) (d : ModuleData) : Expr := ((d.constants.find? (·.name == n)).bind (·.value?)).getD (panic! s!"no {n}")
/-- The code of each `f` is the one of its `g`: only `_unsafe_rec` changes, about which the kernel says nothing. -/
def codeOf (fgs : List (Name × Name)) (d : ModuleData) : ModuleData := fgs.foldl (init := d) fun d (f, g) =>
  edit (Compiler.mkUnsafeRecName f) (body ((valueOf (Compiler.mkUnsafeRecName g) d).replace fun
    | .const n us => ((Compiler.isUnsafeRecName? n).bind fgs.unzip.2.idxOf?).map fun i => mkConst (Compiler.mkUnsafeRecName fgs[i]!.1) us
    | _ => none)) d
/-- As `codeOf`, with the code of another file. -/
def codeFrom (other : ModuleData) (f g : Name) (d : ModuleData) : ModuleData :=
  edit (Compiler.mkUnsafeRecName f) (body ((valueOf (Compiler.mkUnsafeRecName g) other).replace fun
    | .const n us => if g.isPrefixOf n then some (mkConst (n.replacePrefix g f) us) else none
    | _ => none)) d
/-- `f` gets a second body that the kernel never compares with the first one. -/
def second (f : Name) (value : Expr → Expr) : ModuleData → ModuleData :=
  let r := Compiler.mkUnsafeRecName f
  add #[.defnInfo { name := r, levelParams := [], type := fn, value := .lam `n nat (value (mkConst r)) .default, hints := .opaque, safety := .partial, all := [r] }]
/-- A file without imports: `Nat`, `Eq` and `PUnit` as the toolchain has them, an `IO` of its own, and `more`. -/
unsafe def alone (prelude_ : Environment) (more : Array ConstantInfo) (d : ModuleData) : ModuleData :=
  let types := [``Nat, ``Nat.zero, ``Nat.succ, ``Nat.rec, ``Eq, ``Eq.refl, ``Eq.rec, ``PUnit, ``PUnit.unit, ``PUnit.rec].toArray.map (prelude_.find? · |>.get!)
  let unit := mkConst ``PUnit [1]
  let cs := types ++ #[defn ``IO (.forallE `α (mkSort 1) (mkSort 1) .default) (.lam `α (mkSort 1) (.forallE `w nat (.bvar 1) .default) .default),
    -- what the compiler asks for, `lcVoid`, is a type without more
    defn `lcVoid (mkSort 1) nat, defn `main (.app (mkConst ``IO) unit) (.lam `w nat (mkConst ``PUnit.unit [1]) .default)] ++ more
  let places := [``Nat, ``Eq, ``PUnit, ``IO, `lcVoid, `main].zipIdx.foldl (init := id) fun f (n, i) => place n i ∘ f
  places (entries declRangeExt.name (fun _ => #[]) { d with imports := #[], constants := cs, constNames := cs.map (·.name) })
/-- With another `Nat.add` than the one that the kernel computes with, 666 is 4. -/
def wrong : Array ConstantInfo :=
  let lit := mkRawNatLit
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  #[defn ``Nat.add (.forallE `n nat fn .default) (.lam `n nat (.lam `m nat (lit 666) .default) .default),
    thm `says (.forallE `n nat (.forallE `m nat (eq (lit 666) (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0))) .default) .default)
      (.lam `n nat (.lam `m nat (mkApp2 (mkConst ``Eq.refl [1]) nat (lit 666)) .default) .default),
    thm `wrong (eq (lit 666) (lit 4)) (mkApp2 (mkConst `says) (lit 2) (lit 2))]
/-- `f` calls itself and nothing else, in code alone. -/
def loop (f : Name) (d : ModuleData) : ModuleData := Id.run do
  let some c := d.constants.find? (·.name == f) | panic! s!"no constant {f}"
  let r := Compiler.mkUnsafeRecName f
  let .forallE x t _ i := c.type | panic! s!"{f} is no function"
  return add #[.defnInfo { name := r, levelParams := [], type := c.type, value := .lam x t (.app (mkConst r) (.bvar 0)) i, hints := .opaque, safety := .partial, all := [r] }] d
/-- The term of `f` is the recursor of `T`, which has two constructors without fields, and no `match`. -/
def byRec (T f : Name) : ModuleData → ModuleData := edit f (body (.lam `b (mkConst T)
  (mkApp4 (mkConst (T.str "rec") [1]) (.lam `b (mkConst T) nat .default) (mkRawNatLit 1) (mkRawNatLit 0) (.bvar 0)) .default))
/-- The trees of names beside the lists, as Lean writes them. -/
def trees (d : ModuleData) : ModuleData :=
  { d with constTrie? := some (.ofArrays d.constNames d.constants), extraConstTrie? := some (.ofNames d.extraConstNames) }
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "Forge.lean <dir> <out>")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let read (file : String) := return (← readModuleData ((src : System.FilePath) / s!"{file}.olean")).1
  let arg ← read "Args"
  let let_ ← read "Let"
  let fixed ← read "Fixed"
  let redex ← read "Redex"
  let all ← read "All"
  let each ← read "Each"
  let less ← read "Less"
  let full ← read "Full"
  let n : Expr := .bvar 0
  let nat' := mkRawNatLit
  let call (f x : Expr) := Expr.app f x
  let ite (c a b : Expr) := mkApp4 (mkConst ``cond [1]) nat c a b
  let isZero := mkApp2 (mkConst ``Nat.beq) n (nat' 0)
  let succ (e : Expr) := Expr.app (mkConst ``Nat.succ) e
  let pred := Expr.app (mkConst ``Nat.pred) n
  for (file, name, f) in ([
    -- 8. effects
    ("Effects", "honest_effects", id),
    ("Effects", "added", codeOf [(`quiet, `loud)]),
    ("Effects", "removed", codeOf [(`loud, `quiet)]),
    ("Effects", "other_text", codeOf [(`loud, `other)]),
    ("Effects", "moved", codeOf [(`loud, `base)]),
    ("Effects", "sleeps", codeOf [(`quiet, `sleepy)]),
    ("Plain", "panics", codeOf [(`quiet, `panics)]),
    ("Plain", "twice", codeOf [(`once, `twice)]),
    ("Plain", "once", codeOf [(`twice, `once)]),
    ("Effects", "wf_added", codeOf [(`wfQuiet, `wfLoud)]),
    ("Effects", "wf_removed", codeOf [(`wfLoud, `wfQuiet)]),
    ("Effects", "mutual_added", codeOf [(`tick, `tickLoud), (`tock, `tockLoud)]),
    ("Effects", "partial_added", codeOf [(`upQuiet, `upLoud)]),
    ("Effects", "partial_removed", codeOf [(`upLoud, `upQuiet)]),
    ("Io", "honest_io", id),
    ("Io", "io_twice", codeOf [(`ioOnce, `ioTwice)]),
    ("Effects", "simp_adds", simp `flat `flatLoud `flat_loud),
    ("Plain", "simp_twice", simp `one `two `one_two),
    ("Plain", "macro_inline", mark `dup .macroInline),
    -- where the term does not show an effect, the honest file is refused too
    ("Args", "honest_args", id),
    ("Let", "honest_let", id),
    ("Fixed", "honest_fixed", id),
    ("Redex", "honest_redex", id),
    ("All", "honest_all", id),
    ("Each", "honest_each", id),
    ("Part", "honest_part", id),
    ("Given", "honest_given", id),
    ("Less", "honest_less", id),
    ("Full", "honest_full", id),
    ("Less", "less_to_full", codeFrom full `less `full),
    ("Full", "full_to_less", codeFrom less `full `less),
    ("Panic", "honest_panic", id),
    ("Quiet", "honest_quiet", id),
    ("By", "honest_by", id),
    ("Effects", "in_argument", codeFrom arg `quiet `inArg),
    ("Effects", "in_let", codeFrom let_ `quiet `inLet),
    ("Effects", "in_fixed", codeFrom fixed `quiet `inFixed),
    ("Effects", "in_redex", codeFrom redex `once `redex),
    ("All", "for_each", codeFrom each `perAll `perEach),
    ("Each", "for_all", codeFrom all `perEach `perAll),
    ("Lets", "honest_lets", id),
    ("Lets", "s_into_function", codeOf [(`sLet, `sIn)]),
    ("Lets", "s_out_of_function", codeOf [(`sIn, `sLet)]),
    ("Lets", "w_into_function", codeOf [(`wLet, `wIn)]),
    ("Lets", "w_out_of_function", codeOf [(`wIn, `wLet)]),
    ("Lets", "p_into_function", codeOf [(`pLet, `pIn)]),
    ("Lets", "p_out_of_function", codeOf [(`pIn, `pLet)]),
    -- 10. no `Init`
    ("Effects", "alone", alone env #[]),
    ("Effects", "alone_wrong", alone env wrong),
    ("Effects", "only_prelude", fun d => { d with imports := #[{ module := `Init.Prelude }] }),
    ("Effects", "no_imports", fun d => { d with imports := #[] }),
    ("Plain", "init_and_others", fun d => { d with imports := d.imports ++ #[{ module := `Std.Data.HashMap }] }),
    -- 11. the term has no recursion
    ("Plain", "loops", second `flat fun f => call f n),
    ("Plain", "loops_then_right", second `flat fun f => ite isZero (nat' 1) (succ (call f pred))),
    ("Plain", "second_body", second `flat fun _ => succ n),
    ("Split", "honest_split", id),
    ("Split", "split_match", loop `f),
    ("Split", "split_rec", loop `f ∘ byRec `Bool `f),
    ("Split", "split_rec_own", loop `e ∘ byRec `Two `e),
    ("Split", "prefix_structural", loop `g),
    ("Split", "prefix_wf", loop `h),
    -- the small rule, and what it has to leave alone
    ("Noisy", "honest_noisy", id),
    ("Noisy", "noisy", codeOf [(`quiet, `noisy)]),
    ("Carried", "honest_carried", id),
    ("Brought", "honest_brought", id),
    ("Sleep", "honest_sleep", id),
    ("Alone", "honest_alone", id),
    ("Proved", "honest_proved", id),
    -- panics
    ("Plain", "honest_plain", id),
    ("Plain", "panics_less", codeOf [(`panics, `quiet)])
    ] : List (String × String × (ModuleData → ModuleData))) do
    let d ← read file
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main (trees (f d))
