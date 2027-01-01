import CleanBuild.Claims
import LeanNative.Driver.ReplaceGate
import Lean.Elab.PreDefinition.Structural.Eqns
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns
import Lean.Meta.Constructions.SparseCasesOn
import Lean.Util.CollectAxioms

/-! A program compiled again from `Main.olean` and the toolchain alone, in a process that runs no code of the user.

Every constant of the file goes through Lean's kernel. The constructions whose names the compiler treats in a special way
(`casesOn`, `noConfusion`, `ctorIdx`, projections, `match` functions) are made or marked by Lean here and compared with the file.
A recursive function is compiled from `f._unsafe_rec`, about which the kernel says nothing, so the equation between both is
proved here.

What is claimed, and only this: for a run that ends, a function that is listed in `claimed` returns the value of its kernel term, for arguments that
are values of their types. About the rest of the program, and about who calls such a function, nothing is claimed beyond what stock Lean gives. Time and
effects are not claimed either, nor that a run ends: a panic can end it if `LEAN_ABORT_ON_PANIC` is set, and a shared object that should not be shared if
`LEAN_ABORT_ON_NONLINEAR` is. `beyond?` is the list of what a claimed function may reach.

The whole program is compiled here all the same, and every check is asked of the whole file. That is a refusal and no claim. The entries of the
file that are used, and the reason, are at each use. Everything else is refused or left out. -/

namespace CleanBuild
open Lean Meta LeanNative LeanNative.Driver LeanNative.Replace.Gate

def structuralProof : Name → Expr → MetaM Expr := hidden% Lean.Elab.PreDefinition.Structural.Eqns Lean.Elab.Structural.mkProof
def deltaLHSUntilFix : Name → Name → MVarId → MetaM MVarId :=
  hidden% Lean.Elab.PreDefinition.PartialFixpoint.Eqns Lean.Elab.PartialFixpoint.deltaLHSUntilFix
def rwFixEq : MVarId → MetaM MVarId := hidden% Lean.Elab.PreDefinition.PartialFixpoint.Eqns Lean.Elab.PartialFixpoint.rwFixEq
def rwFixEqWith : Name → Name → Nat → MVarId → MetaM MVarId :=
  hidden% Lean.Elab.PreDefinition.PartialFixpoint.Eqns Lean.Elab.PartialFixpoint.rwFixEqWith

def sparseInfoExt : MapDeclarationExtension SparseCasesOnInfo :=
  hidden% Lean.Meta.Constructions.SparseCasesOn Lean.Meta.sparseCasesOnInfoExt

/-- Attributes without a parameter that the compiler asks for. -/
def tagNames : List Name := [Compiler.nospecializeAttr.ext.name, Compiler.weakSpecializeAttr.ext.name, neverExtractAttr.ext.name]

/-- Extensions that Lean fills again here, while it compiles or makes the constructions of a type: the entries of the file are not
used. For Lean 4.37.1, read off its sources; paths are in `Lean/`. -/
def madeAgain : List Name := [
  -- by `compileDecls`: the results of its own passes (`Compiler/LCNF/`)
  "Lean.Compiler.LCNF.monoExt",                                -- PhaseExt: the code of each function after the first phases
  "Lean.Compiler.LCNF.impureSigExt",                           -- PhaseExt: its signature in the last phase
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt", -- ElimDeadBranches: which constructors a function returns
  "Lean.Compiler.LCNF.specExtension",                          -- SpecInfo: which parameters are worth a copy
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt", -- Specialize: copies that exist
  "Lean.Compiler.LCNF.monoTypeExt",                            -- MonoTypes: types in the second phase
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt", -- MonoTypes: structures of one field
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",       -- ToImpureType: how a type is stored
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt", -- the same, structures of one field
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",       -- the same, the fields of a constructor
  "Lean.IR.declMapExt",                                        -- Compiler/IR/CompilerM: the code of each function in the last form
  -- by `mkCasesOn` and the like in `addBlock`, and by `place` for `_sparseCasesOn`
  "Lean.auxRecExt",                                            -- AuxRecursor: `casesOn`, `recOn`, `brecOn`
  "Lean.noConfusionExt",                                       -- AuxRecursor: `noConfusion`
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",         -- AuxRecursor: a match with a case for all other constructors
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt" -- the same, its shape
  ].map String.toName

/-- Extensions that say nothing to the compiler (Lean 4.37.1, paths in `Lean/`). `Main.olean` is never imported, so none of their
entries is loaded; what can be lost is an error that Lean would report. -/
def withoutEffect : List Name := [
  -- names, for the elaborator and the editor
  "Lean.protectedExt",                     -- Modifiers: whether `open` shortens a name; ResolveName asks
  "_private.Lean.Namespace.0.Lean.namespacesExt", -- Namespace: ResolveName asks
  "Lean.Meta.completionBlackListExt",      -- Meta/CompletionName: the editor and the library search ask
  "Lean.docStringExt",                     -- DocString/Extension: text for people
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt", -- the same, of the module
  "Lean.deprecatedModuleExt",              -- DeprecatedModule: a warning for who imports the module
  "_private.Lean.ExtraModUses.0.Lean.extraModUses", -- ExtraModUses: imports that `shake` must keep
  -- syntax, already elaborated
  "Lean.Parser.parserExtension",           -- Parser/Extension: the parser
  "Lean.Elab.macroAttribute",              -- Elab/Util: which function expands a syntax
  "Lean.Elab.Term.elabAsElim",             -- Elab/App: how an application is elaborated
  "_private.Lean.Structure.0.Lean.structureExt", -- Structure: fields and parents for the elaborator; the compiler looks at the type
  -- proofs and equation theorems
  "Lean.Elab.Structural.eqnInfoExt",       -- Elab/PreDefinition/Structural/Eqns: unfolding theorems
  "Lean.Elab.WF.eqnInfoExt",               -- Elab/PreDefinition/WF/Eqns: the same
  "Lean.Elab.PartialFixpoint.eqnInfoExt",  -- Elab/PreDefinition/PartialFixpoint/Eqns: the same
  "Lean.Meta.structuralRecArgPosExt",      -- Meta/WHNF: when `simp` and `whnf` unfold a structural recursion
  "recExt",                                -- Meta/RecExt: asked for `macro_inline`, where `mayInline` looks at the value itself
  "Lean.Meta.simpExtension", "Lean.Meta.simpExtension.moduleSummary", -- Meta/Tactic/Simp: `simp`
  "Lean.Meta.Grind.grindExt",              -- Meta/Tactic/Grind: `grind`
  "Lean.Meta.congrKindsExt",               -- Meta/CongrTheorems: congruence theorems of `simp`
  "Lean.defeqAttr", "Lean.backwardDefeqAttr", -- DefEqAttrib: `rfl` theorems of `dsimp`
  "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr", -- Meta/MethodSpecs: theorems about instances
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt", -- Util/CollectAxioms: axioms of imported theorems; here all are collected anew
  -- kept by a module for those that import it
  "Lean.Meta.instanceExtension.moduleSummary", -- ScopedEnvExtension: a digest of entries that `Claims.lean` reads one by one
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt", -- Compiler/ModPkgExt: package of an imported module, a prefix of C names
  "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt", -- Compiler/MetaAttr: `meta`, asked in the module system, which `Main.lean` refuses
  -- a name in C for other code: left out, so the function has the name that Lean gives
  "Lean.exportAttr"                        -- Compiler/ExportAttr
  ].map String.toName

structure Ctx where
  base : Environment
  consts : Std.HashMap Name ConstantInfo
  claims : Claims
  compiled : NameSet
  inline : NameMap Nat
  reducibility : NameMap Nat
  specialize : NameMap (Array Nat)
  tags : NameMap (Array Name)
  instances : NameMap Nat
  implementedBy : NameMap Name

structure St where
  done : NameSet := {}
  open_ : NameSet := {}
  /-- group whose compilation made the code of a name -/
  madeBy : NameMap Name := {}
  seen : Nat := 0
  notes : Array (String × Name) := #[]
  /-- function, level parameters, the body that was compiled -/
  equations : Array (Name × List Name × Expr) := #[]

abbrev M := ReaderT Ctx (StateRefT St MetaM)

def stop {α : Type} (code : String) (detail : MessageData) : M α := throwError m!"{code} {detail}"
def note (what : String) (n : Name) : M Unit := modify fun s => { s with notes := s.notes.push (what, n) }

/-- A theorem with this statement, proved by one of `proofs`. The proof goes through the kernel, so nothing about how it was
found matters. -/
def proves (levels : List Name) (type : Expr) (proofs : List (String × MetaM Expr)) : MetaM (Except MessageData String) := do
  let mut why := m!""
  for (way, proof) in proofs do
    try
      let ok ← withoutModifyingEnv do
        let value ← instantiateMVars (← proof)
        let name := `_clean.equation
        addDecl (.thmDecl { name, levelParams := levels, type, value })
        return (← collectAxioms name).all allowedAxioms.contains
      if ok then return .ok way
      why := m!"{why}\n{way}: axioms"
    catch e => why := m!"{why}\n{way}: {e.toMessageData}"
  return .error why

/-- `f = body` for all arguments, where `body` is what is compiled for `f`. -/
def equationHolds (f : Name) (levels : List Name) (value : Expr) : M Unit := do
  let us := levels.map mkLevelParam
  let type ← lambdaTelescope value fun xs body => do mkForallFVars xs (← mkEq (mkAppN (mkConst f us) xs) body)
  let env ← getEnv
  let arity := value.getNumHeadLambdas
  let known := [f.str "eq_def"].filterMap fun n => if env.contains n then some ("theorem of the file", pure (mkConst n us)) else none
  let byRfl : MetaM Expr := lambdaTelescope value fun xs body => do mkLambdaFVars xs (← mkEqRefl body)
  let blocks := (closure env.find? f).1.toList.filterMap fun (n, _) =>
    if env.contains (n.str "_fix_eq") then some n else none
  let ways : List (MVarId → MetaM MVarId) := rwFixEq ::
    blocks.flatMap fun n => (List.range (arity + 1)).map fun fixed => rwFixEqWith n (n.str "_fix_eq") fixed
  let byFix := if (closure env.find? f).1.toList.any (·.1 == ``Lean.Order.fix) || !blocks.isEmpty then ways else []
  let byFix := byFix.map fun way => ("partial_fixpoint", do
    withOptions (tactic.hygienic.set · false) <| lambdaTelescope value fun xs body => withNewMCtxDepth do
      let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkAppN (mkConst f us) xs) body)
      let g ← deltaLHSUntilFix f .anonymous goal.mvarId!
      let g ← way g
      withAtLeastTransparency .all <| withOptions (smartUnfolding.set · false) g.refl
      mkLambdaFVars xs (← instantiateMVars goal))
  match ← proves levels type (known ++ [("rfl", byRfl), ("structural recursion", structuralProof f type)] ++ byFix) with
  | .ok way => note s!"equation: {way}" f
  | .error why => stop "REC" m!"no proof that {f} satisfies the equation of what is compiled for it{why}"

/-- How a `match` function takes its arguments, from its type: parameters, motive, discriminants, one function for each case.
The compiler replaces such a function by its value, so a function marked without being one keeps its meaning. -/
def matcherInfo? (levels : List Name) (type : Expr) : MetaM (Option MatcherInfo) := forallTelescope type fun xs result => do
  let motive := result.getAppFn
  let some p := xs.idxOf? motive | return none
  let n := result.getAppNumArgs
  if p + 1 + n > xs.size || result.getAppArgs != xs.extract (p + 1) (p + 1 + n) then return none
  let mut alts := #[]
  for x in xs.extract (p + 1 + n) xs.size do
    let some k ← forallTelescope (← inferType x) fun ys r => do
        unless r.getAppFn == motive do return none
        -- a case without fields takes a `Unit` that its result does not speak about
        let thunk ← if h : ys.size = 1 then pure <| (← inferType ys[0]).isConstOf ``Unit && !r.containsFVar ys[0].fvarId! else pure false
        return some (ys.size, thunk)
      | return none
    alts := alts.push { numFields := if k.2 then 0 else k.1, numOverlaps := 0, hasUnitThunk := k.2 }
  let u? ← forallTelescope (← inferType motive) fun _ r => return match r with
    | .sort (.param u) => levels.idxOf? u
    | _ => none
  -- each case may overlap all before it: only proofs look at this
  let overlaps := (List.range alts.size).foldl (fun o j => (List.range j).foldl (fun (o : Meta.Match.Overlaps) i => o.insert i j) o) {}
  return some { numParams := p, numDiscrs := n, altInfos := alts, uElimPos? := u?, discrInfos := .replicate n {}, overlaps }

/-- The inductive type and the constructors of what may be a match with a case for all other constructors. -/
def sparseShape? (type : Expr) : MetaM (Option (Name × Array Name)) := forallTelescope type fun xs result => do
  let motive := result.getAppFn
  unless xs.contains motive && result.getAppNumArgs > 0 do return none
  let major := result.appArg!
  let some i := xs.idxOf? major | return none
  let .const ind _ := (← inferType major).getAppFn | return none
  let mut ctors := #[]
  for x in xs.extract (i + 1) (xs.size - 1) do
    let c? ← forallTelescope (← inferType x) fun _ r => return if r.isApp then r.appArg!.getAppFn.constName? else none
    let some c := c? | return none
    ctors := ctors.push c
  return some (ind, ctors)

def ofEx {α : Type} (x : Except String α) : M α := match x with | .ok a => pure a | .error e => stop "ATTR" e

/-- What Lean asks of a constant before it sets the mark: `setInlineAttribute` alone does not ask. `macro_inline` puts the value that
the kernel knows in the place of a call, so there must not be another body. The value does not call the constant again: the kernel took it. -/
def mayInline (n : Name) (kind : Compiler.InlineAttributeKind) : M Bool := do
  match ← getConstInfo n with
  | .defnInfo d => return !(kind matches .macroInline) ||
      d.all.length == 1 && !(← read).consts.contains (Compiler.mkUnsafeRecName n)
  | .opaqueInfo _ => return !(kind matches .macroInline)
  | _ => return false

/-- The claims about `n` that steer the optimizer. A wrong one gives slower or larger code, or a program that does not
compile. -/
def mark (n : Name) : M Unit := do
  let c ← read
  if let some k := c.inline.find? n then
    let some kind := [.inline, .noinline, .macroInline, .inlineIfReduce, .alwaysInline][k]? | stop "ATTR" m!"{n}: unknown inline kind"
    unless Compiler.getInlineAttribute? (← getEnv) n == some kind do
      unless ← mayInline n kind do stop "ATTR" m!"{n}: Lean does not allow this inline mark on it"
      setEnv (← ofEx (Compiler.setInlineAttribute (← getEnv) n kind))
  if let some ps := c.specialize.find? n then
    let arity ← forallTelescopeReducing (← getConstInfo n).type fun xs _ => return xs.size
    unless ps.all (· < arity) && (ps.toList.zip (ps.toList.drop 1)).all fun (a, b) => a < b do stop "ATTR" m!"{n}: specialize {ps}"
    setEnv (← ofEx (Compiler.specializeAttr.setParam (← getEnv) n ps))
  for t in (c.tags.find? n).getD #[] do
    for a in [Compiler.nospecializeAttr, Compiler.weakSpecializeAttr, neverExtractAttr] do
      if a.ext.name == t then modifyEnv (a.ext.addEntry · n)
  if let some k := c.reducibility.find? n then
    let some s := [.reducible, .semireducible, .irreducible, .implicitReducible, .instanceReducible][k]?
      | stop "ATTR" m!"{n}: unknown reducibility"
    unless (← getReducibilityStatus n) == s do setReducibilityStatus n s
  if let some prio := c.instances.find? n then addInstance n .global prio

/-- Another body. The only ones that are used are those that Lean gives itself to the functions of a type: neither the kernel nor
a proof says anything about the others, also when the constant is opaque. -/
def redirect (n : Name) : M Unit := do
  let c ← read
  let info ← getConstInfo n
  if let some g := c.implementedBy.find? n then
    if Compiler.getImplementedBy? (← getEnv) n != some g then
      stop "ATTR" m!"{n}: implemented_by {g}{if info matches .opaqueInfo _ then ", and it is opaque" else ""}"

/-- The endings with which Lean 4.37.1 names code that it splits off from a function `f` (`Lean/Compiler/LCNF/`), and a number or none. -/
def endings : List (String × Bool) := [
  ("_redArg", false),       -- ReduceArity: `f` without the arguments that it does not use
  ("_boxed", false),        -- Types, `mkBoxedName`: `f` for calls that only know objects
  ("_boxed_const_", true),  -- ExplicitBoxing: a constant in its box
  ("_lam_", true),          -- LambdaLifting: a function in `f`
  ("_elam_", true),         -- LambdaLifting, before specialization
  ("_closed_", true)]       -- ExtractClosed: a closed term in `f`

/-- `n` is one of `own`, or a name that Lean's compiler gives to code split off from one: with one of `endings`, or `g._at_.f.spec_3`,
which is the function `g` specialized for `f`. -/
partial def ofOwn (own : List Name) (n : Name) : Bool := own.contains n || match n with
  | .str p s =>
    endings.any (fun (e, numbered) => if numbered then s.startsWith e && isNumber (s.drop e.length).copy else s == e) && ofOwn own p ||
    s.startsWith "spec_" && isNumber (s.drop 5).copy && (behind p.components).any (ofOwn own)
  | _ => false
where
  isNumber (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
  /-- What stands behind each `_at_`. -/
  behind : List Name → List Name
    | [] => []
    | c :: cs => (if c == `_at_ then [cs.foldl (·.appendCore ·) .anonymous] else []) ++ behind cs

/-- Notes who made the code that is new: `own` are the constants whose code this is. Code under another name of the file, or that has
code already, could take the place of the other. Every other name has to be one that Lean's compiler gives to a part of `own`. It can be a name
of the toolchain all the same: `X._at_.Y` specialized for `Z.spec_0` is called as `X` specialized in two steps. -/
def record (label : Name) (own : List Name) : M Unit := do
  let c ← read
  let made := (Compiler.LCNF.declOrderExt.getState (← getEnv)).1
  let fresh := made.take (made.length - (← get).seen)
  modify fun st => { st with seen := made.length }
  for n in fresh do
    if let some other := (← get).madeBy.find? n then stop "NAME" m!"{n}: code from {label} and from {other}"
    if c.consts.contains n && !own.contains n then stop "NAME" m!"{label} makes code for {n}, which is a constant of the file"
    if (c.base.getModuleIdxFor? n).isSome then stop "NAME" m!"{n} has code in the toolchain"
    unless ofOwn own n do stop "NAME" m!"{label} makes code for {n}, which is no name that Lean gives to a part of it"
    modify fun s => { s with madeBy := s.madeBy.insert n label }

/-- Lean decides what gets code. `compiled` only chooses for what it is asked: Lean gives none to the helpers of a recursion, which are definitions
too. A function that calls a constant without code does not compile, and its name is none of the toolchain (`Main.lean`), so it has no other code. -/
def compile (label : Name) (names : Array Name) : M Unit := do
  Lean.compileDecls names (logErrors := false)
  record label (names.toList.map fun m => (Compiler.isUnsafeRecName? m).getD m)

/-- The same term but for the names of bound variables: marks of binders, remarks, the kind of a `let` and all else are compared.
`ps` and `qs` are the level parameters of the two constants, the first of one stands for the first of the other. -/
unsafe def sameTerm (ps qs : List Name) (x y : Expr) : Bool := Id.run do
  let us := ps.map mkLevelParam
  let level (u v : Level) : Bool := u == v.instantiateParams qs us
  let mut seen : Std.HashSet (USize × USize) := {}
  let mut todo := #[(x, y)]
  while h : todo.size > 0 do
    let (a, b) := todo.back
    todo := todo.pop
    let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if seen.contains key then continue
    seen := seen.insert key
    match a, b with
    | .bvar i, .bvar j => unless i == j do return false
    | .sort u, .sort v => unless level u v do return false
    | .const n us, .const m vs => unless n == m && us.length == vs.length && (us.zip vs).all fun (u, v) => level u v do return false
    | .lit l, .lit k => unless l == k do return false
    | .app f a, .app g b => todo := (todo.push (f, g)).push (a, b)
    | .lam _ t a i, .lam _ s b j | .forallE _ t a i, .forallE _ s b j =>
      unless i == j do return false
      todo := (todo.push (t, s)).push (a, b)
    | .letE _ t v a i, .letE _ s w b j =>
      unless i == j do return false
      todo := ((todo.push (t, s)).push (v, w)).push (a, b)
    | .mdata d a, .mdata e b =>
      unless sameData d e do return false
      todo := todo.push (a, b)
    | .proj n i a, .proj m j b =>
      unless n == m && i == j do return false
      todo := todo.push (a, b)
    | _, _ => return false
  return true

/-- The same constant, field by field, but for the names of bound variables and of level parameters. -/
unsafe def sameButNames (a b : ConstantInfo) : Bool :=
  -- all that is no term, and no term may be missing: the derived `==` looks at every field that a later Lean may add too
  let rest (c : ConstantInfo) : ConstantInfo :=
    let val (v : ConstantVal) : ConstantVal := { v with levelParams := [], type := default }
    match c with
    | .axiomInfo v => .axiomInfo { v with toConstantVal := val v.toConstantVal }
    | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := default }
    | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := default }
    | .opaqueInfo v => .opaqueInfo { v with toConstantVal := val v.toConstantVal, value := default }
    | .quotInfo v => .quotInfo { v with toConstantVal := val v.toConstantVal }
    | .inductInfo v => .inductInfo { v with toConstantVal := val v.toConstantVal }
    | .ctorInfo v => .ctorInfo { v with toConstantVal := val v.toConstantVal }
    | .recInfo v => .recInfo { v with toConstantVal := val v.toConstantVal, rules := v.rules.map ({ · with rhs := default }) }
  let terms (c : ConstantInfo) : List Expr := c.type :: (c.value? (allowOpaque := true)).toList ++ match c with
    | .recInfo r => r.rules.map (·.rhs)
    | _ => []
  let ps := a.levelParams
  let qs := b.levelParams
  let (xs, ys) := (terms a, terms b)
  rest a == rest b && ps.length == qs.length && ps.eraseDups.length == ps.length && xs.length == ys.length &&
    (xs.zip ys).all fun (x, y) => sameTerm ps qs x y

/-- The constant is new, and the file has the same. -/
def agree (n : Name) : M Unit := do
  let some mine := (← getEnv).constants.find? n | stop "KERNEL" m!"{n} is in the file, and nothing makes it"
  let some c := (← read).consts[n]? | stop "KERNEL" m!"Lean makes {n}, the file does not have it"
  if unsafe sameConst c mine then return
  -- Lean makes fresh names for some constructions
  unless unsafe sameButNames c mine do stop "KERNEL" m!"{n} is not what Lean makes"
  note "same up to names of bound variables and level parameters" n

def inFile (n : Name) : M ConstantInfo := do match (← read).consts[n]? with | some i => pure i | none => stop "KERNEL" m!"no {n}"

def addBlock (v : InductiveVal) (types : List InductiveType) : M Unit := do
  let c ← read
  let has (n : Name) (last : String) := c.consts.contains (n.str last)
  addDecl (.inductDecl v.levelParams v.numParams types false)
  -- the kernel adds recursors for nested types that `Declaration.getNames` does not name; as in `addAuxRecs` of Lean
  for n in v.all do
    let mut i := 1
    while true do
      let env ← getEnv
      let some info := env.toKernelEnv.find? ((n.str "rec").appendIndexAfter i) | break
      let async ← env.addConstAsync info.name .recursor
      async.commitConst async.asyncEnv (info? := info)
      async.commitCheckEnv async.asyncEnv
      setEnv async.mainEnv
      i := i + 1
  for n in v.all do
    -- `addClass` computes its entry from the type
    if c.claims.classes.contains n then
      match addClass (← getEnv) n with | .ok e => setEnv e | .error e => stop "ATTR" e
  for n in v.all do
    let some (.inductInfo t) := (← getEnv).find? n | stop "KERNEL" m!"no {n}"
    let [ctor] := t.ctors | continue
    let fields := (c.claims.projections.filter (·.2.1 == ctor)).qsort (·.2.2 < ·.2.2)
    if fields.isEmpty then continue
    unless fields.mapIdx (fun i f => f.2.2 == i) |>.all (·) do stop "ATTR" m!"{n}: projections"
    -- the binder marks of the parameters are the user's (`(α)` or `{α}`): taken from the type in the file
    let decls ← fields.mapM fun (p, _) => do
      let info ← inFile p
      return { ref := .missing, projName := p, paramInfoOverrides := (binders info.type t.numParams).map some : StructProjDecl }
    mkProjections n decls (isClass (← getEnv) n)
  Lean.compileDecls v.all.toArray (logErrors := false)
  for n in v.all do
    for (last, make) in constructions do if has n last then make n
  for n in v.all do if has n "brecOn" then mkBRecOn n
  -- these constants are compared with the file at the end, like all others. If the file has one of these names from elsewhere, before
  -- the type, then Lean cannot add its own, and this is an error
  record v.name (types.flatMap withCode)
where
  /-- What Lean compiles for a type. All else that it makes has no code. -/
  withCode (t : InductiveType) : List Name :=
    [(t.name.str "ctorIdx").str "_impl", t.name.str "ctorElim"] ++ t.ctors.map (·.name.str "elim")
  -- a type that Lean makes itself, such as `T.below` of a predicate, has only some of them; what is absent is missing for its users
  constructions : List (String × (Name → MetaM Unit)) := [("casesOn", (mkCasesOn ·)), ("recOn", (mkRecOn ·)), ("ctorIdx", (mkCtorIdx ·)),
    ("ctorElim", (mkCtorElim ·)), ("noConfusionType", (mkNoConfusion ·)), ("below", (mkBelow ·))]
  binders : Expr → Nat → List BinderInfo
    | .forallE _ _ b i, k + 1 => i :: binders b k
    | _, _ => []

def addConst (c : ConstantInfo) : M Unit := do
  match c with
  | .thmInfo v => addDecl (.thmDecl v)
  | .opaqueInfo v => addDecl (.opaqueDecl v)
  | .defnInfo v => addDecl (.defnDecl v)
  | _ => stop "KERNEL" m!"{c.name} is no definition"

/-- What shows something in a run and is, for the kernel, its last argument or what this gives. An equation does not see it. `dbgSleep` is no such
function: it changes time only. -/
def shows : List Name := [``dbgTrace, ``dbgTraceIfShared, ``dbgStackTrace]

/-- All that `start` leads to by `next`, until one is stopped at: that one. -/
def walk (start : Array Name) (next : Name → Except Name (Array Name)) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match next n with | .ok more => todo := todo ++ more | .error m => return some m
  return none

/-- One of `shows` that the program can reach, if it has an equation of its own, from a `csimp` pair or an `f._unsafe_rec`. It is asked of the whole program, in
both of its representations and down to the toolchain: a function that is given to another one can bring the effect with it. -/
def shown? (c : Ctx) : Option Name :=
  if c.claims.csimp.isEmpty && !c.consts.toList.any (fun (n, _) => (Compiler.isUnsafeRecName? n).isSome) then none else
  -- of a theorem nothing runs, but a `csimp` pair can bring in a function of the toolchain that only the theorem names
  walk (c.consts.toArray.map (·.1) ++ c.claims.csimp.map (·.2.1)) fun n =>
    if shows.contains n then .error n else match c.consts[n]? <|> c.base.find? n with
      | none | some (.thmInfo _) => .ok #[]
      | some i => .ok (mentions i)

/-- A function: its name, and `f._unsafe_rec`. -/
abbrev Group := List (Name × DefinitionVal)

/-- Two functions of one group of which the first does not lead to the second. Lean makes groups only of functions that all lead to each
other. -/
def apart (group : Group) : Option (Name × Name) :=
  let calls (d : DefinitionVal) := let used := d.value.getUsedConstants; group.filter fun (_, d) => used.contains d.name
  group.findSome? fun (f, d) =>
    let reached := group.foldl (init := calls d) fun r _ => r ++ (r.flatMap (calls ·.2)).filter fun (g, _) => !r.any (·.1 == g)
    if group.length ≤ 1 then none else (group.find? fun (g, _) => !reached.any (·.1 == g)).map fun (g, _) => (f, g)

/-- Is the value of `e` that of a recursion? The fixed points of Lean's constructions: `T.brecOn`, which only a recursive type has, and those of well-founded
recursion, `partial_fixpoint` and the predicates of `inductive_fixpoint` and `coinductive_fixpoint`. It has to be what the term gives, and not somewhere in it: a part of a tuple, or through a definition of the file that
has no recursion in code of its own, as `f._unary`. -/
partial def recursion (env : Environment) (consts : Std.HashMap Name ConstantInfo) (e : Expr) : Bool := match e.getAppFn with
  | .const n _ =>
    if [``WellFounded.fix, ``WellFounded.Nat.fix, ``Lean.Order.fix, ``Lean.Order.lfp_monotone].contains n || isBRecOnRecursor env n then true
    else !consts.contains (Compiler.mkUnsafeRecName n) && ((consts[n]?.bind (·.value?)).map (recursion env consts)).getD false
  | .lam _ _ b _ | .proj _ _ b => recursion env consts b
  | _ => false

/-- The types of `Init` and `Std` whose value is an object that the kernel knows nothing about, with a type beside it that the object does not
know; and the functions that use one as it is (`_sizeOf_inst` comes with each structure that has one in it). With all else below these names, now and in a later Lean, a term can take the object out, and say that it
belongs to another state or holds another type. -/
def cells : List (Name × List String) := [(``ST.Ref, ["get", "set", "swap", "ptrEq", "modify", "modifyGet", "toMonadStateOf", "_sizeOf_inst"]),
  (``IO.Promise, ["new", "resolve", "result?", "result!", "resultD", "isResolved", "_sizeOf_inst"])]

/-- Does `e` take the world of an action, or one of `cells`, apart? `own` are the constants of the file. -/
def takesApart (own : Name → Bool) (e : Expr) : Option Name :=
  let found := e.find? fun
    | .const n _ =>
      let m := privateToUserName n
      [`ST.Internal, ``ST.RefPointed].any (·.isPrefixOf n) || !own n && cells.any fun (t, uses) => t.isPrefixOf m && m != t && !(uses.map t.str).contains m
    | .proj t .. => cells.any (·.1 == t)
    | _ => false
  found.map fun | .proj t .. => t | e => e.constName!

def finish (n : Name) : M Unit := modify fun s => { s with done := s.done.insert n }

mutual

/-- Puts what `n` needs, `n` and its code into the environment. -/
partial def ensure (n : Name) : M Unit := do
  let c ← read
  if (c.base.find? n).isSome || (← get).done.contains n then return
  let some info := c.consts[n]? | stop "KERNEL" m!"no constant {n}"
  if let some f := Compiler.isUnsafeRecName? n then
    unless c.consts.contains f do stop "REC" m!"{n} without {f}"
    ensure f
    unless (← get).done.contains n do stop "REC" m!"{n} is not part of {f}"
    return
  if (← get).open_.contains n then stop "KERNEL" m!"{n} needs itself"
  modify fun s => { s with open_ := s.open_.insert n }
  match info with
  | .ctorInfo v => ensure v.induct
  | .recInfo v => ensure (v.all.headD .anonymous)
  | .inductInfo v =>
    modify fun s => { s with open_ := v.all.foldl (·.insert ·) s.open_ }
    let types ← v.all.mapM fun t => do
      let .inductInfo w ← inFile t | stop "KERNEL" m!"{t} is no type"
      return { name := t, type := w.type, ctors := ← w.ctors.mapM fun k => return { name := k, type := (← inFile k).type } : InductiveType }
    for t in types do for e in t.type :: t.ctors.map (·.type) do for m in e.getUsedConstants do unless v.all.contains m do ensure m
    addBlock v types
    for (m, _) in c.consts do
      if !(← get).done.contains m && (← getEnv).constants.contains m then
        finish m
        mark m
        if (← getEnv).contains m then enableRealizationsForConst m
  | .axiomInfo _ => stop "KERNEL" m!"{n} is an axiom"
  | .quotInfo _ => stop "KERNEL" m!"{n} is a quotient constant"
  | .thmInfo _ =>
    place info
    if c.claims.csimp.any (·.2.2 == n) then
      -- the entry is computed from the statement; everything the theorem speaks about is compiled already. Equal for the kernel is not the same effect: `shown?`
      unless (← collectAxioms n).all allowedAxioms.contains do stop "ATTR" m!"csimp {n} rests on an axiom"
      Compiler.CSimp.add n .global
  | .defnInfo _ | .opaqueInfo _ => code info

/-- The constant alone, after what it needs. -/
partial def place (info : ConstantInfo) : M Unit := do
  for m in mentions info do unless m == info.name do ensure m
  if (← get).done.contains info.name then return
  let n := info.name
  if n.isStr && n.getString!.startsWith "_sparseCasesOn" then
    if let some (ind, ctors) ← sparseShape? info.type then
      let shape? ← withoutModifyingEnv do
        try
          let name ← mkSparseCasesOn ind ctors
          let some own := (← getEnv).find? name | return none
          unless own.levelParams == info.levelParams && own.type == info.type && own.value? == info.value? do return none
          return getSparseCasesOnInfoCore (← getEnv) name
        catch _ => return none
      if let some shape := shape? then
        modifyEnv fun env => (sparseInfoExt.insert env n shape)
        modifyEnv (markSparseCasesOn · n)
      else note "looks like a sparse casesOn and is none" n
  addConst info
  finish n
  if (← read).claims.matchers.contains n then
    let some i ← matcherInfo? info.levelParams info.type | stop "ATTR" m!"{n} has not the type of a match function"
    modifyEnv (Meta.Match.Extension.addMatcherInfo · n i)
  mark n
  -- last, because proofs about `n` see the entries of this moment
  enableRealizationsForConst n

partial def code (info : ConstantInfo) : M Unit := do
  let c ← read
  let n := info.name
  -- the kernel says nothing about such a definition, and one that is `unsafe` can change what another one reads. Lean's elaborator makes none that is
  -- partial but `f._unsafe_rec`: a `partial def` is opaque
  if info.isPartial || info.isUnsafe then stop "REC" m!"{n} is {if info.isUnsafe then "unsafe" else "partial, and not the code of a recursive function"}"
  place info
  let u := Compiler.mkUnsafeRecName n
  match c.consts[u]? with
  | some (.defnInfo d) =>
    -- done with another function of its group, and only then: no `_unsafe_rec` is passed over without its equation
    if (← get).equations.any (·.1 == n) then return
    let group : List (Name × DefinitionVal) ← d.all.mapM fun (m : Name) => match (c.consts[m]? : Option ConstantInfo), Compiler.isUnsafeRecName? m with
      | some (ConstantInfo.defnInfo d), some f => pure (f, d)
      | _, _ => stop "REC" m!"{u}: its group has {m}"
    unless group.any (·.1 == n) do stop "REC" m!"{u} is not in its own group"
    let own := group.map (·.2.name)
    for (f, _) in group do
      let some i := c.consts[f]? | stop "REC" m!"no {f}"
      modify fun s => { s with open_ := s.open_.insert f }
      unless i matches .defnInfo _ | .opaqueInfo _ do stop "REC" m!"{f} is no definition"
      if (← get).madeBy.contains f then stop "REC" m!"{f} has code already"
      place i
      redirect f
    for (_, d) in group do
      for m in mentions (.defnInfo d) do unless own.contains m do ensure m
    addDecl (.mutualDefnDecl (group.map (·.2)))
    for m in own do finish m
    for (f, d) in group do
      let some i := c.consts[f]? | stop "REC" m!"no {f}"
      unless d.safety == .partial do stop "REC" m!"{d.name} is not what Lean makes for a recursive function: it is not partial"
      -- marks such as `borrow` are in the type, and the compiler reads the type of the second one
      unless i.levelParams == d.levelParams && unsafe sameExpr i.type d.type do stop "REC" m!"{d.name} has another type than {f}"
      if i matches .opaqueInfo _ then stop "REC" m!"{f} is opaque, and its code is {d.name}"
      let value := d.value.replace fun e => match e with
        | .const m us => (Compiler.isUnsafeRecName? m).map (mkConst · us)
        | _ => none
      -- proved at the end: the proof may use lemmas that come later in the file
      modify fun s => { s with equations := s.equations.push (f, d.levelParams, value) }
      if d.value.getUsedConstants.any own.contains then
        unless (i.value?.map (recursion (← getEnv) c.consts)).getD false do stop "REC" m!"{f} calls itself in {d.name}, and its term has no recursion"
    if let some (f, g) := apart group then stop "REC" m!"{f} and {g} are in one group, and the code of {f} does not lead to {g}"
    if group.any fun (f, _) => c.compiled.contains f then compile n own.toArray else note "recursive, and has no code" n
  | some _ => stop "REC" m!"{u} is no definition"
  | none =>
    redirect n
    if c.compiled.contains n then compile n #[n]

end

/-- The functions of the runtime that code of a claimed function may call, each for the definition beside it: those of the gate, and three that today's kernels reach. -/
def runtime (n : Name) : Bool := quiet n || [``Nat.decLe, ``Nat.pow, ``UInt64.toBitVec].contains n

/-- The types whose values it may use, beside propositions and classes: what today's kernels reach. The last three hold proofs and instances. -/
def plain : List Name := [``UInt64, ``Nat, ``Fin, ``BitVec, ``Bool, ``Ordering, ``PUnit, ``PProd, ``Std.Packages.PreorderOfLEArgs,
  ``Std.Packages.LinearPreorderOfLEArgs, ``Std.Packages.LinearOrderOfLEArgs]

/-- The first constant that `start` reaches, in its term or in its code and down to the toolchain, and that a claimed function may not. Allowed are `runtime`, safe definitions without other
code, types as said at `plain`, and theorems, which do not run. All else is not: `ST`, `IO`, cells and tasks stand on types or functions that are not listed. -/
def beyond? (env : Environment) (start : Name) : Option Name := walk #[start] fun n => do
  if runtime n then return #[]
  -- `withPtrEq` has no mark, and the compiler itself puts a comparison of addresses in its place: the only such definition (`checkComputable` in `LCNF/ToLCNF.lean`)
  if (getExternAttrData? env n).isSome || (Compiler.getImplementedBy? env n).isSome || n == ``withPtrEq then throw n
  match env.find? n with
  | some (.defnInfo d) =>
    unless d.safety == .safe || (Compiler.isUnsafeRecName? n).isSome do throw n
    return d.value.getUsedConstants ++ ((Compiler.CSimp.ext.getState env).map.find? n).toArray.map (·.toDeclName) ++
      #[Compiler.mkUnsafeRecName n].filter env.contains
  | some (.inductInfo v) => if plain.contains n || isClass env n || v.type.getForallBody.isProp then return #[] else throw n
  | some (.ctorInfo v) => return #[v.induct]
  | some (.recInfo v) => return v.all.toArray
  | some (.thmInfo _) => return #[]
  | _ => throw n

/-- The functions that the claim is about: from words to a word, `beyond?` finds nothing, and no proof in them rests on another axiom. -/
def claimed : M (Array Name) := do
  let c ← read
  (c.consts.toArray.map (·.1)).qsort Name.lt |>.filterM fun n => do
    unless c.compiled.contains n && (Compiler.isUnsafeRecName? n).isNone do return false
    let words : Bool ← show MetaM Bool from do forallTelescopeReducing (← getConstInfo n).type fun xs r => do
      return !xs.isEmpty && (← ((← xs.mapM inferType).push r).allM fun t => return (← whnfR t).isConstOf ``UInt64)
    unless words && n.toString.toName == n do return false -- the list is a text
    if let some m := beyond? (← getEnv) n then note s!"not claimed, it reaches {m}" n; return false
    unless (← collectAxioms n).all allowedAxioms.contains do note "not claimed, a proof in it rests on an axiom" n; return false
    return true

/-- Everything of the file, in the order of the source text as far as the file tells it. -/
def everything : M Unit := do
  let c ← read
  -- also what gives a function another body or calling convention, adds to the compiler or runs before `main`
  for (n, k) in c.claims.others do
    unless madeAgain.contains n || withoutEffect.contains n do stop "ATTR" m!"{k} entries of {n}"
  once
  let placed := c.claims.position.filter (c.consts.contains ·.1) |>.qsort fun a b =>
    a.2.1 < b.2.1 || a.2.1 == b.2.1 && (a.2.2 < b.2.2 || a.2.2 == b.2.2 && Name.lt a.1 b.1)
  let positions : NameSet := placed.foldl (fun s (n, _) => s.insert n) {}
  -- an equation for the compiler that has no position, as the rewrites of `build-exe` have none, follows its function
  let mut follow : NameMap (Array Name) := {}
  for (f, g, t) in c.claims.csimp do
    -- Lean itself takes an `opaque` or a definition too, and looks at no proof
    let some (.thmInfo i) := c.consts[t]? | stop "ATTR" m!"csimp {t}, which is no theorem of the file"
    let some (_, .const f' _, .const g' _) := i.type.eq? | stop "ATTR" m!"csimp {t}: its statement is not that a constant equals a constant"
    unless f == f' && g == g' do stop "ATTR" m!"csimp {t} for {f} and {g}, and the theorem is about {f'} and {g'}"
    unless positions.contains t do follow := follow.insert f ((follow.find? f).getD #[] |>.push t)
  -- The world that an `IO` or `ST` action is given is a value for the kernel, and nothing in a run. A term that runs an action and gives the old one back equals
  -- a term that runs none, and a program could compare what both leave in a reference. Who never names its type cannot write such a term
  for (n, i) in c.consts do for e in i.type :: (i.value? (allowOpaque := true)).toList do
    if let some m := takesApart c.consts.contains e then stop "WORLD" m!"{n} uses {m}, which takes the world of `IO` or `ST`, or what stands for an object, apart"
  if let some n := shown? c then stop "EFFECT" m!"the program can reach {n}, and it has an equation that does not see what this shows"
  for (n, _) in placed do
    ensure n
    for t in (follow.find? n).getD #[] do ensure t
  for n in (c.consts.toArray.map (·.1)).qsort Name.lt do
    if let some f := Compiler.isUnsafeRecName? n then
      ensure f
      unless (← get).equations.any (·.1 == f) do stop "REC" m!"{n} is there, and no equation was asked of it"
    else ensure n
  for (f, levels, value) in (← get).equations do equationHolds f levels value
  let env ← getEnv
  -- the constants of the file and the new ones of the environment are the same set, and each is the same: also a constructor or
  -- recursor that no type makes, which `ensure` passes over
  for (n, _) in c.consts do agree n
  for (n, _) in env.toKernelEnv.constants.map₂.toList do agree n
  for (n, g) in c.implementedBy do
    unless Compiler.getImplementedBy? env n == some g do stop "ATTR" m!"{n}: implemented_by {g} is not used"
  unless (← get).madeBy.contains `main do stop "MAIN" "no code for `main`"
where
  /-- Of two entries for one name only one would be used. -/
  once : M Unit := do
    let c := (← read).claims
    for (what, ns) in [("inline", c.inline.map (·.1)), ("reducibility", c.reducibility.map (·.1)), ("specialize", c.specialize.map (·.1)),
        ("instance", c.instances.map (·.1)), ("class", c.classes), ("code", c.compiled), ("position", c.position.map (·.1)),
        ("match", c.matchers), ("projection", c.projections.map (·.1)), ("csimp", c.csimp.map (·.2.2)), ("implemented_by", c.implementedBy.map (·.1))] ++ tagNames.map (fun t => (t.toString, (c.tags.filter (·.2 == t)).map (·.1))) do
      let mut seen : NameSet := {}
      for n in ns do
        if seen.contains n then stop "ATTR" m!"two entries of {what} for {n}"
        seen := seen.insert n

end CleanBuild
