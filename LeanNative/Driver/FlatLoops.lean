import LeanNative.Driver.LoopCells
import LeanNative.Driver.PinnedModule
import LeanNative.Driver.ReplaceGate
import LeanNative.Transform.FlatLoops

/-! # Loop variables as arguments, in a program that is compiled already (`LeanNative/Driver/FlatLoops.lean`)

Stock's result stays for every function, and so does its C text. After the file is finished, every definition `f` with a loop of
`Transform/FlatLoops.lean` gets an equal one, `f._flat.<digest of the source>`, in which each such loop is replaced. Lean's
kernel checks it and the theorem that they are equal, and Lean compiles it as if it stood at the end of the file. In the module
for our backend, `f` then calls it: same symbol, same parameters, same borrow flags. No other declaration changes.

The theorem is about values. That the compiled code does the same rests on the checks here (`followsHere`, `addFlat`, `install`), one by one:
* `f`, compiled again at the end of the file, gives the code that stock's C text holds. So nothing said later about `f` or what
  it uses (`implemented_by`, `csimp`, `extern`, `init`, a compiler pass) makes a difference between then and now.
* No such attribute is on `f` or a helper that Lean made for it, on the new function or one of its helpers, or on a
  constant that the replaced loop or the new one consists of. The body of the loop may have effects; it is passed on as it is.
* The loop is the library's, written with the library's own instances: the left side of the theorem is the term itself, not one
  that unfolds to it.
A step that fails, or that panics, leaves `f` as it was, and the receipt says why. So does a new function that would allocate more
in its loops than `f` (`Driver/LoopCells.lean`).

Not covered: that two results are the same object in memory (`ptrEq`); loops in `partial` and structurally recursive
definitions, over other collections, and `while` in other monads than `Id`. -/

namespace LeanNative.Driver.FlatLoops
open Lean Meta LeanNative.IR LeanNative.Transform.FlatLoops

abbrev offFlag := "--no-flat-loops"

/-- The module with the loops that pass their variables as arguments. -/
def pinned : PinnedModule where
  moduleName := `LeanNative.Transform.FlatLoops
  recorded := record_digest% LeanNative.Transform.FlatLoops
  notes := record_notes% LeanNative.Transform.FlatLoops

/-! ## The equal definition -/

/-- The variables of a tuple written with the constructor, and whether it is an `MProd`. -/
def tuple? : Expr → Option (Bool × Nat)
  | .mdata _ e => tuple? e
  | .app (.app (.app (.app (.const c _) _) _) _) rest =>
    if c == ``Prod.mk || c == ``MProd.mk then
      let isMProd := c == ``MProd.mk
      match tuple? rest with
      | some (m, n) => some (isMProd, if m == isMProd then n + 1 else 2)
      | none => some (isMProd, 2)
    else none
  | _ => none

/-- The shape that `e`, `@forIn m ρ α inst β range init f`, seems to have. The theorem says whether it has. -/
def shape? (e : Expr) : Option Shape := do
  guard (e.isAppOfArity ``ForIn.forIn 8)
  let kind ← Kind.of? (e.getArg! 1)
  let (isMProd, vars) ← tuple? (e.getArg! 6)
  return { kind, isMProd, vars := min vars maxVars }

/-- The shapes in a term. -/
def shapesOf (e : Expr) : Array Shape := Id.run do
  let mut found := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while h : 0 < todo.size do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
    if let some s := shape? e then unless found.contains s do found := found.push s
  return found

/-- The loop with arguments that stands for `e`, and the theorem of `s` for it. Its left side has to be `e` itself: a user's
    instance that unfolds to the library's is another term, and its code can be another. -/
def replacement? (e : Expr) (s : Shape) : MetaM (Option (Expr × Expr)) := do
  let c ← mkConstWithFreshMVarLevels s.eqName
  let (xs, _, type) ← forallMetaTelescope (← inferType c)
  let some (_, lhs, rhs) := type.eq? | return none
  unless ← withReducible (isDefEq lhs e) do return none
  unless (← instantiateMVars lhs) == e do return none
  return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN c xs))

/-- `value` with every such loop replaced, and a proof that it is equal. -/
def flatten (value : Expr) : MetaM (Expr × Expr) := do
  let ctx ← Simp.mkContext (congrTheorems := ← getSimpCongrTheorems) (config := {
    zeta := false, beta := false, eta := false, proj := false, decide := false, zetaDelta := false, letToHave := false,
    zetaUnused := false, zetaHave := false })
  let pre (e : Expr) : SimpM Simp.Step := do
    let some s := shape? e | return .continue
    let some (rhs, proof) ← replacement? e s | return .continue
    return .visit { expr := rhs, proof? := some proof }
  let (r, _) ← Simp.main value ctx (methods := { pre })
  let some proof := r.proof? | throwError "no loop of the library with these variables"
  return (r.expr, proof)

/-! ## What the program says about its functions -/

/-- `act` in `env`, apart from the elaboration of the program. A message, a panic, which only prints, and output count as errors. -/
def alone {α : Type} (env : Environment) (act : CoreM α) : IO (Except String (α × Environment)) := do
  let steps ← IO.getNumHeartbeats
  try
    let (said, r) ← IO.FS.withIsolatedStreams (m := IO) <|
      (act.toIO { fileName := "", fileMap := "".toFileMap } { env }).toBaseIO
    match r with
    | .error e => return .error (e.toString ++ said)
    | .ok (a, s) =>
      let said := said ++ String.join (← s.messages.toList.mapM (·.toString))
      return if said.isEmpty then .ok (a, s.env) else .error said
  finally IO.setNumHeartbeats steps

/-- The constants whose code this file or an import outside the toolchain replaces, with the attribute. Nothing is replaced in a
    program that extends the compiler. -/
unsafe def replacedUnsafe (env : Environment) : IO (Array (Name × String)) := do
  let mut mods := #[← mkModuleData env]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless ← isToolchainModule m do mods := mods.push d
  let passes := [Compiler.LCNF.passManagerExt.name, Compiler.LCNF.Simp.ConstantFold.folderExt.name]
  let mut all := #[]
  for d in mods do
    if d.entries.any fun (ext, es) => passes.contains ext && !es.isEmpty then
      throw <| .userError "the program extends the compiler"
    match (Replace.Gate.replaced d).run {} with
    | .ok names _ => all := all ++ names
    | .error e _ => throw <| .userError e
  return all

@[implemented_by replacedUnsafe]
opaque replaced (env : Environment) : IO (Array (Name × String))

/-- An error for the first of `names` that is in `attrs`. -/
def refuseReplaced (attrs : Array (Name × String)) (names : Name → Bool) : CoreM Unit := do
  if let some (n, what) := attrs.find? (names ·.1) then throwError "{n} has {what}"

/-- A table of the compiler that has no public name. -/
elab "specCacheExt%" : term =>
  return mkConst (mkPrivateNameCore `Lean.Compiler.LCNF.Specialize `Lean.Compiler.LCNF.Specialize.specCacheExt)

private def specCacheExt : SimplePersistentEnvExtension Compiler.LCNF.Specialize.CacheEntry Compiler.LCNF.Specialize.Cache :=
  specCacheExt%

/-- Compiles `n`. Of the helpers made for this file, only those of `known` are used again: another can hold code from before an
    attribute was set. A boxed literal is always the same. The tables that say so are as before afterwards, for the next function.
    Lean removes what is left over from a constant that it takes out of a function only if the constant is new. Here it is not, as
    `f` made it, so with `clean` Lean's own pass for that runs then. -/
def compileFresh (n : Name) (known : Array Name := #[]) (clean := true) : CoreM Unit := do
  let mine (helper : Name) := known.any helper.isPrefixOf
  let before ← getEnv
  modifyEnv fun env =>
    let env := specCacheExt.toEnvExtension.modifyState env fun s =>
      let kept := s.state.2.map₂.foldl (fun m k h => if mine h then m.insert k h else m) {}
      { s with state := (s.state.1, { s.state.2 with map₂ := kept }) }
    Compiler.LCNF.auxDeclCacheExt.modifyState env fun (keys, all) =>
      let literal (k : Compiler.LCNF.AuxDeclCacheKey) := k.pu == .impure && k.decl.params.isEmpty
      (keys, all.foldl (fun m k h => if literal k || mine h then m else m.erase k) all)
  if clean then modifyEnv (Compiler.LCNF.passManagerExt.modifyState · fun (names, ps) => (names, { ps with
    monoPassesNoLambda := ps.monoPassesNoLambda.flatMap fun p =>
      if p.name == `extractClosed then #[p, .mkPerDeclaration `elimDeadVars .mono (·.elimDeadVars)] else #[p] }))
  Compiler.LCNF.main #[n] {}
  modifyEnv fun env =>
    let env := Compiler.LCNF.passManagerExt.setState env (Compiler.LCNF.passManagerExt.getState before)
    let env := specCacheExt.toEnvExtension.setState env (specCacheExt.toEnvExtension.getState before)
    Compiler.LCNF.auxDeclCacheExt.setState env (Compiler.LCNF.auxDeclCacheExt.getState before)

def addChecked (d : Declaration) : CoreM Unit := do
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats (← getOptions)).toUSize defaultMaxRecDepth.toUSize d none with
  | .ok env => setEnv env
  | .error e => throwKernelException e

/-! ## One function -/

/-- `f` has the code that its definition gives at the end of the file, and nothing replaces it or a helper made for it.
    Returns `f` and all functions of this file that it reaches. -/
def followsHere (info : DefinitionVal) (name : Name) (attrs : Array (Name × String)) : CoreM (Array Name) := do
  let env ← getEnv
  let helper (n : Name) := n == info.name || !env.contains n
  let reached ← BuildExe.reachedHere info.name
  refuseReplaced attrs (reached.filter helper).contains
  addChecked <| .defnDecl { info with name, all := [name] }
  let start ← getEnv
  let same (clean : Bool) : CoreM Bool := do
    setEnv start
    compileFresh name (clean := clean)
    BuildExe.sameCode info.name name
  unless ← same true <||> same false do throwError "stock's code is not what the definition gives at the end of the file"
  return reached

/-- Adds the equal definition `name` and the theorem, compiles it, and returns the functions made for it. Of the program's own
    it calls some of `known`, for which `followsHere` holds. -/
def addFlat (info : DefinitionVal) (name : Name) (attrs : Array (Name × String)) (known : Array Name) : CoreM (Array Name) := do
  let before ← getEnv
  let (value, proof) ← (flatten info.value).run'
  let levels := info.levelParams.map mkLevelParam
  addChecked <| .defnDecl { info with name, value, all := [name] }
  let equal := mkApp3 (mkConst ``Eq [← (getLevel info.type).run']) info.type (mkConst info.name levels) (mkConst name levels)
  let thm := name ++ `eq
  addChecked <| .thmDecl { name := thm, levelParams := info.levelParams, type := equal, value := proof }
  let own ← collectAxioms info.name
  if let some ax := (← collectAxioms thm).find? fun ax => !own.contains ax && !Replace.Gate.allowedAxioms.contains ax then
    throwError "the theorem uses the axiom {ax}"
  compileFresh name known
  let old := Compiler.LCNF.impureExt.getState before
  let (others, made) := (← BuildExe.reachedHere name).partition old.contains
  if let some n := others.find? (!known.contains ·) then throwError "the new function calls {n}, and the old one does not"
  refuseReplaced attrs made.contains
  let was := LoopCells.ofRoot before info.name (!before.contains ·)
  let now := LoopCells.ofRoot (← getEnv) name made.contains
  if now.more was then throwError "the new function allocates more in its loops: cells by depth {now}, before {was}"
  return made

/-! ## The program -/

/-- What was done: the definitions with another form, and those with such a loop that kept theirs, with the reason. -/
structure Report where
  flat : Array Name := #[]
  kept : Array (Name × String) := #[]
  deriving Inhabited

/-- What a receipt says about it. -/
def Report.fields (r : Report) : List (String × Json) :=
  let kept := r.kept.toList.map fun (n, why) => (n.toString, Json.str why)
  [("path", .str (if r.flat.isEmpty then "ordinary" else "flat")), ("definitions", toJson (r.flat.map (·.toString)))] ++
    if kept.isEmpty then [] else [("kept", Json.mkObj kept)]

/-- A function with another form. -/
structure Flat where
  name : Name
  /-- Its symbol, that of the new function, and those of all functions made for it. -/
  symbol : String
  target : String
  made : Array String

/-- The definitions of this file that have a loop of `Transform/FlatLoops.lean` and code of their own. -/
def candidates (env : Environment) : Array (DefinitionVal × Array Shape) :=
  let code := Compiler.LCNF.impureExt.getState env
  let found := env.constants.foldStage2 (s := #[]) fun found _ info =>
    match info with
    | .defnInfo d =>
      let need := if d.safety == .safe && code.contains d.name then shapesOf d.value else #[]
      -- `main` has another calling convention
      if need.isEmpty || d.name == `main then found else found.push (d, need)
    | _ => found
  found.qsort fun a b => a.1.name.quickLt b.1.name

/-- `m` with a call of its other form as the body of `f`. `new` holds the other form and what was made for it. The other form
    takes and returns what `f` does, stock's C text knows none of the names, and it holds every constant they read. -/
def install (m new : LNIR0.Module) (reasons : List (String × String)) (stockC : String) (f : Flat) : Except String LNIR0.Module := do
  let [d] := m.decls.filter (·.name == f.symbol) | throw "stock C has it"
  let mut decls := []
  for s in f.made do
    unless (stockC.splitOn s).length == 1 do throw s!"stock's C text has the name {s}"
    let [n] := new.decls.filter (·.name == s) | throw s!"{s} is not native code: {(reasons.lookup s).getD "missing"}"
    decls := decls ++ [n]
  let some t := decls.find? (·.name == f.target) | throw "no new function"
  unless t.retTy == d.retTy && t.params.map (fun p => (p.ty, p.borrow)) == d.params.map (fun p => (p.ty, p.borrow)) do
    throw "the new function takes its arguments in another way"
  let called := decls.flatMap (·.body.callees)
  let sigs := new.externSigs.filter fun s => called.contains s.1 && !m.externSigs.any (·.1 == s.1)
  if let some s := sigs.find? fun s => new.constReads.any (·.1 == s.1) then throw s!"{s.1} is not in stock's C text"
  let result := d.maxVar + 1
  let d' := { d with body := .call result d.retTy f.target (d.params.map (·.id)) (.ret result), «recursive» := false }
  return { m with decls := decls ++ m.decls.map (fun e => if e.name == f.symbol then d' else e), externSigs := m.externSigs ++ sigs }

/-- The pinned loops that the definitions need, added to `env`, and what the program replaces: none of what they consist of. -/
def withLoops (env : Environment) (need : Array Shape) (load : IO (Except String ModuleData)) :
    IO (Except String (Array (Name × String) × Environment)) := alone env do
  if env.header.isModule then throwError "a file of the module system"
  let attrs ← replaced env
  addPinned (← ofExcept (← load)) pinned.notes (need.map (·.eqName))
  for s in need do
    let used := (Replace.Gate.closure (← getEnv).find? s.eqName).1
    refuseReplaced attrs used.contains
  return attrs

/-- `classify` for the module with flat loops, or for `m` if there are none in the end. `tell` hears what was done. `digest` is
    that of the source. -/
def withFlat (digest : String) (tell : Report → IO Unit) (load : IO (Except String ModuleData) := pinned.load) :
    BuildExe.Rework := fun classify m fallbacks stockC => do
  let env ← getEnv
  let found := candidates env
  if found.isEmpty then return ← classify m fallbacks
  let mut kept := #[]
  let mut flats : Array Flat := #[]
  let mut new := env
  match ← withLoops env (found.foldl (init := #[]) fun all (_, s) => all ++ s.filter (!all.contains ·)) load with
  | .error why => kept := found.map (·.1.name, why)
  | .ok (attrs, withLoops) =>
    new := withLoops
    for (info, _) in found do
      let name := .str (.str info.name "_flat") digest
      let one ← match ← alone env (followsHere info name attrs) with
        | .error why => pure (.error why)
        | .ok (known, _) => alone new (addFlat info name attrs known)
      match one with
      | .error why => kept := kept.push (info.name, why)
      | .ok (made, next) =>
        new := next
        let symbol := LCNFIngest.mangleDeclName ""
        flats := flats.push { name := info.name, symbol := symbol info.name, target := symbol name, made := made.map symbol }
  unless flats.isEmpty do
    match ← alone new (BuildExe.ingestValidatedForMode m.moduleName .hybrid) with
    | .error why => kept := kept ++ flats.map (·.name, why)
    | .ok ((others, reasons), _) =>
      -- a function whose new form does not reach the native module goes back to its own body, and the rest is tried again
      for _ in [0:flats.size + 1] do
        let mut changed := m
        let mut done := #[]
        for f in flats do
          match install changed others reasons stockC f with
          | .error why => kept := kept.push (f.name, why)
          | .ok next => changed := next; done := done.push f
        if done.isEmpty then break
        match ← alone env (classify changed fallbacks) with
        | .error why => kept := kept ++ done.map (·.name, why); break
        | .ok (r, _) =>
          let native (s : String) := r.1.decls.any (·.name == s)
          let (whole, lost) := done.partition fun f => native f.symbol && f.made.all native
          if lost.isEmpty then
            tell { flat := done.map (·.name), kept }
            return r
          kept := kept ++ lost.map (·.name, "the new function is not native code")
          flats := whole
  tell { kept }
  classify m fallbacks

end LeanNative.Driver.FlatLoops
