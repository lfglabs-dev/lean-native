import LeanNative.Driver.SafeLoopsCompile

/-! # Loop variables as arguments, in a program that is elaborated already (`LeanNative/Driver/FlatLoopsCompile.lean`)

Lean elaborates and compiles the program as it stands. Afterwards, in the environment of the second compile
(`SafeLoops.withLoops`) that no code of the program sees, every definition `f` with a loop of `Transform/FlatLoops.lean`
gets an equal one, `f._flat.0`, in which each such loop is replaced, and the theorem `f = f._flat.0`. The entry of that
theorem in the table of `@[csimp]` makes the compiler take the one for the other. Nothing calls `f` then, and it is not
compiled; if something did, the compiler would stop for want of its code, and the program would keep stock's.

Nothing here has to be believed about the program that is built: the kernel checks `f._flat.0` and the theorem, whose axioms
have to be among those of `f` and the three of Lean. A definition for which a step fails keeps its form.

Not covered: loops of `main` (no Lean code calls it), of recursive and `partial` definitions, over other collections,
and `while` in other monads than `Id`. -/

namespace LeanNative.Driver.FlatLoops
open Lean Meta LeanNative.Transform.FlatLoops

abbrev offFlag := "--no-flat-loops"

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

/-- The shapes of the loops in a term. It says what to look for; the theorems say what is there. -/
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
    -- `@forIn m ρ α inst β range init f`
    if e.isApp && e.getAppFn.isConstOf ``ForIn.forIn && e.getAppNumArgs ≥ 8 then
      let args := e.getAppArgs
      if let (some kind, some (isMProd, vars)) := (Kind.of? args[1]!, tuple? args[6]!) then
        let shape : Shape := { kind, isMProd, vars := min vars maxVars }
        unless found.contains shape do found := found.push shape
  return found

/-- May `f` get another compiled form? Only an ordinary function whose code nobody has said anything about. -/
def eligible (info : DefinitionVal) : CoreM Bool := do
  let env ← getEnv
  let n := info.name
  return info.safety == .safe && n != `main && !(← isRecursiveDefinition n) && !env.contains (n ++ `_unsafe_rec) &&
    !n.isInternalDetail && !isNoncomputable env n && !isExtern env n && (Compiler.getImplementedBy? env n).isNone &&
    (Compiler.getInlineAttribute? env n).isNone && !Compiler.hasSpecializeAttribute env n &&
    !Compiler.hasNospecializeAttribute env n && !hasInitAttr env n && !hasNeverExtractAttribute env n &&
    (getExportNameFor? env n).isNone && !(← isReducible n) && !(← isInstance n) &&
    (← Compiler.CSimp.replaceConstant? env (mkConst n)).isNone

/-- The other form of `f`, or with `1` the theorem about it. No identifier in a file is such a name. -/
def flatName (f : Name) (i : Nat := 0) : Name := .num (.str f "_flat") i

/-- Makes the other form of `info`, the theorem, and its entry, and returns the name of that form. -/
def flatten (info : DefinitionVal) (shapes : Array Shape) : MetaM Name := do
  let n := info.name
  let mut thms : SimpTheorems := {}
  -- the longest tuple first: a shorter shape takes the last variables as one
  for s in shapes do thms ← thms.addConst s.eqName (prio := 1000 + s.vars)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems) (config := {
    zeta := false, beta := false, eta := false, proj := false, decide := false, zetaDelta := false, letToHave := false,
    zetaUnused := false, zetaHave := false })
  let (r, _) ← simp info.value ctx
  let some proof := r.proof? | throwError "no loop of {n} was rewritten"
  let flat := flatName n
  let thm := flatName n 1
  let levels := info.levelParams.map mkLevelParam
  addDecl <| .defnDecl { info with name := flat, value := r.expr, all := [flat] }
  let type ← mkEq (mkConst n levels) (mkConst flat levels)
  addDecl <| .thmDecl { name := thm, levelParams := info.levelParams, type, value := ← mkExpectedTypeHint proof type }
  let own ← collectAxioms n
  for ax in ← collectAxioms thm do
    unless own.contains ax || [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{thm} uses the axiom {ax}"
  Compiler.CSimp.add thm .global
  return flat

/-- What was done: the definitions with another form, and those with such a loop that kept theirs, with the reason. -/
structure Report where
  flat : Array Name := #[]
  kept : Array (Name × String) := #[]
  deriving Inhabited

/-- The definitions of this file, whatever they are for, that have a loop of `Transform/FlatLoops.lean`. -/
def candidates (env : Environment) : Array (DefinitionVal × Array Shape) :=
  let found := env.constants.foldStage2 (s := #[]) fun found _ info =>
    match info with
    | .defnInfo d => let need := shapesOf d.value; if need.isEmpty then found else found.push (d, need)
    | _ => found
  found.qsort fun a b => a.1.name.quickLt b.1.name

/-- Gives another form to each definition that may have one, with the loops of `d`. The result says which has which. -/
def addFlat (d : ModuleData) (report : IO.Ref Report) : CoreM (NameMap Name) := do
  report.set {}
  let found ← (candidates (← getEnv)).filterM fun (info, _) => eligible info
  if found.isEmpty then return {}
  let need := found.foldl (init := #[]) fun all (_, s) => s.foldl (fun all s => if all.contains s then all else all.push s) all
  SafeLoops.addPinned d SafeLoops.flatPin.notes (need.map (·.eqName))
  let mut other := {}
  for (info, need) in found do
    let before ← getEnv
    let result ← withCurrHeartbeats <| tryCatchRuntimeEx (some <$> (flatten info need).run') fun e => do
      setEnv before
      let why ← e.toMessageData.toString
      report.modify fun r => { r with kept := r.kept.push (info.name, why) }
      return none
    if let some flat := result then
      other := other.insert info.name flat
      report.modify fun r => { r with flat := r.flat.push info.name }
  return other

/-- What a receipt says about it. -/
def Report.fields (r : Report) : List (String × Json) :=
  let kept := r.kept.toList.map fun (n, why) => (n.toString, Json.str why)
  let kept := if kept.isEmpty then [] else [("kept", Json.mkObj kept)]
  if r.flat.isEmpty then [("path", .str "ordinary"), ("reason", .str "no loop with several variables")] ++ kept
  else [("path", .str "flat"), ("definitions", toJson (r.flat.map (·.toString)))] ++ kept

/-- Who asked for which loops, and is told what became of them: why not, if they are not there. -/
structure Wanted where
  safe : Option (Option String → IO Unit) := none
  flat : Option (Except String Report → IO Unit) := none

/-- `build` in the environment of the program with the loops that are wanted, compiled a second time. It gives a result
    and its C text. If the loops of both kinds together do not work, the safe ones are tried alone. With `none` nothing has
    changed, and the program stays stock's, whose C text is `stockC`. -/
def withWanted {α : Type} (wanted : Wanted) (stockC : String) (build : Option ModuleData → CoreM (α × String)) :
    CoreM (Option α) := do
  if wanted.safe.isNone && wanted.flat.isNone then return none
  let saved ← get
  let off : Except String ModuleData := .error ""
  let safe ← if wanted.safe.isSome then SafeLoops.loadFor saved.env stockC else pure off
  let flat ← if wanted.flat.isSome then SafeLoops.flatPin.load else pure off
  let attempt (safe? flat? : Option ModuleData) : CoreM (Except String (α × String × Report)) := do
    let report ← IO.mkRef {}
    try
      let more := match flat? with
        | some d => addFlat d report
        | none => pure {}
      setEnv (← ofExcept (← SafeLoops.withLoops saved.env stockC safe? more))
      let (result, c) ← build safe?
      return .ok (result, c, ← report.get)
    catch e =>
      let why ← e.toMessageData.toString
      set saved
      return .error why
  let tell (safeWhy : Option String) (flatWhy : Except String Report) : IO Unit := do
    if let some f := wanted.safe then f safeWhy
    if let some f := wanted.flat then f flatWhy
  let why {β : Type} : Except String β → String → String
    | .error e, _ => e
    | .ok _, e => e
  if safe.toOption.isNone && flat.toOption.isNone then
    tell (some (why safe "")) (.error (why flat ""))
    return none
  match ← attempt safe.toOption flat.toOption with
  | .ok (result, c, report) =>
    let used := !flat.toOption.isSome || (c.splitOn "LeanNative_SafeLoops").length > 1
    tell (match safe with | .error e => some e | .ok _ => if used then none else some "no loop to replace")
      (match flat with | .error e => .error e | .ok _ => .ok report)
    return some result
  | .error e =>
    if safe.toOption.isSome && flat.toOption.isSome && !SafeLoops.general.contains e then
      if let .ok (result, _, _) ← attempt safe.toOption none then
        tell none (.error e)
        return some result
    tell (some (why safe e)) (.error (why flat e))
    return none

end LeanNative.Driver.FlatLoops
