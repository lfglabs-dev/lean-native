import Lean.Elab.PreDefinition.Structural.Main
import Lean.Elab.PreDefinition.WF.Main
import Lean.Elab.PreDefinition.PartialFixpoint.Main

/-! Is the code of a recursive function the one that its term came from?

Lean makes two things of a recursive function: `f._unsafe_rec`, the text with its recursive calls, which is compiled, and `f`, a term
without them, which the kernel knows. That both are equal says nothing about effects: `dbgTrace s fun _ => e` is `e` by definition. So
Lean's own construction is made here once more, from what is compiled, and has to give the term of the file, symbol by symbol.

Some of the text is not in the term, or in the same way for two texts. What is compiled must have nothing there but variables, constants
and constructors, which show nothing when they run (`Plain`). -/

namespace CleanBuild.Again
open Lean Meta Elab

/-- What shows something in a run and is its last argument, or what this gives, for the kernel. -/
def shows : List Name := [``dbgTrace, ``dbgTraceIfShared, ``dbgSleep, ``dbgStackTrace]

/-- A function: its name, and `f._unsafe_rec`. -/
abbrev Group := List (Name × DefinitionVal)

/-- The name of what is made here for `n`. -/
def new (n : Name) : Name := `_again ++ n

/-- What is compiled, with calls of `name f` for the calls of `f`, and without remarks. -/
partial def text (group : Group) (name : Name → Name) (value : Expr) : Expr := value.replace fun
  | .const n us => (Compiler.isUnsafeRecName? n).map fun f => mkConst (if group.any (·.1 == f) then name f else f) us
  | .mdata _ e => some (text group name e)
  | _ => none

/-- An argument that shows nothing and costs nothing. A variable of a `let` stands for its value. -/
partial def plain (e : Expr) : MetaM Bool := do match e with
  | .bvar _ | .sort _ | .lit _ | .const .. => return true
  | .fvar x => match (← x.getDecl).value? (allowNondep := true) with | some v => plain v | none => return true
  | .proj _ _ e | .mdata _ e => plain e
  | .app .. =>
    let .const c _ := e.getAppFn | return false
    -- `n + 1`, as a pattern and as a number
    let known := [``OfNat.ofNat, ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat]
    return ((← getEnv).isConstructor c || known.contains c) && (← e.getAppArgs.allM plain)
  | _ => return false

/-- A function that does nothing before it has an argument more. -/
partial def plainFunction (e : Expr) : MetaM Bool := do match e with
  | .lam .. => return true
  | .fvar x => match (← x.getDecl).value? (allowNondep := true) with | some v => plainFunction v | none => return true
  | .app .. =>
    let .const c _ := e.getAppFn | return false
    let more : Bool ← match ← getConstInfo c with
      | .defnInfo d => pure (decide (e.getAppNumArgs < d.value.getNumHeadLambdas))
      | .ctorInfo _ => pure true
      | _ => pure false
    return more && (← e.getAppArgs.allM plain)
  | e => plain e

/-- No code runs for it. -/
def silent (e : Expr) : MetaM Bool := do try return (← isProof e) || (← isTypeFormer e) catch _ => return false

/-- Where the texts are that a construction does not keep. -/
structure Rules where
  /-- for each new function the arguments of a call that are not in the term -/
  gone : NameMap (List Nat)
  /-- the number of arguments that are put into one, where functions are also rewritten (`wf_preprocess`) -/
  packed : NameMap Nat

/-- Throws at the first text that the term would not show. -/
partial def allPlain (r : Rules) (e : Expr) : MetaM Unit := do
  let bad (what : String) (e : Expr) : MetaM Unit := throwError "{what}: {e}"
  if ← silent e then return
  match e with
  | .mdata _ e | .proj _ _ e => allPlain r e
  | .letE x t v b _ => allPlain r v; withLetDecl x t v fun x => allPlain r (b.instantiate1 x)
  | .lam x t b i =>
    if let .app f (.bvar 0) := b then
      if !r.packed.isEmpty && !f.hasLooseBVar 0 then
        unless ← plainFunction (f.lowerLooseBVars 1 1) do bad "the term would be the same with this function made once" e
    withLocalDecl x i t fun x => allPlain r (b.instantiate1 x)
  | .app .. =>
    let f := e.getAppFn
    let xs := e.getAppArgs
    if f.isLambda then bad "the term would be the same with the argument put in" e
    if let .const n _ := f then
      for i in (r.gone.find? n).getD [] do
        if let some x := xs[i]? then unless ← plain x do bad "the term does not have this argument of a recursive call" x
      if let some arity := r.packed.find? n then
        if xs.size < arity then for x in xs do unless ← plain x do bad "an argument of a call without all arguments" x
    allPlain r f
    for x in xs do
      if !r.packed.isEmpty && !(← silent x) && (← isClass? (← inferType x)).isNone && (← whnf (← inferType x)).isForall then
        unless ← plainFunction x do bad "the term would be the same with this function made for each argument" x
      allPlain r x
  | _ => return

/-- The rules for what was made: the information is Lean's, from the construction that just ran. -/
def rules (group : Group) : MetaM Rules := do
  let env ← getEnv
  let mut r : Rules := { gone := {}, packed := {} }
  for (f, _) in group, i in List.range group.length do
    let s? := Structural.eqnInfoExt.find? env (new f)
    let w? := WF.eqnInfoExt.find? env (new f)
    let some p := s?.map (·.fixedParamPerms) <|> w?.map (·.fixedParamPerms) <|> (PartialFixpoint.eqnInfoExt.find? env (new f)).map (·.fixedParamPerms)
      | throwError "nothing known about {new f}"
    let perm := p.perms[i]!
    let mut gone := (List.range perm.size).filter fun j => perm[j]!.isSome
    if let some s := s? then
      -- the argument that gets smaller, and those that its type speaks about
      gone := gone ++ s.recArgPos :: (← forallBoundedTelescope s.type perm.size fun xs _ => do
        let t ← inferType xs[s.recArgPos]!
        return (List.range xs.size).filter fun j => t.containsFVar xs[j]!.fvarId!)
    r := { r with gone := r.gone.insert (new f) gone }
    if s?.isNone then r := { r with packed := r.packed.insert (new f) perm.size }
  return r

/-- Is `a`, which was made here, the same as `b` of the file? Names of bound variables, remarks, levels, proofs and types are no code. The
state collects pairs of constants whose values have to be the same as well. -/
partial def alike (a b : Expr) : StateRefT (Array (Name × Name)) MetaM Unit := do
  if a == b then return
  if let .mdata _ a := a then return ← alike a b
  if let .mdata _ b := b then return ← alike a b
  if (← silent a) && (← silent b) then return
  let other {α : Type} : StateRefT (Array (Name × Name)) MetaM α := throwError "what is compiled gives{indentExpr a}\nand the term has{indentExpr b}"
  match a, b with
  | .const n _, .const m _ => if n == new m then modify (·.push (n, m)) else if n != m then other
  | .lam x t a i, .lam _ _ b _ => withLocalDecl x i t fun v => alike (a.instantiate1 v) (b.instantiate1 v)
  | .letE x t v a _, .letE _ _ w b _ => alike v w; withLetDecl x t v fun v => alike (a.instantiate1 v) (b.instantiate1 v)
  | .proj n i a, .proj m j b => if n == m && i == j then alike a b else other
  | .app .., .app .. =>
    let (xs, ys) ← match fix a, fix b with
      | some xs, some ys => pure (xs, ys)
      | none, none => alike a.getAppFn b.getAppFn; pure (a.getAppArgs, b.getAppArgs)
      | _, _ => other
    unless xs.size == ys.size do other
    for x in xs, y in ys do alike x y
  | _, _ => other
where
  /-- The function and the arguments of a well-founded recursion. By which measure it ends is no code, and a measure is not known here. -/
  fix (e : Expr) : Option (Array Expr) :=
    if e.isAppOf ``WellFounded.fix && e.getAppNumArgs > 4 then some (e.getAppArgs.extract 4)
    else if e.isAppOf ``WellFounded.Nat.fix && e.getAppNumArgs > 3 then some (e.getAppArgs.extract 3) else none

/-- Lean's constructions. That a recursion ends is not proved again: the kernel has checked it in the term of the file. So the measure is
one that only mentions all arguments, as Lean refines a `match` for it, and the proofs, which `alike` passes over, are left open. -/
def constructions (ds : Array PreDefinition) : List (String × TermElabM Unit) :=
  let measure (structural : Bool) (f : Array Expr → MetaM Expr) (d : PreDefinition) : TermElabM (Option TerminationMeasure) :=
    lambdaTelescope d.value fun xs _ => return some { ref := .missing, structural, fn := ← mkLambdaFVars xs (← f xs) }
  let sizes (xs : Array Expr) : MetaM Expr := xs.foldlM (init := mkConst ``Nat.zero) fun s x => do
    if ← silent x then return s
    try mkAppM ``Nat.add #[s, ← mkAppM ``sizeOf #[x]] catch _ => return s
  let arity := ds.foldl (fun n d => min n d.value.getNumHeadLambdas) 32
  ("structural", structuralRecursion ({}, {}) ds (ds.map fun _ => none)) ::
  ("well-founded", do
    let hint := { ref := .missing, tactic := ← `(Parser.Tactic.tacticSeq| all_goals sorry) }
    let ds := ds.map fun d => { d with termination := { TerminationHints.none with decreasingBy? := some hint } }
    wfRecursion ({}, {}) ds (← ds.mapM (measure false sizes))) ::
  ("partial_fixpoint", partialFixpoint ({}, {}) (ds.map fun d =>
    { d with termination := { TerminationHints.none with partialFixpoint? := some { ref := .missing, term? := none } } })) ::
  -- the user may have named another argument than the first that will do
  (List.range arity).map fun i => (s!"structural, argument {i + 1}", do
    structuralRecursion ({}, {}) ds (← ds.mapM (measure true fun xs => return xs[i]!)))

/-- The way in which the term of the file comes from what is compiled for it. All that is made on the way is thrown away. -/
def comesFrom (group : Group) : MetaM (Except MessageData String) := do
  let ds : Array PreDefinition := group.toArray.map fun (f, d) => {
    ref := .missing, kind := .def, levelParams := d.levelParams, modifiers := { computeKind := .noncomputable }, declName := new f
    binders := .missing, type := d.type, value := text group new d.value, termination := .none }
  let mut why := m!""
  for (way, make) in constructions ds do
    let s ← saveState
    try
      Core.resetMessageLog
      withOptions (Elab.async.set · false) (Term.withoutErrToSorry make).run'
      if let some m := (← Core.getMessageLog).toList.find? (·.severity == .error) then throwError m.data
      let same : StateRefT (Array (Name × Name)) MetaM Unit := do
        let mut i := 0
        repeat
          let some (n, m) := (← get)[i]? | break
          i := i + 1
          if ((← get).extract 0 (i - 1)).contains (n, m) then continue
          let .defnInfo a ← getConstInfo n | throwError "{n} is no definition"
          let .defnInfo b ← getConstInfo m | throwError "{m} is no definition"
          alike a.value (b.value.instantiateLevelParams b.levelParams (a.levelParams.map mkLevelParam))
      same.run' (group.toArray.map fun (f, _) => (new f, f))
      let r ← rules group
      for d in ds do allPlain r d.value
      s.restore
      return .ok way
    catch e =>
      let e ← addMessageContextFull e.toMessageData
      s.restore
      why := m!"{why}\n{way}: {e}"
  return .error why

/-- The fixed points that Lean's constructions use, and the ones that the kernel gives. -/
def recursive (env : Environment) (n : Name) : Bool :=
  [``WellFounded.fix, ``WellFounded.Nat.fix, ``Lean.Order.fix].contains n || isBRecOnRecursor env n || env.find? n matches some (.recInfo _)

/-- `f` calls a function of its group in what is compiled, and its term has no recursion: neither it nor what Lean split off from the group. -/
partial def callsOnlyInCode (env : Environment) (group : Group) (f : Name) (d : DefinitionVal) : Bool :=
  d.value.getUsedConstants.any (fun n => group.any (·.2.name == n)) && !(go [f] {})
where
  go : List Name → NameSet → Bool
    | [], _ => false
    | n :: ns, seen =>
      if recursive env n then true else
      if seen.contains n || !group.any (·.1.isPrefixOf n) then go ns seen
      else go (((env.find? n).bind (·.value?)).elim [] (·.getUsedConstants.toList) ++ ns) (seen.insert n)

end CleanBuild.Again
