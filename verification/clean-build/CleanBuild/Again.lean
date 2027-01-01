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

/-- An argument that shows nothing and costs nothing. A variable of a `let` stands for its value, unless the `let` itself is in the term. -/
partial def plain (e : Expr) (kept := false) : MetaM Bool := do match e with
  | .bvar _ | .sort _ | .lit _ | .const .. => return true
  | .fvar x => if kept then return true else match (← x.getDecl).value? (allowNondep := true) with | some v => plain v | none => return true
  | .proj _ _ e | .mdata _ e => plain e kept
  | .app .. =>
    let .const c _ := e.getAppFn | return false
    -- `n + 1`, as a pattern and as a number
    let known := [``OfNat.ofNat, ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat]
    return ((← getEnv).isConstructor c || known.contains c) && (← e.getAppArgs.allM (plain · kept))
  | _ => return false

/-- A function that does nothing before it has an argument more. -/
partial def plainFunction (arity : NameMap Nat) (e : Expr) : MetaM Bool := do match e with
  | .lam .. | .fvar _ => return true
  | .app .. =>
    let .const c _ := e.getAppFn | return false
    -- `x + ·` is what the instance has for it
    if ← isProjectionFn c then
      let e' ← withReducibleAndInstances (whnf e)
      if e' != e then return ← plainFunction arity e'
    if let some n := arity.find? c then return e.getAppNumArgs < n && (← e.getAppArgs.allM (plain · true))
    let more : Bool ← match ← getConstInfo c with
      | .defnInfo d => pure (decide (e.getAppNumArgs < d.value.getNumHeadLambdas))
      | .ctorInfo _ => pure true
      | _ => pure false
    return more && (← e.getAppArgs.allM (plain · true))
  | e => plain e true

/-- No code runs for it. -/
def silent (e : Expr) : MetaM Bool := do try return (← isProof e) || (← isTypeFormer e) catch _ => return false

/-- What can stop with a message, although it has a value for the kernel. -/
def panics : List Name := [``panicCore, ``Array.get!Internal, ``Array.set!, ``ByteArray.get!, ``ByteArray.set!, ``FloatArray.get!, ``FloatArray.set!]

/-- Is there no function in a value of this type? One could show something when it is called. -/
partial def data (env : Environment) (type : Expr) (seen : NameSet := {}) : Bool := Id.run do
  let leaves := [``Nat, ``Int, ``String, ``Char, ``Float, ``Float32, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``ByteArray, ``FloatArray, ``Decidable]
  if (type.find? (·.isForall)).isSome then return false
  for c in type.getUsedConstants do
    if seen.contains c || leaves.contains c then continue
    let seen := seen.insert c
    let fields : Expr → List Expr := fun t => (t.getForallBinderNames.length.fold (init := (t, [])) fun _ _ (t, l) => (t.bindingBody!, t.bindingDomain! :: l)).2
    let ok : Bool := match env.find? c with
      | some (.inductInfo v) => !isClass env c && v.ctors.all fun k => ((env.find? k).map (fields ·.type)).getD [] |>.all (data env · seen)
      | some (.defnInfo d) => data env (d.value.getLambdaBody) seen
      | some (.ctorInfo _) => true
      | _ => false
    unless ok do return false
  return true

/-- Can no run of it show anything? All that it uses is known, down to the toolchain, and it calls nothing that it was given. -/
partial def quiet (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let typed (t : Expr) : MetaM Bool := return t.isSort || data env (← instantiateMVars t) || (← isProp t)
  -- the constants of `e`, and of what the variables of a `let` stand for
  let rec known (e : Expr) : StateRefT (List Name) MetaM Bool := do
    if ← silent e then return true
    match e with
    | .const n _ => modify (n :: ·); return true
    | .fvar x => let d ← x.getDecl; (d.value? (allowNondep := true)).elim (typed d.type) known
    | .lam x t b i => return (← typed t) && (← withLocalDecl x i t fun x => known (b.instantiate1 x))
    | .letE x t v b _ => return (← known v) && (← withLetDecl x t v fun x => known (b.instantiate1 x))
    | .mdata _ e | .proj _ _ e => known e
    | .app .. => return (← known e.getAppFn) && (← e.getAppArgs.allM known)
    | _ => return true
  let (true, names) ← (known e).run [] | return false
  let mut todo := names
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if (shows ++ panics).contains n then return false
    -- `implemented_by` of the toolchain leads to none of these names (929 looked at), and in a file only what Lean gives itself is accepted
    if let some c := env.find? n then unless c matches .thmInfo _ do todo := ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ todo
  return true

/-- Where the texts are that a construction does not keep. -/
structure Rules where
  /-- for each new function the arguments of a call that are not in the term -/
  gone : NameMap (List Nat)
  /-- the number of arguments that are put into one, where functions are also rewritten (`wf_preprocess`) -/
  packed : NameMap Nat

/-- Throws at the first text that the term would not show. -/
partial def allPlain (r : Rules) (e : Expr) : MetaM Unit := do
  let bad (what : String) (e : Expr) : MetaM Unit := do unless ← quiet e do throwError "{what}: {e}"
  if ← silent e then return
  match e with
  | .mdata _ e | .proj _ _ e => allPlain r e
  | .letE x t v b _ => allPlain r v; withLetDecl x t v fun x => allPlain r (b.instantiate1 x)
  | .lam x t b i =>
    if let .app f (.bvar 0) := b then
      if !r.packed.isEmpty && !f.hasLooseBVar 0 then
        unless ← plainFunction r.packed (f.lowerLooseBVars 1 1) do bad "the term would be the same with this function made once" e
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
        unless ← plainFunction r.packed x do bad "the term would be the same with this function made for each argument" x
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

/-- Lean's constructions. That a recursion ends is not proved again: the kernel has checked it in the term of the file. So the proofs, which
`alike` passes over, are left open, and the measure only mentions arguments: Lean refines a `match` on an argument that the measure mentions, and
which those are in the source is not known here. All, each alone, and for four or fewer every choice. -/
def constructions (ds : Array PreDefinition) : List (String × TermElabM Unit) :=
  let measure (structural : Bool) (f : Array Expr → MetaM Expr) (d : PreDefinition) : TermElabM (Option TerminationMeasure) :=
    lambdaTelescope d.value fun xs _ => return some { ref := .missing, structural, fn := ← mkLambdaFVars xs (← f xs) }
  let sizes (mentioned : Nat) (xs : Array Expr) : MetaM Expr := xs.zipIdx.foldlM (init := mkConst ``Nat.zero) fun s (x, i) => do
    if !mentioned.testBit i || (← silent x) then return s
    try mkAppM ``Nat.add #[s, ← mkAppM ``sizeOf #[x]] catch _ => return s
  let arity := ds.foldl (fun n d => max n d.value.getNumHeadLambdas) 0
  let all := 2 ^ arity - 1
  let choices := all :: if arity ≤ 4 then (List.range all).reverse else (List.range arity).map (2 ^ ·)
  let hint (tactic : TSyntax ``Parser.Tactic.tacticSeq) (d : PreDefinition) : PreDefinition :=
    { d with termination := { TerminationHints.none with decreasingBy? := some { ref := .missing, tactic } } }
  ("structural", structuralRecursion ({}, {}) ds (ds.map fun _ => none)) ::
  ("partial_fixpoint", partialFixpoint ({}, {}) (ds.map fun d =>
    { d with termination := { TerminationHints.none with partialFixpoint? := some { ref := .missing, term? := none } } })) ::
  (choices.map fun c => ("well-founded", do
    let ds := ds.map (hint (← `(Parser.Tactic.tacticSeq| all_goals sorry)))
    wfRecursion ({}, {}) ds (← ds.mapM (measure false (sizes c))))) ++
  -- the user may have named another argument than the first that will do
  (List.range (ds.foldl (fun n d => min n d.value.getNumHeadLambdas) 32)).map fun i => (s!"structural, argument {i + 1}", do
    structuralRecursion ({}, {}) ds (← ds.mapM (measure true fun xs => return xs[i]!)))

/-- Two functions of one group of which the first does not lead to the second. Lean makes groups only of functions that all lead to each
other, and its constructions panic on others. -/
def apart (group : Group) : Option (Name × Name) :=
  let calls (d : DefinitionVal) := let used := d.value.getUsedConstants; group.filter fun (_, d) => used.contains d.name
  group.findSome? fun (f, d) =>
    let reached := group.foldl (init := calls d) fun r _ => r ++ (r.flatMap (calls ·.2)).filter fun (g, _) => !r.any (·.1 == g)
    if group.length ≤ 1 then none else (group.find? fun (g, _) => !reached.any (·.1 == g)).map fun (g, _) => (f, g)

/-- The way in which the term of the file comes from what is compiled for it. All that is made on the way is thrown away, also the count of
new names: in the order of these names the compiler puts the parameters of join points. -/
def comesFrom (group : Group) : MetaM (Except MessageData String) := do
  let ds : Array PreDefinition := group.toArray.map fun (f, d) => {
    ref := .missing, kind := .def, levelParams := d.levelParams, modifiers := { computeKind := .noncomputable }, declName := new f
    binders := .missing, type := d.type, value := text group new d.value, termination := .none }
  let mut why := m!""
  let mut tried : List String := []
  let core ← getThe Core.State
  let types ← getThe Meta.State
  let back : MetaM Unit := do set core; set types
  for (way, make) in constructions ds do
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
      back
      return .ok way
    catch e =>
      let e ← addMessageContextFull e.toMessageData
      back
      -- of the many well-founded ways the first says enough
      unless tried.contains way do why := m!"{why}\n{way}: {e}"
      tried := way :: tried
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
