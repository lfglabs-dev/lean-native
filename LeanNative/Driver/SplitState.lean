import Lean

/-!
# Loop states without a pair (`LeanNative/Driver/SplitState.lean`)

`for x in xs do a := …; b := …` keeps `(a, b)` in one object, made anew in each step. This file
proposes the same loop with `a` and `b` as separate arguments (`apart2` … `apart8`, over a
list `listApart2` …, `listRead2` …, of `Transform/SafeLoops.lean`) and the proof that both loops are equal. The body is left as it is and
runs with the same states in the same order, so prints, panics and copies are those of the program.

Only the gain is decided here: a part of the state is taken apart if the body reads no more than its
fields, or hands it on unchanged. A body that gives the whole state to a function needs the object.
-/
namespace LeanNative.Driver.SplitState
open Lean Meta

/-- Which field of which field … of the variable `x` is `e`? The empty list is `x` itself. -/
def path? (x : FVarId) : Expr → Option (List Nat)
  | .fvar y => if x == y then some [] else none
  | .proj _ i e => (path? x e).map (· ++ [i])
  | .mdata _ e => path? x e
  | _ => none

/-- A pattern match on, or a projection of, a part of the state, as `.proj` terms. -/
def open? (env : Environment) (x : FVarId) (f : Expr) (args : Array Expr) : Option Expr := do
  let part := fun e => (path? x e).isSome
  let .const c us := f | none
  if let some p := env.getProjectionFnInfo? c then
    let s ← args[p.numParams]?
    guard (part s)
    return mkAppN (.proj p.ctorName.getPrefix p.i s) (args.extract (p.numParams + 1) args.size)
  if let .str s "casesOn" := c then
    let info ← getStructureInfo? env s
    let some (.inductInfo d) := env.find? s | none
    let major ← args[d.numParams + 1]?
    guard (part major)
    let parts := (List.range info.fieldNames.size).map fun i => Expr.proj s i major
    return ((← args[d.numParams + 2]?).beta parts.toArray).beta (args.extract (d.numParams + 3) args.size)
  guard (isMatcherCore env c && args.any part)
  let d ← env.find? c
  return (d.instantiateValueLevelParams! us).beta args

/-- The body with the parts of its state `x` written as `.proj` terms. This text is only looked at. -/
def paths (env : Environment) (x : FVarId) : (fuel : Nat) → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    let go := paths env x fuel
    match e with
    | .letE n t v b nd =>
      let v := go v
      if (path? x v).isSome then go (b.instantiate1 v) else .letE n t v (go b) nd
    | .lam n t b i => .lam n t (go b) i
    | .mdata _ e => go e
    | .proj s i e => .proj s i (go e)
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs.map go
      if f.isLambda then go (f.beta args)
      else match open? env x f args with
        | some e => go e
        | none => mkAppN f args
    | e => e

/-- The parts of `x` that `e` uses as a whole at a place where an object must exist. `tail`: here `e` is
    the next state, or a part of it, which is taken apart at once. -/
def wholes (env : Environment) (x : FVarId) : (fuel : Nat) → (tail : Bool) → Expr → List (List Nat)
  | 0, _, _ => [[]]
  | fuel + 1, tail, e =>
    let go := wholes env x fuel
    if let some p := path? x e then if tail then [] else [p] else
    match e with
    | .letE _ _ v b _ => go v.isLambda v ++ go tail b
    | .lam _ _ b _ => go tail b
    | .mdata _ e => go tail e
    | .proj _ _ e => go false e
    | .app .. =>
      let f := e.getAppFn
      let hands := tail && match f with
        | .const c _ => env.isConstructor c || c ∈ [``Pure.pure, ``ite, ``dite, ``Bind.bind] ||
            isMatcherCore env c || isCasesOnRecursor env c
        | _ => false
      -- Of a test or a `bind` only the branches hand on the state.
      let strict := match f with
        | .const c _ => c == ``Bind.bind || isMatcherCore env c || isCasesOnRecursor env c
        | _ => false
      go false f ++ e.getAppArgs.toList.flatMap fun a => go (hands && (!strict || a.isLambda)) a
    | _ => []

/-- The field types of `t`, if it is a structure whose fields are plain data that do not depend on each
    other. Arrays, strings and machine words are structures to the logic only: to take an array apart is
    to turn it into a list. -/
def fieldTypes? (t : Expr) : MetaM (Option (Array Expr)) := do
  let t ← whnfR t
  let .const s us := t.getAppFn | return none
  let env ← getEnv
  let some (.inductInfo d) := env.find? s | return none
  if Compiler.LCNF.isRuntimeBuiltinType s then return none
  unless isStructure env s && !isClass env s && !d.isRec && d.numIndices == 0 do return none
  unless t.getAppNumArgs == d.numParams && !d.isUnsafe do return none
  let mut c ← instantiateForall ((← getConstInfo d.ctors.head!).instantiateTypeLevelParams us) t.getAppArgs
  let mut out := #[]
  while c.isForall do
    if c.bindingBody!.hasLooseBVars || (← isProp c.bindingDomain!) || !(← isType c.bindingDomain!) then
      return none
    if (← whnfR c.bindingDomain!).isSort then return none
    out := out.push c.bindingDomain!
    c := c.bindingBody!
  return if out.isEmpty then none else some out

/-- The most parts for which there is a loop. -/
def most : Nat := 8

/-- The parts of the state that are taken apart, outer ones first, and how many values that leaves. -/
def plan (β : Expr) (needed : List (List Nat)) : MetaM (List (List Nat) × Nat) := do
  let mut leaves : List (List Nat × Expr) := [([], β)]
  let mut cut := []
  let mut n := 1
  for _ in [0:64] do
    let (p, t) :: rest := leaves | break
    leaves := rest
    if needed.contains p then continue
    let some ts ← fieldTypes? t | continue
    if n + ts.size - 1 > most then continue
    n := n + ts.size - 1
    cut := p :: cut
    leaves := rest ++ ts.toList.mapIdx fun i t => (p ++ [i], t)
  return (cut, n)

variable (cut : List (List Nat)) in
/-- Name the values of a state of type `t` and build the state from them. -/
def build (fuel : Nat) (p : List Nat) (t : Expr) (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "depth"
  unless cut.contains p do return ← withLocalDeclD `a t fun a => k #[a] a
  let t ← whnfR t
  let some ts ← fieldTypes? t | throwError "no structure"
  let ctor := (← getConstInfoInduct t.getAppFn.constName!).ctors.head!
  let rec fields (l : List (Expr × Nat)) (xs parts : Array Expr) : MetaM Expr := match l with
    | [] => k xs (mkAppN (mkConst ctor t.getAppFn.constLevels!) (t.getAppArgs ++ parts))
    | (t, i) :: l => build fuel (p ++ [i]) t fun ys e => fields l (xs ++ ys) (parts.push e)
  fields ts.toList.zipIdx #[] #[]

variable (cut : List (List Nat)) in
/-- Take the state `s` of type `t` apart and give its values to `k`; `r` is the type of the result. -/
def takeApart (r : Expr) (fuel : Nat) (p : List Nat) (t s : Expr) (k : Array Expr → MetaM Expr) :
    MetaM Expr := do
  let fuel + 1 := fuel | throwError "depth"
  unless cut.contains p do return ← k #[s]
  let t ← whnfR t
  let some ts ← fieldTypes? t | throwError "no structure"
  let rec fields (l : List (Expr × Expr × Nat)) (xs : Array Expr) : MetaM Expr := match l with
    | [] => k xs
    | (t, s, i) :: l => takeApart r fuel (p ++ [i]) t s fun ys => fields l (xs ++ ys)
  withLocalDeclsDND (ts.mapIdx fun i t => (Name.mkSimple s!"x{i}", t)) fun xs => do
    let minor ← mkLambdaFVars xs (← fields ((ts.toList.zip xs.toList).zipIdx.map fun ((t, x), i) => (t, x, i)) #[])
    let motive ← withLocalDeclD `s t fun s => mkLambdaFVars #[s] r
    let u ← getLevel r
    return mkAppN (mkConst (.str t.getAppFn.constName! "casesOn") (u :: t.getAppFn.constLevels!))
      (t.getAppArgs ++ #[motive, s, minor])

/-- The values of the start state. What it computes gets a name first, so that it is computed once. -/
def start (cut : List (List Nat)) (fuel : Nat) (p : List Nat) (t s : Expr)
    (k : Array Expr → Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | throwError "depth"
  let s := s.consumeMData
  let known := s.isFVar || s.isConst || s.isRawNatLit || s.isAppOfArity ``OfNat.ofNat 3
  if cut.contains p then
    let t ← whnfR t
    let some ts ← fieldTypes? t | throwError "no structure"
    let name := t.getAppFn.constName!
    let ctor := mkConst (← getConstInfoInduct name).ctors.head! t.getAppFn.constLevels!
    if known || s.getAppFn.constName?.any (← getEnv).isConstructor then
      let parts := if known then ts.mapIdx fun i _ => Expr.proj name i s else
        s.getAppArgs.extract t.getAppNumArgs s.getAppNumArgs
      let rec fields (l : List (Expr × Expr × Nat)) (xs new : Array Expr) : MetaM (Expr × Expr) :=
        match l with
        | [] => k xs (mkAppN ctor (t.getAppArgs ++ new))
        | (t, s, i) :: l => start cut fuel (p ++ [i]) t s fun ys e => fields l (xs ++ ys) (new.push e)
      return ← fields ((ts.toList.zip parts.toList).zipIdx.map fun ((t, x), i) => (t, x, i)) #[] #[]
  else if known then return ← k #[s] s
  withLetDecl `a t s fun a => do
    let (e, pf) ← start cut fuel p t a k
    return (← mkLetFVars #[a] e, ← mkLetFVars #[a] pf)

/-- The equations, by the function at the root of their left side, with the place of the state among the
    parameters of the body. -/
def rules : Name → List (Name × Nat)
  | ``ForIn.forIn => [(`split_array, 1), (`split_range, 1), (`split_bytes, 1), (`split_floats, 1),
      (`split_list, 1)]
  | ``ForIn'.forIn' => [(`split_array', 2), (`split_range', 2)]
  | ``Array.foldl => [(`split_foldl, 0)]
  | ``List.foldl => [(`split_list_foldl, 0)]
  | ``Nat.fold => [(`split_fold, 2)]
  | `LeanNative.SafeLoops.forSome => [(`split_some, 1)]
  | _ => []

/-- Is there a loop in `e` that could have a state of several values? -/
def candidate (e : Expr) : Bool :=
  (e.find? fun e => e.isConst && !(rules e.constName!).isEmpty).isSome

/-- An instance of `t`. The equations may use the laws of `IO`, which programs do not see. -/
def instance? (t : Expr) : MetaM (Option Expr) := withoutModifyingEnv do
  activateScoped `LeanNative.SafeLoops
  synthInstance? t

/-- The loop `e` with its state in parts, and a proof of `e = new`. `plain` holds of a type whose values
    hold no array or string. -/
def split? (plain : Expr → MetaM Bool) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c _ := e.getAppFn | return none
  for (rule, at_) in rules c do
    let name := `LeanNative.SafeLoops ++ rule
    let us ← mkFreshLevelMVars (← getConstInfo name).levelParams.length
    let thm := mkConst name us
    let (xs, bis, type) ← forallMetaTelescope (← inferType thm)
    let some (_, lhs, rhs) := type.eq? | continue
    unless ← withReducibleAndInstances (isDefEq lhs e) do continue
    let mut named : List (Name × Expr) := []
    for x in xs do named := ((← x.mvarId!.getDecl).userName, x) :: named
    let some init := named.lookup `init | return none
    let some g := named.lookup `g | return none
    let some run := named.lookup `run | return none
    let some h := named.lookup `h | return none
    let init ← instantiateMVars init
    let g ← instantiateMVars g
    let β ← instantiateMVars (← inferType init)
    if (← fieldTypes? β).isNone then return none
    let needed? ← lambdaBoundedTelescope g (at_ + 1) fun ys body => do
      let some y := ys[at_]? | return none
      let env ← getEnv
      let body := (ys.toList.drop (at_ + 1)).foldl (fun b _ => b) body
      return some (wholes env y.fvarId! 1000 true (paths env y.fvarId! 1000 body))
    let some needed := needed? | return none
    let (cut, n) ← plan β needed
    if n < 2 then return none
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← instantiateMVars x).getAppFn.isMVar then continue
      if bi.isInstImplicit then
        let some inst ← instance? (← instantiateMVars (← inferType x)) | return none
        x.mvarId!.assign inst
    let runType ← instantiateMVars (← inferType run)
    let m := runType.appArg!
    let r := mkApp m β
    let mk ← build cut 20 [] β fun xs s => mkLambdaFVars xs s
    let el ← withLocalDeclD `s β fun s => do
      let k ← build cut 20 [] β fun xs _ => mkForallFVars xs r
      withLocalDeclD `k k fun k => do
        mkLambdaFVars #[s, k] (← takeApart cut r 20 [] β s fun xs => return mkAppN k xs)
    let law ← withLocalDeclD `g (← mkArrow β r) fun g => withLocalDeclD `b β fun b => do
      mkLambdaFVars #[g, b] (← mkEqRefl (mkApp g b))
    -- The loops over a list take the type of the elements too. A loop that could use the list again, as
    -- one that writes into its elements or moves its nodes to another list, may own it.
    let elem? ← if rule ∈ [`split_list, `split_list_foldl] then (named.lookup `α).mapM instantiateMVars else pure none
    let kind ← match elem? with
      | none => pure "split"
      | some α => pure <| if (← plain α) && (g.find? (·.isConstOf ``List.cons)).isNone then "readList" else "splitList"
    let (new, pf) ← start cut 20 [] β init fun vals named => do
      let split ← mkAppOptM (`LeanNative.SafeLoops ++ Name.mkSimple s!"{kind}{n}")
        ((elem?.map some).toArray ++ (Array.replicate n none) ++ #[some β, some m, none, some mk, some el, some law] ++ vals.map some)
      let .app (.app _ runVal) _ := (← inferType split) | throwError "shape"
      let runVal ← Core.betaReduce runVal
      let put := fun e : Expr => e.replace fun e =>
        if e == run then some runVal else if e == h then some split else none
      -- The start state is written with the names, or the slow loop would compute it once more.
      let rhs := (← instantiateMVars rhs).replace fun e => if e == init then some named else none
      return (put rhs, put (← instantiateMVars (mkAppN thm xs)))
    return some (new, ← mkExpectedTypeHint pf (← mkEq e new))
  return none

end LeanNative.Driver.SplitState
