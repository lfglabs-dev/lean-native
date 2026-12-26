import LeanNative.Driver.SplitState

/-!
# Fusion of library loops (`LeanNative/Driver/FuseLoops.lean`)

`(xs.map f).foldl g init` builds an array only to read it once. After each definition `d` of a
program this file proposes a twin `d'` in which such pairs of loops are one loop, with a proof of
`@d = @d'`. Lean's kernel checks the definition and the proof, and Lean's own `@[csimp]` attribute
makes later definitions call `d'`. If anything fails, `d` stays as it is: a wrong proposal cannot
be used. The equations are the `fuse_*` theorems of `Transform/SafeLoops.lean`.

What the kernel does not see is the order of messages (`dbg_trace`, panics). Fusion alternates the
steps of the two loops, so `silent` asks that the function of one of them cannot print or panic;
the messages of the other then keep their order.
-/
namespace LeanNative.Driver.FuseLoops
open Lean Meta

/-- Runtime functions that only compute. Reads with a runtime bounds check (`xs[i]!`) are not here. -/
def pureExtern (n : Name) : Bool :=
  n.getRoot ∈ [`UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize,
    `Nat, `Int, `Float, `Float32, `Char, `Bool] ||
  n ∈ [``Array.getInternal, ``Array.size, ``Array.uget, ``Array.usize, ``ByteArray.size,
    ``ByteArray.get, ``ByteArray.uget, ``ByteArray.usize, ``FloatArray.size, ``FloatArray.get]

/-- Library loops: silent if the functions they are given are. -/
def loops : List Name := [``Array.map, ``Array.filter, ``Array.filterMap, ``Array.foldl, ``Array.range,
  ``Array.zip, ``Array.zipIdx, ``List.map, ``List.filter, ``List.foldl, ``List.range, ``List.zipIdx,
  ``Nat.fold]

/-- The function that `@[csimp]` puts in the place of `n`. -/
def csimp? (env : Environment) (n : Name) : Option Name :=
  ((Compiler.CSimp.ext.getState env).map.find? n).map (·.toDeclName)

/-- Values of type `t` hold no function. With `arrays := false` they hold no array, string or value of
    an unknown type either. -/
def plain (t : Expr) (arrays : Bool) : MetaM Bool := do
  let env ← getEnv
  let mut todo := [t]
  let mut seen : NameSet := {}
  for _ in [0:1000] do
    match todo with
    | [] => return true
    | t :: rest =>
      todo := rest
      if (t.find? (·.isForall)).isSome || (!arrays && t.hasFVar) then return false
      for n in t.getUsedConstants do
        if seen.contains n then continue
        seen := seen.insert n
        if n ∈ [``Array, ``ByteArray, ``FloatArray, ``String] then
          if arrays then continue else return false
        if pureExtern n then continue
        match env.find? n with
        | some (.inductInfo i) =>
          for c in i.ctors do
            let mut fields := (← getConstInfo c).type
            while fields.isForall do
              todo := fields.bindingDomain! :: todo
              fields := fields.bindingBody!
        | some (.defnInfo d) => todo := d.value :: todo
        | some (.ctorInfo _) | some (.thmInfo _) => pure ()
        | _ => return false
  return false

/-- Running `e` cannot print, panic or fail to end: every constant it can reach is defined in Lean
    as a total, safe function, or is a `pureExtern`. -/
def silent (e : Expr) : MetaM Bool := do
  let env ← getEnv
  -- A local variable may be a function, or hold one; what that does is not known.
  for x in (collectFVars {} e).fvarIds do
    let t ← instantiateMVars (← x.getType)
    unless t.isSort || (← isProp t) || (← plain t true) do return false
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  for _ in [0:4000] do
    match todo with
    | [] => return true
    | n :: rest =>
      todo := rest
      if seen.contains n || loops.contains n then continue
      seen := seen.insert n
      if isExtern env n then
        if pureExtern n then continue else return false
      if let some m := Compiler.getImplementedBy? env n then
        todo := m :: todo
        continue
      if let some m := csimp? env n then todo := m :: todo
      match env.find? n with
      | some (.defnInfo d) =>
        unless d.safety == .safe do return false
        todo := d.value.getUsedConstants.toList ++ todo
      | some (.ctorInfo _) | some (.inductInfo _) | some (.recInfo _) | some (.thmInfo _)
      | some (.quotInfo _) => pure ()
      | _ => return false
  return false

/-- Apply a `fun` to `args`. An argument that computes something becomes a `let`, so that no work
    is done twice. `fuel` bounds the depth; without it the application stays as it is. -/
def applyLet : (fuel : Nat) → Expr → List Expr → Expr
  | fuel + 1, .lam n t b _, a :: as =>
    let a := if a.getAppFn.isLambda then applyLet fuel a.getAppFn a.getAppArgs.toList else a
    if a.isAtomic || a.isLambda then applyLet fuel (b.instantiate1 a) as
    else .letE n t a (applyLet fuel b (as.map (·.liftLooseBVars 0 1))) false
  | _, f, as => mkAppN f as.toArray

def applyLets (e : Expr) : Expr :=
  e.replace fun e => if e.isApp && e.getAppFn.isLambda then
    some (applyLet 100 e.getAppFn e.getAppArgs.toList) else none

/-- The functions that build an array or a list and nothing else. -/
def isProducer (e : Expr) : Bool :=
  [``Array.map, ``Array.filter, ``Array.filterMap, ``Array.range, ``Array.zip,
    ``Array.zipIdx, ``List.map, ``List.filter, ``List.range, ``List.zipIdx].any e.isAppOf

/-- The equations, by the function at the root of their left side: `fuse_<reader>_<maker>…`. Their
    arguments have fixed names: `f` belongs to the loop that makes the array, `g` and `init` to the
    loop that reads it. Earlier entries are tried first. -/
def rules : Name → List Name
  | ``Array.foldl => [`foldl_map, `foldl_filter, `foldl_filterMap, `foldl_range, `foldl_zip,
      `foldl_zipIdx]
  | ``List.foldl => [`list_foldl_map, `list_foldl_filter, `list_foldl_range,
      `list_foldl_zipIdx]
  | ``Array.foldr => [`foldr_map, `foldr_filter]
  | ``Array.sum => [`sum_map, `sum_filter]
  | ``Array.foldlM => [`foldlM_map]
  | ``Array.map => [`map_map, `map_filter, `map_filterMap, `map_range, `map_zip,
      `map_zipIdx]
  | ``Array.filter => [`filter_map, `filter_filter, `filter_filterMap, `filter_range, `filter_zip,
      `filter_zipIdx]
  | ``Array.filterMap => [`filterMap_map, `filterMap_filter, `filterMap_filterMap, `filterMap_range,
      `filterMap_zip, `filterMap_zipIdx]
  | ``Array.size => [`size_map, `size_filter, `size_filterMap]
  | ``Array.countP => [`countP_map, `countP_filter, `countP_range, `countP_zip]
  | ``Array.any => [`any_map, `any_filter]
  | ``Array.all => [`all_map, `all_filter]
  | ``ForIn.forIn => [`forIn_map, `forIn_filterMap_range, `forIn_filterMap_zip, `forIn_filter_range,
      `forIn_filter_zip, `forIn_filterMap_zipIdx, `forIn_filter_zipIdx, `forIn_filter, `forIn_filterMap,
      `forIn_range, `forIn_zip, `forIn_zipIdx, `list_forIn_map, `list_forIn_zipIdx]
  | _ => []

/-- These readers may stop early, run backwards, or drop the calls of `f`: `f` itself must be silent. -/
def strict (rule : Name) : Bool :=
  [`foldr_map, `foldr_filter, `sum_map, `sum_filter, `foldlM_map, `size_map, `any_map, `any_filter,
    `countP_map, `countP_filter, `all_map, `all_filter].contains rule || (`forIn).toString.isPrefixOf rule.toString ||
    rule == `list_forIn_map

/-- `countP` runs backwards and these equations forwards: `g` must be silent. -/
def turns (rule : Name) : Bool := rule == `countP_range || rule == `countP_zip

/-- An array with this mark is read in more than one place, so it stays. -/
def keep : Name := `LeanNative.keep
def addKeep (e : Expr) : Expr := .mdata (KVMap.empty.setBool keep true) e
def kept : Expr → Bool
  | .mdata d _ => d.contains keep
  | _ => false

/-- Where a function that reads an array has this array among its arguments. -/
def source? (e : Expr) : Option Nat := do
  let (at?, arity) ← match e.getAppFn.constName? with
    | some ``Array.foldl | some ``Array.foldr => some (4, 7)
    | some ``Array.foldlM => some (6, 9)
    | some ``Array.sum | some ``Array.map | some ``List.map => some (3, 4)
    | some ``Array.filter => some (2, 5)
    | some ``Array.filterMap => some (3, 6)
    | some ``Array.size => some (1, 2)
    | some ``Array.countP | some ``List.filter => some (2, 3)
    | some ``Array.any | some ``Array.all => some (1, 5)
    | some ``List.foldl => some (4, 5)
    | some ``ForIn.forIn => some (5, 8)
    | _ => none
  guard (e.getAppNumArgs == arity)
  return at?

/-- Where the library's loops name the size of their array as the end of the run. The same size at any
    other place, such as the start value, is a second use of the array. -/
def endsAt (e : Expr) : Nat := if e.isAppOf ``Array.foldr then 5 else e.getAppNumArgs - 1

/-- Is the argument `i` of the loop `e` the size of `xs`, named as its end? -/
def isEnd (e : Expr) (i : Nat) (a xs : Expr) : Bool :=
  i == endsAt e && a.isAppOfArity ``Array.size 2 && a.appArg! == xs

/-- Is the fused loop free to hold the source arrays while it runs? The two loops of the program let go
    of them earlier, and a write to something they share would copy it where stock Lean does not. With
    elements that hold no array or string, that is at most one copy of the source per loop, in the
    place of the array that is no longer built. With other elements, every row could be copied. -/
def mayHold (rule : Name) (arg : Name → Option Expr) (sources : Array Expr) (fSilent : Bool) :
    MetaM Bool := do
  if ← sources.allM (plain · false) then return true
  -- `map` takes each element out of its array, so its function can write a row in place. The other
  -- loops do not. A silent function has no such writes: they are no `pureExtern`.
  let maker := rule.toString.splitOn "_" |>.getLast!
  let reader := rule.toString.splitOn "_" |>.head!
  if maker == "map" && reader != "map" && !fSilent then return false
  if reader == "map" && maker != "map" then
    if let some g := arg `g then unless ← silent g do return false
  -- The start value of a fold, or the state of its monad, may own a source or its rows.
  if let some init := arg `init then
    if let some m := arg `m then unless (← whnfR m).isConstOf ``Id do return false
    for x in (collectFVars {} init).fvarIds do
      unless ← plain (← instantiateMVars (← x.getType)) false do return false
  return true

/-- Use one equation at the root of `e`, if its conditions hold. -/
def use? (e : Expr) (rule : Name) : MetaM (Option (Expr × Expr)) := do
  let name := `LeanNative.SafeLoops ++ Name.mkSimple s!"fuse_{rule}"
  let us ← mkFreshLevelMVars (← getConstInfo name).levelParams.length
  let thm := mkConst name us
  let (xs, bis, type) ← forallMetaTelescope (← inferType thm)
  let some (_, lhs, rhs) := type.eq? | return none
  unless ← withReducibleAndInstances (isDefEq lhs e) do return none
  for x in xs, bi in bis do
    if bi.isInstImplicit && (← instantiateMVars x).getAppFn.isMVar then
      let some inst ← SplitState.instance? (← instantiateMVars (← inferType x)) | return none
      x.mvarId!.assign inst
  let vals ← xs.mapM instantiateMVars
  if vals.any (·.hasExprMVar) then return none
  let mut named : List (Name × Expr) := []
  let mut sources := #[]
  for x in xs, v in vals do
    named := (← x.mvarId!.getDecl).userName |> fun n => (n, v) :: named
    let t ← whnfR (← inferType v)
    if named.head!.1 matches `xs | `ys then if t.isAppOfArity ``Array 1 || t.isAppOfArity ``List 1 then sources := sources.push t.appArg!
  let arg := fun n => named.lookup n
  -- The first place of `zipIdx` moves into the loop: it must not be a computation.
  if let some k := arg `k then unless k.isAtomic || k.isAppOfArity ``OfNat.ofNat 3 do return none
  let fSilent ← match arg `f with | some f => silent f | none => pure true
  if !fSilent && strict rule then return none
  if !fSilent || turns rule then
    if let some g := arg `g then unless ← silent g do return none
  unless ← mayHold rule arg sources fSilent do return none
  -- Put the arguments in without `beta`, which would copy them into every place that reads them.
  let rhs := rhs.replace fun e => do vals[← xs.idxOf? e]?
  let rhs := applyLets (← instantiateMVars rhs)
  return some (rhs, ← mkExpectedTypeHint (← instantiateMVars (mkAppN thm vals)) (← mkEq e rhs))

/-- One fusion step at the root of `e`: the new expression and a proof of `e = new`. A `for` first
    joins the stages that make its array, as it cannot look through two of them. -/
def step? (fuel : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let .const c _ := e.getAppFn | return none
  let some i := source? e | return none
  let xs := e.getAppArgs[i]!
  if kept xs || !isProducer xs then return none
  if c == ``ForIn.forIn && !(xs.isAppOf ``Array.map || xs.isAppOf ``List.map) then
    if let some j := source? xs then
      let inner := xs.getAppArgs[j]!
      -- A range or pairs below the last stage have equations of their own.
      if isProducer inner && ![``Array.range, ``Array.zip, ``Array.zipIdx].any inner.isAppOf then
        if let some (xs', pf) ← step? fuel xs then
          let put := fun x => mkAppN e.getAppFn (e.getAppArgs.set! i x)
          let motive ← withLocalDeclD `x (← inferType xs) fun x => mkLambdaFVars #[x] (put x)
          return some (put xs', ← mkExpectedTypeHint (← mkCongrArg motive pf) (← mkEq e (put xs')))
  for rule in rules c do
    if let some r ← use? e rule then return some r
  return none

/-- Mark every array that is built at one place in the text and again, with the same arguments, at
    another. Lean's compiler builds such an array once; fused loops would do the work twice. The bound
    variables of `e` are numbered in the order in which they are met, so both passes agree. The
    `xs.size` that the library's loops name as their end is not a second use. `spine` is the loop of
    which `e` is the function part, with its array. -/
def visit (count? : Option (Std.HashMap Expr Nat)) (e : Expr) (bound : Array Expr)
    (spine : Option (Expr × Option Expr)) : StateM (Nat × Std.HashMap Expr Nat) Expr := do
  let bind (act : Expr → StateM (Nat × Std.HashMap Expr Nat) Expr) := do
    let (n, m) ← get
    set (n + 1, m)
    act (mkFVar ⟨.num `LeanNative n⟩)
  let mut mark := false
  if isProducer e && spine.isNone then
    let key := e.instantiateRev bound
    match count? with
    | none => modify fun (n, m) => (n, m.insert key (m.getD key 0 + 1))
    | some m => mark := m.getD key 0 > 1
  let e' ← match e with
    | .app f a =>
      let (loop, xs?) := spine.getD (e, (source? e).map (e.getAppArgs[·]!))
      let i := f.getAppNumArgs
      let f ← visit count? f bound (some (loop, xs?))
      if xs?.any fun xs => isProducer xs && isEnd loop i a xs then
        pure (.app f (addKeep a))
      else pure (.app f (← visit count? a bound none))
    | .lam n t b i => do
      let t ← visit count? t bound none
      bind fun x => return .lam n t (← visit count? b (bound.push x) none) i
    | .letE n t v b nd => do
      let v ← visit count? v bound none
      bind fun x => return .letE n t v (← visit count? b (bound.push x) none) nd
    | .mdata d b => return .mdata d (← visit count? b bound none)
    | .proj s i b => return .proj s i (← visit count? b bound none)
    | e => pure e
  return if mark then addKeep e' else e'

def markShared (e : Expr) : Expr :=
  let (_, _, m) := visit none e #[] none |>.run (0, {})
  visit (some m) e #[] none |>.run' (0, {})

/-- How often the variable `k` occurs in `e`. -/
def uses (k : Nat) : Expr → Nat
  | .bvar i => if i == k then 1 else 0
  | .app f a => uses k f + uses k a
  | .lam _ t b _ | .forallE _ t b _ => uses k t + uses (k+1) b
  | .letE _ t v b _ => uses k t + uses k v + uses (k+1) b
  | .mdata _ e | .proj _ _ e => uses k e
  | _ => 0

/-- Does `e` run one loop over the variable `k`, with every use of `k` in that loop and none under
    a `fun`, which could run many times? -/
def readOnce (k : Nat) (e : Expr) : Bool :=
  let args := e.getAppArgs
  if (source? e).any fun i => args[i]! == .bvar k then
    uses k e == if args[endsAt e]?.any (isEnd e (endsAt e) · (.bvar k)) then 2 else 1
  else match e with
    | .app f a => (uses k f == 0 && readOnce k a) || (uses k a == 0 && readOnce k f)
    | .letE _ _ v b _ => (uses k v == 0 && readOnce (k+1) b) || (uses (k+1) b == 0 && readOnce k v)
    | .mdata _ e | .proj _ _ e => readOnce k e
    | _ => false

/-- Does `e` use the variable `k` exactly once, and not under a `fun`? -/
def onceOutside (k : Nat) : Expr → Bool
  | .bvar i => i == k
  | .app f a => (uses k f == 0 && onceOutside k a) || (uses k a == 0 && onceOutside k f)
  | .letE _ _ v b _ => (uses k v == 0 && onceOutside (k+1) b) || (uses (k+1) b == 0 && onceOutside k v)
  | .mdata _ b | .proj _ _ b => onceOutside k b
  | _ => false

/-- `let xs := loop; … xs.foldl …` with no other use of `xs` is `… loop.foldl …`. The loop then runs
    later, so it must be silent, and nothing in the body may use an array that it reads, except for its
    size: that array would still be shared there, and a write to it would copy it. -/
def inlineLet? (e : Expr) : MetaM (Option Expr) := do
  let .letE _ _ v b _ := e | return none
  if !isProducer v || !(readOnce 0 b || onceOutside 0 b) then return none
  let rest := b.replace fun e =>
    if e.isAppOfArity ``Array.size 2 && e.appArg!.isFVar then some (mkConst ``Nat.zero) else none
  for x in (collectFVars {} v).fvarIds do
    if rest.containsFVar x then
      let t ← whnfR (← x.getType)
      unless t.isConst && pureExtern t.constName! do return none
  unless ← silent v do return none
  return some (b.instantiate1 v)

/-- Definitions whose code Lean makes in another way, or which others name, stay alone. -/
def eligible (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && !isExtern env d.name && (Compiler.getImplementedBy? env d.name).isNone &&
  !isExport env d.name && !Compiler.hasSpecializeAttribute env d.name && !isNoncomputable env d.name &&
  !(isInstanceCore env d.name) && (csimp? env d.name).isNone &&
  !d.value.getUsedConstants.any fun n =>
    n == d.name || isRecCore env n || isBRecOnRecursor env n || n.getRoot == `WellFounded ||
    n.getRoot == `_private.Init.WF || (`Lean.Order).isPrefixOf n

/-- Fusion is on for the file being elaborated, except for the definitions this holds of. -/
initialize enabled : IO.Ref (Option (Expr → Bool)) ← IO.mkRef none

/-- The body of the program's own function `c` at the arguments of `e = c a₁ … aₙ`, if `ok` holds of it.
    No argument may be computed again: each is a variable or a constant, or its parameter is used once
    and not under a `fun` (or as the array of a loop and its size, as in `mk.filter p`). Functions of the library, `@[noinline]` ones and large ones stay calls. -/
def openCall? (e : Expr) (ok : Expr → Bool) : MetaM (Option Expr) := do
  let .const c us := e.getAppFn | return none
  let env ← getEnv
  let some (.defnInfo d) := env.find? c | return none
  if let some m := env.getModuleIdxFor? c then
    if (env.header.moduleNames[m.toNat]!).getRoot ∈ [`Init, `Std, `Lean, `Lake] then return none
  let mut body := d.value
  for _ in e.getAppArgs do
    let .lam _ _ b _ := body | return none
    body := b
  if !ok body || body.sizeWithoutSharing > 2000 ||
      Compiler.getInlineAttribute? env c matches some .noinline then return none
  -- The twin of `c` is no obstacle; any other replacement of its code is.
  unless (csimp? env c).all (· == c ++ `_fused) && eligible env d do return none
  if ((← enabled.get).any (· d.value)) then return none
  let args := e.getAppArgs
  for a in args, i in [0:args.size] do
    let k := args.size - 1 - i
    unless a.isAtomic || a.isAppOfArity ``OfNat.ofNat 3 || uses k body == 0 || onceOutside k body || readOnce k body || (← isType a) || (← isInstance a) do
      return none
  return some (body.instantiateLevelParams d.levelParams us |>.instantiateRev args)
where
  isInstance (a : Expr) : MetaM Bool := return (← isClass? (← inferType a)).isSome

/-- A call of a function that only makes an array, as the loop it stands for. -/
def maker? (e : Expr) : MetaM (Option Expr) :=
  if isProducer e then return none else openCall? e isProducer

/-- A loop over a call of such a function is a loop over a loop, and a call of a function that is one
    loop over its argument, with a fresh array as argument, is that loop. -/
def openLoops (e : Expr) : MetaM Expr := do
  let mut e := e
  if e.getAppFn.isConst && (source? e).isNone && !isProducer e then
    let args := e.getAppArgs
    for a in args, i in [0:args.size] do
      if isProducer a || (← maker? a).isSome then
        let k := args.size - 1 - i
        let reads := fun b => (source? b).any (fun j => b.getAppArgs[j]! == .bvar k) && readOnce k b
        if let some e' ← openCall? e reads then
          e := e'
          break
  if let some j := source? e then
    if let some xs ← maker? e.getAppArgs[j]! then
      let old := e.getAppArgs[j]!
      e := mkAppN e.getAppFn (e.getAppArgs.map fun a =>
        if a == old then xs else if a.isAppOfArity ``Array.size 2 && a.appArg! == old then
          mkApp a.appFn! xs else a)
  return e

/-- `inlineLet?` and `openLoops` everywhere in `e`, down to the depth `fuel`. -/
def inlineLets (fuel : Nat) (e : Expr) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  let inlineLets := inlineLets fuel
  let e ← openLoops e
  match e with
  | .letE n t v b nondep =>
    let opened := .letE n t ((← maker? v).getD v) b nondep
    if let some e' ← inlineLet? opened then return ← inlineLets e'
    withLetDecl n t (← inlineLets v) (nondep := nondep) fun x => do
      mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← inlineLets (b.instantiate1 x))
  | .lam n t b i => withLocalDecl n i t fun x => do mkLambdaFVars #[x] (← inlineLets (b.instantiate1 x))
  | .app f a => return e.updateApp! (← inlineLets f) (← inlineLets a)
  | .mdata _ b => return e.updateMData! (← inlineLets b)
  | .proj _ _ b => return e.updateProj! (← inlineLets b)
  | _ => return e

/-- `e` with all loops fused, and a proof; `none` if there was nothing to do. -/
def fuse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← inlineLets 1000 e
  if (e.find? isProducer).isNone && !SplitState.candidate e then return none
  let e := markShared e
  let done ← IO.mkRef false
  let pre (e : Expr) : SimpM Simp.Step := do
    if kept e && e.mdataExpr!.isAppOf ``Array.size then return .done { expr := e }
    if let some (e', pf) ← step? 100 e then
      done.set true
      return .visit { expr := e', proof? := some pf }
    if let some (e', pf) ← SplitState.split? (plain · false) e then
      done.set true
      return .visit { expr := e', proof? := some pf }
    return .continue
  let cfg : Simp.Config := {
    zeta := false, zetaUnused := false, zetaHave := false, letToHave := true,
    beta := false, eta := false, iota := false, proj := false, dsimp := false, index := false,
    failIfUnchanged := false }
  let ctx ← Simp.mkContext cfg (congrTheorems := (← getSimpCongrTheorems))
  let (r, _) ← Simp.main e ctx (methods := { pre, post := fun e => pure (.done { expr := e }) })
  unless ← done.get do return none
  return some (r.expr, ← r.getProof)

/-- Add the twin of `n`, if fusion changes it. -/
def addTwin (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return false
  unless eligible env d && !(← isProp d.type) do return false
  let some (value, pf) ← fuse? d.value | return false
  let twin := n ++ `_fused
  let eqn := n ++ `_fused_eq
  let us := d.levelParams.map mkLevelParam
  addDecl <| .defnDecl { d with name := twin, value, all := [twin] }
  let type ← mkEq (mkConst n us) (mkConst twin us)
  let pf ← mkExpectedTypeHint pf type
  addDecl <| .thmDecl { name := eqn, levelParams := d.levelParams, type, value := pf }
  if let some k := Compiler.getInlineAttribute? env n then
    let .ok env' := Compiler.setInlineAttribute (← getEnv) twin k | return false
    setEnv env'
  compileDecl (.defnDecl (← getConstInfoDefn twin))
  Compiler.CSimp.add eqn .global
  return true

initialize installed : IO.Ref Bool ← IO.mkRef false

/-- Lean's own handler for declarations, then a twin for the definition it added. A failure in the
    second step leaves the state of the first. -/
def elabAndFuse : Elab.Command.CommandElab := fun stx => do
  Elab.Command.elabDeclaration stx
  let some skip ← enabled.get | return
  unless Elab.Command.isDefLike stx[1] do return
  let id := stx[1][1][0].getId
  let env ← getEnv
  -- A program with access to the compiler can change the code of single functions by their names.
  if env.contains ``Compiler.LCNF.passManagerExt then return
  let full := (← getCurrNamespace) ++ id
  let some n := [full, mkPrivateName env full, id].find? env.contains | return
  if let some (.defnInfo d) := env.find? n then if skip d.value then return
  let saved ← get
  try
    unless ← Elab.Command.liftTermElabM (addTwin n) do set saved
  catch _ => set saved

/-- Run `act` with fusion after each definition whose body is not `skip`; `none` is no fusion. -/
def withFusion {α : Type} (on : Option (Expr → Bool)) (act : IO α) : IO α := do
  if on.isSome && !(← installed.get) then
    installed.set true
    Elab.Command.commandElabAttribute.addBuiltin ``Parser.Command.declaration ``elabAndFuse elabAndFuse
  let before ← enabled.get
  enabled.set on
  try act finally enabled.set before

end LeanNative.Driver.FuseLoops
