import Lean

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
  ``Array.zip, ``List.map, ``List.filter, ``List.foldl, ``List.range, ``Nat.fold]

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

def isZero (e : Expr) : Bool := e.nat? == some 0 || e.rawNatLit? == some 0

/-- `xs.foldl g init` over all of `xs`, as `(g, init, xs)`; also `List.foldl`. -/
def fold? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Array.foldl, #[_, _, g, init, xs, start, stop]) =>
    if isZero start && stop.isAppOfArity ``Array.size 2 && stop.appArg! == xs then some (g, init, xs)
    else none
  | (``List.foldl, #[_, _, g, init, xs]) => some (g, init, xs)
  | _ => none

/-- The theorem for a consumer of `xs`, its first arguments, and the function it calls. -/
def producer? (xs : Expr) : Option (Name × Array Expr × Option Expr) :=
  let whole (ys start stop : Expr) :=
    isZero start && stop.isAppOfArity ``Array.size 2 && stop.appArg! == ys
  match xs.getAppFnArgs with
  | (``Array.map, #[_, _, f, ys]) => some (`fuse_foldl_map, #[f, ys], some f)
  | (``Array.filter, #[_, p, ys, start, stop]) =>
    if whole ys start stop then some (`fuse_foldl_filter, #[p, ys], some p) else none
  | (``Array.filterMap, #[_, _, f, ys, start, stop]) =>
    if whole ys start stop then some (`fuse_foldl_filterMap, #[f, ys], some f) else none
  | (``Array.range, #[n]) => some (`fuse_foldl_range, #[n], none)
  | (``Array.zip, #[_, _, ys, zs]) => some (`fuse_foldl_zip, #[ys, zs], none)
  | (``List.map, #[_, _, f, ys]) => some (`fuse_list_foldl_map, #[f, ys], some f)
  | (``List.filter, #[_, p, ys]) => some (`fuse_list_foldl_filter, #[p, ys], some p)
  | (``List.range, #[n]) => some (`fuse_list_foldl_range, #[n], none)
  | _ => none

def thm (n : Name) : Name := `LeanNative.SafeLoops ++ n

/-- One fusion step at the root of `e`: the new expression and a proof of `e = new`. -/
def step? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let use (t : Name) (args : Array Expr) (calls? : Option Expr) (g : Expr) := do
    if let some f := calls? then unless ← silent f do
      unless ← silent g do return none
      -- `map` takes each element out of its array, so `f` can write a row in place. A fold does not,
      -- and `f` would copy the row. A silent `f` has no such writes: they are no `pureExtern`.
      if t == `fuse_foldl_map || t == `fuse_list_foldl_map then
        unless ← plain (← whnfR (← inferType f)).bindingDomain! false do return none
    let pf ← mkAppM (thm t) args
    -- `instantiateForall` would copy an argument into every place that reads it, so the functions
    -- go in as variables first.
    let some rhs ← withLocalDeclsD (← args.mapM fun a => do
        return (`f, fun _ => inferType a)) fun xs => do
      let some (_, _, rhs) := (← inferType (mkAppN (← mkAppM (thm t) xs) #[])).eq? | return none
      return some (rhs.replace fun e => do args[← xs.idxOf? e]?)
      | return none
    let rhs := applyLets rhs
    return some (rhs, ← mkExpectedTypeHint pf (← mkEq e rhs))
  if let some (g, init, xs) := fold? e then
    let some (t, args, calls?) := producer? xs | return none
    match args with
    | #[f, ys] => if calls?.isSome then use t #[f, g, init, ys] calls? g else use t #[g, init, f, ys] none g
    | args => use t (#[g, init] ++ args) none g
  else match e.getAppFnArgs with
    | (``Array.map, #[_, _, g, xs]) => match xs.getAppFnArgs with
      | (``Array.map, #[_, _, f, ys]) => use `fuse_map_map #[f, g, ys] (some f) g
      | _ => return none
    | _ => return none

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
  let once := e.isAppOf ``Array.map || e.isAppOf ``List.foldl || e.isAppOf ``List.map ||
    e.isAppOf ``List.filter
  let source := match fold? e, producer? e with
    | some (_, _, xs), _ => some xs
    | _, some (_, args, _) => args.back?
    | _, _ => none
  -- The other array loops name the array a second time, for its size.
  if source == some (.bvar k) then uses k e == (if once then 1 else 2)
  else match e with
    | .app f a => (uses k f == 0 && readOnce k a) || (uses k a == 0 && readOnce k f)
    | .letE _ _ v b _ => (uses k v == 0 && readOnce (k+1) b) || (uses (k+1) b == 0 && readOnce k v)
    | .mdata _ e | .proj _ _ e => readOnce k e
    | _ => false

/-- `let xs := loop; … xs.foldl …` with no other use of `xs` is `… loop.foldl …`. The loop then runs
    later, so it must be silent, and nothing in the body may use an array that it reads, except for its
    size: that array would still be shared there, and a write to it would copy it. -/
def inlineLet? (e : Expr) : MetaM (Option Expr) := do
  let .letE _ _ v b _ := e | return none
  if (producer? v).isNone || !readOnce 0 b then return none
  let rest := b.replace fun e =>
    if e.isAppOfArity ``Array.size 2 && e.appArg!.isFVar then some (mkConst ``Nat.zero) else none
  for x in (collectFVars {} v).fvarIds do
    if rest.containsFVar x then
      let t ← whnfR (← x.getType)
      unless t.isConst && pureExtern t.constName! do return none
  unless ← silent v do return none
  return some (b.instantiate1 v)

/-- `inlineLet?` everywhere in `e`, down to the depth `fuel`. -/
def inlineLets (fuel : Nat) (e : Expr) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  let inlineLets := inlineLets fuel
  match e with
  | .letE n t v b nondep =>
    if let some e' ← inlineLet? e then return ← inlineLets e'
    withLetDecl n t (← inlineLets v) (nondep := nondep) fun x => do
      mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← inlineLets (b.instantiate1 x))
  | .lam n t b i => withLocalDecl n i t fun x => do mkLambdaFVars #[x] (← inlineLets (b.instantiate1 x))
  | .app f a => return e.updateApp! (← inlineLets f) (← inlineLets a)
  | .mdata _ b => return e.updateMData! (← inlineLets b)
  | .proj _ _ b => return e.updateProj! (← inlineLets b)
  | _ => return e

/-- `e` with all loops fused, and a proof; `none` if there was nothing to do. -/
def fuse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if (e.find? fun e => (producer? e).isSome).isNone then return none
  let e ← inlineLets 1000 e
  let done ← IO.mkRef false
  let pre (e : Expr) : SimpM Simp.Step := do
    if let some (e', pf) ← step? e then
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

/-- Definitions whose code Lean makes in another way, or which others name, stay alone. -/
def eligible (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && !isExtern env d.name && (Compiler.getImplementedBy? env d.name).isNone &&
  !isExport env d.name && !Compiler.hasSpecializeAttribute env d.name && !isNoncomputable env d.name &&
  !(isInstanceCore env d.name) && (csimp? env d.name).isNone &&
  !d.value.getUsedConstants.any fun n =>
    n == d.name || isRecCore env n || isBRecOnRecursor env n || n.getRoot == `WellFounded ||
    n.getRoot == `_private.Init.WF || (`Lean.Order).isPrefixOf n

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

/-- Fusion is on for the file being elaborated, except for the definitions this holds of. -/
initialize enabled : IO.Ref (Option (Expr → Bool)) ← IO.mkRef none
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
