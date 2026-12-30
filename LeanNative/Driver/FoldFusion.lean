import Lean
import Std.Data.HashMap

/-! # Fusion of `map`, `filter` and `filterMap` into the fold that reads them

A rewrite of definitions, proved per program: for a function `f` of the program with a fold over a chain of producers, this
module defines `f._fused`, whose only loop is the fold, and proves `f = f._fused`. The equations are theorems of Lean's own
library, for all element types, functions and predicates, so the chain can have any length, the operator needs no law, and
producers may stand in helper functions or `let`s of the program.

Nothing here is trusted for the equation: a wrong proposal is not a theorem, and the kernel refuses it. An equation says
nothing about the order of work. The joined loop calls a function `g` of `map g` for one element at a time, between the calls
of the operator, or not at all if the operator ignores the element. `Rules.quiet?` decides for which `g` nobody can see that. What
the source computes before the loop stays there: `applied` puts it there, `apart` keeps Lean's compiler from moving it back, and
`settled` refuses a function that still has to be made.

This module sees terms, not what Lean's compiler makes of them. So who installs `f._fused` has to find out more: whether the rest of
`f` is silent too, since a value before the loop may not be needed any more; whether the callers still have to compute the same
arguments; and whether Lean computed a producer once for the whole program, as it does if no variable is left in it. -/

namespace LeanNative.Driver.FoldFusion
open Lean Meta

/-- A producer, the fold that reads it, and the theorem that joins them. -/
inductive Stage where
  | map | filter | filterMap
  deriving BEq, Repr

def Stage.text : Stage → String
  | .map => "map" | .filter => "filter" | .filterMap => "filterMap"

/-- Producers and folds of one sequence type. `take` gives (stage, function, source) of a producer. -/
structure Sequence where
  type : Name
  fold : Name
  take : Expr → Option (Stage × Expr × Expr)
  law : Stage → Name

/-- What the caller decides. -/
structure Rules where
  /-- may the definition of this helper stand for its code? -/
  helper : Name → Bool
  /-- why someone could see when, or whether, this function of a producer is called; `none` if nobody can -/
  quiet? : Expr → MetaM (Option String)
  /-- why someone could see when this value is computed; `none` if nobody can -/
  still? : Expr → MetaM (Option String)

/-- The functions with a range as their last two arguments, and the number of all arguments. -/
def ranged : List (Name × Nat) := [(``Array.foldl, 7), (``Array.filter, 5), (``Array.filterMap, 6)]

/-- A call of one of `ranged` without its range, if that is "from 0 to the end of `a`", the argument before it. -/
def whole? (e : Expr) : Option Expr := do
  let .app (.app (.app h a) start) stop := e | none
  let .const c _ := h.getAppFn | none
  guard (ranged.contains (c, e.getAppNumArgs))
  guard (start.nat? == some 0 || start.rawNatLit? == some 0)
  guard (stop.isAppOfArity ``Array.size 2 && stop.appArg! == a)
  return .app h a

def array : Sequence where
  type := ``Array
  fold := ``Array.foldl
  take e := match e.getAppFnArgs, (whole? e).map (·.getAppArgs) with
    | (``Array.map, #[_, _, f, a]), _ => some (.map, f, a)
    | (``Array.filter, _), some #[_, p, a] => some (.filter, p, a)
    | (``Array.filterMap, _), some #[_, _, f, a] => some (.filterMap, f, a)
    | _, _ => none
  law
    | .map => ``Array.foldl_map
    | .filter => ``Array.foldl_filter
    | .filterMap => ``Array.foldl_filterMap

def list : Sequence where
  type := ``List
  fold := ``List.foldl
  take e := match e.getAppFnArgs with
    | (``List.map, #[_, _, f, a]) => some (.map, f, a)
    | (``List.filter, #[_, p, a]) => some (.filter, p, a)
    | (``List.filterMap, #[_, _, f, a]) => some (.filterMap, f, a)
    | _ => none
  law
    | .map => ``List.foldl_map
    | .filter => ``List.foldl_filter
    | .filterMap => ``List.foldl_filterMap

def sequences : List Sequence := [array, list]

/-- How often the variable `x` is read: 0, 1, or 2 for more. The end `x.size` of a range over all of `x` does not count, it goes
with the range. Shared parts of `e` are visited once. -/
def reads (x : FVarId) (e : Expr) : Nat := ((go e).run {}).1
where
  once (e : Expr) (count : StateM (Std.HashMap Expr Nat) Nat) : StateM (Std.HashMap Expr Nat) Nat := do
    unless e.hasFVar do return 0
    if let some n := (← get)[e]? then return n
    let n := min (← count) 2
    modify (·.insert e n)
    return n
  go : Expr → StateM (Std.HashMap Expr Nat) Nat
    | .fvar y => return if x == y then 1 else 0
    | .app f a => once (.app f a) do
      let n ← go f
      if (whole? (.app f a)).isSome then return n else return n + (← go a)
    -- below a binder a value could be computed many times
    | .lam n t b i => once (.lam n t b i) do return 2 * ((← go t) + (← go b))
    | .forallE n t b i => once (.forallE n t b i) do return 2 * ((← go t) + (← go b))
    | .letE n t v b i => once (.letE n t v b i) do return (← go t) + (← go v) + (← go b)
    | .mdata _ b | .proj _ _ b => go b
    | _ => return 0

/-- Is an instance of the class `type` a record of functions, which takes no work to make? Not so `Decidable`, whose instance is the
answer of a test, or `Inhabited`, which holds a value. -/
def isRecord (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isForall then return true
  let some info := type.getAppFn.constName?.bind (getStructureInfo? (← getEnv)) | return false
  info.fieldNames.allM fun f => do
    let some proj := (← getEnv).find? (info.structName ++ f) | return false
    -- the parameters, the instance, and then a function
    forallBoundedTelescope proj.type (some (type.getAppNumArgs + 1)) fun _ t => return (← whnfR t).isForall || (← isProp t)

/-- Is `e` a value already, so that it costs nothing to use it often, later or not at all: a variable, function, constant, type,
proof or number, or an instance that the library makes of these? The state holds what is known to be one. -/
def atom (e : Expr) (fuel : Nat := 16) : StateT (Std.HashSet Expr) MetaM Bool := do
  let fuel + 1 := fuel | return false
  let e := e.consumeMData
  if (← get).contains e then return true
  let ok ← match e with
    | .fvar _ | .lit _ | .sort _ | .lam .. | .forallE .. => pure true
    | .const c _ => pure <| ((← getEnv).find? c).any (fun i => i.isCtor || i.type.isForall) || (← isType e) || (← isClass? (← inferType e)).isSome
    | e => if (← isProof e) || (← isType e) then pure true else
      match e.getAppFn with
      | .const c _ => do
        let env ← getEnv
        -- an instance of the library, not any call that gives one, such as `id (heavy a)`
        let made (c : Name) := (env.getModuleIdxFor? c).isSome && isInstanceCore env c
        if let (``OfNat.ofNat, #[_, n, i]) := e.getAppFnArgs then
          -- with a variable in it the number can take work: `1 : BitVec n` computes `2 ^ n`
          pure (n.isRawNatLit && !e.hasFVar && i.getAppFn.constName?.any made) <&&> i.getAppArgs.allM (atom · fuel)
        else if made c && (← isRecord (← inferType e)) then e.getAppArgs.allM (atom · fuel)
        else pure false
      | _ => pure false
  if ok then modify (·.insert e)
  return ok

def isAtom (e : Expr) : MetaM Bool := (atom e).run' {}

/-- Can the function `f` stand in a loop that calls it, or does the program compute something once to get `f`? As in
`foldl (combine (heavy a))`, where `heavy a` is computed once. A call can stand there if it still waits for an argument, or if it takes a
function out of an instance. Any other call computes the function, such as `choose n` with `choose : (n : Nat) → α` and a function type `α`. -/
def settled (f : Expr) : MetaM Bool := do
  let f := f.consumeMData
  if ← isAtom f then return true
  let .const c _ := f.getAppFn | return false
  let env ← getEnv
  let waits := match env.getProjectionFnInfo? c, env.find? c with
    | some p, _ => p.fromClass && f.getAppNumArgs == p.numParams + 1
    | _, some (.ctorInfo i) => f.getAppNumArgs < i.numParams + i.numFields
    | _, some (.defnInfo d) => f.getAppNumArgs < d.value.getNumHeadLambdas
    | _, _ => false
  return waits && (← f.getAppArgs.allM (isAtom ·))

/-- The body of the function `f` with its arguments, for `act`. An argument that is not a value yet becomes a `let`, which `act` gets
in `lets`: so it stays one computation, before the body. `none` if somebody can see when it is computed, or if it would not stay there. -/
def applied {α : Type} (rules : Rules) (act : Array Expr → Expr → MetaM (Option α)) (lets : Array Expr) (f : Expr) :
    List Expr → MetaM (Option α)
  | [] => act lets f
  | a :: rest => do
    let .lam n t b _ := f | act lets (mkAppN f (a :: rest).toArray)
    if ← isAtom a then return ← applied rules act lets (b.instantiate1 a) rest
    unless (← rules.still? a).isNone do return none
    -- Lean's compiler moves an instance to its uses, back into the loop
    if (← isClass? t).isSome then return none
    -- an array or list that is read once can be a producer of the chain
    let once ← withLocalDeclD n t fun x => return reads x.fvarId! (b.instantiate1 x) == 1
    if once && sequences.any (·.type == (← whnfR t).getAppFn.constName?) then
      return ← applied rules act lets (b.instantiate1 a) rest
    withLetDecl n t a fun x => applied rules act (lets.push x) (b.instantiate1 x) rest

/-- Open `let`s, applied functions, and helpers of the program that are not recursive, until `stop` accepts what is inside. A
constant without parameters is no helper: it is computed once for the whole program. -/
def opened {α : Type} (rules : Rules) (stop : Expr → Bool) (act : Array Expr → Expr → MetaM (Option α)) (lets : Array Expr) (e : Expr)
    (fuel : Nat := 32) : MetaM (Option α) := do
  let fuel + 1 := fuel | return none
  let e := e.consumeMData
  if stop e then return ← act lets e
  let next lets e := opened rules stop act lets e fuel
  if let .letE n t v b _ := e then return ← applied rules next lets (.lam n t b .default) [v]
  unless e.isApp do return none
  let args := e.getAppArgs.toList
  match e.getAppFn with
  | .lam n t b i => applied rules next lets (.lam n t b i) args
  | .const c us =>
    unless rules.helper c do return none
    let some (.defnInfo d) := (← getEnv).find? c | return none
    if d.safety != .safe || (← isRecursiveDefinition c) then return none
    applied rules next lets (d.value.instantiateLevelParams d.levelParams us) args
  | _ => return none

/-- `e` with the values of `lets` in their place. -/
def inlined (lets : Array Expr) (e : Expr) : MetaM Expr :=
  lets.foldrM (init := e) fun x e => return e.replaceFVar x ((← x.fvarId!.getValue?).getD x)

/-- The step of the joined loop. A mapped element gets a `let`, so it is computed once also if `op` reads it twice. -/
def join (stage : Stage) (g op elem acc : Expr) : MetaM Expr :=
  withLocalDeclD `acc acc fun r => withLocalDeclD `x elem fun x => do
    let gx := (mkApp g x).headBeta
    let body ← match stage with
      | .map => withLetDecl `y (← inferType gx) gx fun y => do mkLetFVars #[y] (mkApp2 op r y).headBeta
      -- the instance of the library's theorem, not one that the program may have
      | .filter => mkAppOptM ``ite #[none, ← mkEq gx (mkConst ``true), mkApp2 (mkConst ``instDecidableEqBool) gx (mkConst ``true),
          (mkApp2 op r x).headBeta, r]
      | .filterMap =>
        let .app _ b ← whnfR (← inferType gx) | throwError "not an option"
        let some := ← withLocalDeclD `y b fun y => do mkLambdaFVars #[y] (mkApp2 op r y).headBeta
        mkAppM ``Option.elim #[gx, r, some]
    mkLambdaFVars #[r, x] body

/-- A rewrite of one term, by any rule. -/
structure Hit where
  rule : String := "fold-fusion"
  /-- what the receipt says about it: for a joined fold its producers from the last to the first -/
  parts : List String
  new : Expr
  proof : Expr

/-- What a search has found, and why it left something as it was. -/
structure Log where
  /-- the rules that were used, with the parts of their `Hit` -/
  found : List (String × List String) := []
  left : List String := []

/-- A fold that is equal to the term of `fuse?`: its operator, source, the proof, and the `let`s before it. -/
structure Chain where
  op : Expr
  src : Expr
  proof : Expr
  stages : List Stage := []
  lets : Array Expr := #[]

/-- Join the producers that the fold `e` reads, up to the first that has to stay. -/
def fuse? (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  let .const c _ := e.getAppFn | return none
  let some s := sequences.find? (·.fold == c) | return none
  -- a fold of a part of an array is left alone
  let some short := if s.fold == ``Array.foldl then whole? e else some e | return none
  let #[_, _, op, init, src] := short.getAppArgs | return none
  let acc ← inferType init
  let whole (op a : Expr) : MetaM Expr := do
    if s.fold == ``Array.foldl then
      mkAppOptM s.fold #[none, none, op, init, a, mkNatLit 0, ← mkAppM ``Array.size #[a]]
    else mkAppM s.fold #[op, init, a]
  let finish (c : Chain) : MetaM (Option Hit) := do
    if c.stages.isEmpty then return none
    let new ← mkLetFVars c.lets (← whole c.op c.src)
    return some { parts := c.stages.map Stage.text, new, proof := ← mkExpectedTypeHint (← inlined c.lets c.proof) (← mkEq e new) }
  let leave (c : Chain) (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := why :: l.left }
    finish c
  let rec go (c : Chain) (fuel : Nat) : MetaM (Option Hit) := do
    let fuel + 1 := fuel | finish c
    let hit ← opened rules (fun e => (s.take e).isSome) (lets := c.lets) (e := c.src) fun lets producer => do
      let some (stage, g, a) := s.take producer | return none
      -- Lean computes a closed term once for all calls, the joined loop would do it each time
      if e.hasFVar && !c.src.hasFVar then return ← leave c "a producer without a variable is computed only once"
      unless (← settled g) && (← settled c.op) do return ← leave c "a function of the loop takes work that is done once"
      if let some why ← rules.quiet? g then return ← leave c why
      -- the type of `a` can have another name
      let .forallE _ elem _ _ ← whnf (← inferType g) | return none
      let next ← join stage g c.op elem acc
      let law ← mkConstWithFreshMVarLevels (s.law stage)
      let new ← whole next a
      let old ← whole c.op c.src
      let (ms, _, type) ← forallMetaTelescope (← inferType law)
      let some (_, lhs, _) := type.eq? | throwError "{s.law stage} is not an equation"
      unless ← isDefEq lhs (← whole c.op producer) do throwError "{s.law stage} does not fit"
      -- the right side of the law is `new` by unfolding, and `c.src` is `producer`; the kernel checks that
      let proof ← mkEqTrans c.proof (← mkExpectedTypeHint (← instantiateMVars (mkAppN law ms)) (← mkEq old new))
      go { op := next, src := a, proof, stages := c.stages ++ [stage], lets } fuel
    match hit with
    | some h => return some h
    | none => finish c
  go { op, src, proof := ← mkEqRefl e } 64

/-- What a rewrite may cost: a function with more parts than this is left alone, also if its term shares most of them. -/
def budget : Nat := 20000

def tick (steps : IO.Ref Nat) : MetaM Unit := do
  steps.modify (· + 1)
  if (← steps.get) > budget then throwError "the function is too large"

/-- How deep `let`s are followed. -/
def depth : Nat := 200

/-- Put the value of a `let` in its place if it is a producer that is read once. What stands between is then computed before it. -/
def inlineProducers (rules : Rules) (steps : IO.Ref Nat) (e : Expr) (fuel : Nat := depth) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  tick steps
  match e with
  | .mdata _ b => inlineProducers rules steps b fuel
  | .letE n t v b nondep =>
    let v ← inlineProducers rules steps v fuel
    let made ← sequences.anyM fun s =>
      return (← opened rules (fun e => (s.take e).isSome) (fun _ _ => return some ()) #[] v).isSome
    withLetDecl n t v (nondep := nondep) fun x => do
      let b' := b.instantiate1 x
      if made && reads x.fvarId! b' == 1 && (← rules.still? v).isNone then inlineProducers rules steps (b.instantiate1 v) fuel
      else mkLetFVars #[x] (← inlineProducers rules steps b' fuel) (usedLetOnly := false) (generalizeNondepLet := false)
  | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← inlineProducers rules steps b fuel)
  | _ => return e

mutual

/-- Use `hit?` everywhere in `e`, add what it did to `log`, and prove `e = new`. -/
def joinIn (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (steps : IO.Ref Nat) (log : IO.Ref Log) (e : Expr) (fuel : Nat := depth) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars then return .continue
    if e.isLet then
      let before ← log.get
      try
        let (new, proof) ← (withNewMCtxDepth (withConfig (fun _ => {}) (joinLet hit? steps log e fuel)) : MetaM _)
        return .done { expr := new, proof? := some proof }
      catch err =>
        log.set { before with left := s!"a let: {← err.toMessageData.toString}" :: before.left }
        return .continue
    match ← (withNewMCtxDepth (withConfig (fun _ => {}) (hit? log e)) : MetaM _) with
    | none => return .continue
    | some h =>
      log.modify fun l => { l with found := (h.rule, h.parts) :: l.found }
      -- on into the elements, which can have folds of their own
      return .visit { expr := h.new, proof? := some h.proof }
  -- the simplifier only visits the subterms and assembles the congruence proof
  let ctx ← Simp.mkContext {
    zeta := false, zetaUnused := false, zetaHave := false, beta := false, eta := false, proj := false, iota := false
    dsimp := false, implicitDefEqProofs := false, letToHave := false }
  let (r, _) ← Simp.main e ctx (methods := { pre, post := fun _ => return .continue, discharge? := fun _ => return none })
  return (r.expr, ← r.getProof)

/-- The same in both parts of a `let`, which the simplifier leaves alone. -/
def joinLet (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (steps : IO.Ref Nat) (log : IO.Ref Log) (e : Expr) (fuel : Nat) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  tick steps
  let .letE n t v b nondep := e | joinIn hit? steps log e fuel
  let (v', pv) ← joinIn hit? steps log v fuel
  -- the rest does not see the value, or the joined value would have to be put into its types
  let (b', pb) ← withLocalDeclD n t fun x => do
    let (b', pb) ← joinIn hit? steps log (b.instantiate1 x) fuel
    return (← mkLambdaFVars #[x] b', ← mkLambdaFVars #[x] pb)
  let new := .letE n t v' b'.bindingBody! nondep
  let first ← mkCongrArg (.lam n t b .default) pv
  return (new, ← mkExpectedTypeHint (← mkEqTrans first (pb.beta #[v'])) (← mkEq e new))

end

/-- What became of a body: the rewrites, why other places were left, the new body and a proof of `body = new`. -/
structure Result extends Log where
  new : Expr
  proof : Expr

/-- Use `hit?` everywhere in `start`, which is `body` by unfolding. Nothing was done if `found` is empty. -/
def everywhere (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (steps : IO.Ref Nat) (body start : Expr) : MetaM Result := do
  let log ← IO.mkRef {}
  let (new, proof) ← joinIn hit? steps log start
  let { found, left } ← log.get
  return { found := found.reverse, left := left.reverse.eraseDups, new, proof := ← mkExpectedTypeHint proof (← mkEq body new) }

/-- Join every fold in `body`. -/
def rewrite (rules : Rules) (body : Expr) : MetaM Result := do
  let steps ← IO.mkRef 0
  everywhere (fuse? rules) steps body (← inlineProducers rules steps body)

/-- Loops of the library: the variables of a function given to one of them change from round to round. -/
def loops : List Name := [``Array.foldl, ``List.foldl, ``Nat.fold, ``Array.map, ``List.map, ``Array.filter, ``List.filter, ``Array.filterMap,
  ``List.filterMap, ``Array.ofFn]

/-- Make a function of its own, named by `name`, out of each fold in `e` that reads a variable of `lets`, and give the names to `made`.
What the loop reads are then parameters. Otherwise Lean's compiler can copy the value of a `let` into the loop, and does so for each that
is an instance or a test, or that is built from one. Also the variables of a `match` or of `do` become `let`s in the compiler, so all count
as such but those of the program's function and, if `round`, of the function `e`. The new term is `e` by unfolding. -/
def apart (name : Nat → Name) (levels : List Name) (made : IO.Ref (Array Name)) (steps : IO.Ref Nat) (e : Expr)
    (lets : Std.HashSet FVarId := {}) (round := false) (fuel : Nat := depth) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "the function is too large"
  tick steps
  let within e lets (round := false) := apart name levels made steps e lets round fuel
  match e with
  | .mdata _ b => within b lets
  | .proj s i b => return .proj s i (← within b lets)
  | .lam n t b i => withLocalDecl n i t fun x => do
    mkLambdaFVars #[x] (← within (b.instantiate1 x) (if round then lets else lets.insert x.fvarId!) (round && b.isLambda))
  | .letE n t v b nondep => do
    let v ← within v lets
    withLocalDeclD n t fun x => do
      return .letE n t v ((← within (b.instantiate1 x) (lets.insert x.fvarId!)).abstract #[x]) nondep
  | .app .. => do
    let head := e.getAppFn
    let round := loops.any head.isConstOf
    let new := mkAppN (← if head.isConst || head.isFVar then pure head else within head lets) (← e.getAppArgs.mapM (within · lets round))
    unless [``Array.foldl, ``List.foldl, ``Nat.fold].any head.isConstOf && new.hasAnyFVar lets.contains do return new
    let vars ← (collectFVars {} new).addDependencies
    let params := ((← getLCtx).sortFVarsByContextOrder vars.fvarIds).map mkFVar
    let value ← instantiateMVars (← mkLambdaFVars params new)
    let name := name (← made.get).size
    addDecl <| .defnDecl { name, levelParams := levels, type := ← inferType value, value, hints := .abbrev, safety := .safe }
    made.modify (·.push name)
    return mkAppN (.const name (levels.map mkLevelParam)) params
  | _ => return e

end LeanNative.Driver.FoldFusion
