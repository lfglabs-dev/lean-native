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
was computed once stays one computation: `expand?` and `settled` keep work out of the loop. -/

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

/-- Computing it again, later or not at all costs nothing: a variable, function, type, proof or number, or an instance that the
library makes of these. An instance that a function of the program makes can take any work. -/
def isAtom (e : Expr) (fuel : Nat := 16) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  match e.consumeMData with
  | .fvar _ | .lit _ | .sort _ | .lam .. | .forallE .. => return true
  | .const c _ => return ((← getEnv).find? c).any (fun i => i.isCtor || i.type.isForall) || (← isType e) ||
    (← isClass? (← inferType e)).isSome
  | e =>
    if (← isProof e) || (← isType e) then return true
    let .const c _ := e.getAppFn | return false
    unless c == ``OfNat.ofNat || ((← getEnv).getModuleIdxFor? c).isSome && (← isClass? (← inferType e)).isSome do return false
    e.getAppArgs.allM (isAtom · fuel)

/-- Can the function `f` stand in a loop that calls it, or does the program compute something once to get `f`? As in
`foldl (combine (heavy a))`, where `heavy a` is computed once. -/
def settled (f : Expr) : MetaM Bool := do
  let f := f.consumeMData
  return (← isAtom f) || (f.getAppFn.isConst && (← f.getAppArgs.allM (isAtom ·)))

/-- The body of a helper with its arguments. An argument that takes work has to stay one computation: it is read once and not in a
function, and nobody can see when it is computed. -/
def expand? (rules : Rules) (value : Expr) (args : Array Expr) : MetaM (Option Expr) :=
  lambdaBoundedTelescope value args.size fun xs body => do
    unless xs.size == args.size do return none
    for x in xs, a in args do
      unless (← isAtom a) || (reads x.fvarId! body == 1 && (← rules.still? a).isNone) do return none
    return some (body.replaceFVars xs args).headBeta

/-- The producer behind `e`: below `mdata`, and in the body of a helper function of the program that is not recursive. A
constant without parameters is no helper: it is computed once for the whole program. -/
def producer? (rules : Rules) (s : Sequence) (e : Expr) (fuel : Nat := 8) : MetaM (Option (Stage × Expr × Expr)) := do
  let e := e.consumeMData.headBeta
  if let some r := s.take e then return some r
  let .const c us := e.getAppFn | return none
  let fuel + 1 := fuel | return none
  unless rules.helper c && e.isApp do return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  if d.safety != .safe || (← isRecursiveDefinition c) then return none
  let some body ← expand? rules (d.value.instantiateLevelParams d.levelParams us) e.getAppArgs | return none
  producer? rules s body fuel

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
  let mut op := op
  let mut src := src
  let mut proof ← mkEqRefl e
  let mut stages := []
  while true do
    let some (stage, g, a) ← producer? rules s src | break
    -- Lean computes a closed term once for all calls, the joined loop would do it each time
    if e.hasFVar && !src.hasFVar then
      log.modify fun l => { l with left := "a producer without a variable is computed only once" :: l.left }
      break
    unless (← settled g) && (← settled op) do
      log.modify fun l => { l with left := "a function of the loop takes work that is done once" :: l.left }
      break
    if let some why ← rules.quiet? g then
      log.modify fun l => { l with left := why :: l.left }
      break
    -- the type of `a` can have another name
    let .forallE _ elem _ _ ← whnf (← inferType g) | break
    let next ← join stage g op elem acc
    let law ← mkConstWithFreshMVarLevels (s.law stage)
    let new ← whole next a
    let old ← whole op src
    let (ms, _, type) ← forallMetaTelescope (← inferType law)
    let some (_, lhs, _) := type.eq? | throwError "{s.law stage} is not an equation"
    unless ← isDefEq lhs old do throwError "{s.law stage} does not fit"
    -- the right side of the law is `new` by unfolding; the kernel checks that
    proof ← mkEqTrans proof (← mkExpectedTypeHint (← instantiateMVars (mkAppN law ms)) (← mkEq old new))
    op := next
    src := a
    stages := stages ++ [stage]
  if stages.isEmpty then return none
  return some { parts := stages.map Stage.text, new := ← whole op src, proof }

/-- How deep `let`s are followed. -/
def depth : Nat := 200

/-- Put the value of a `let` in its place if it is a producer that is read once. What stands between is then computed before it. -/
def inlineProducers (rules : Rules) (e : Expr) (fuel : Nat := depth) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  match e with
  | .mdata _ b => inlineProducers rules b fuel
  | .letE n t v b nondep =>
    let v ← inlineProducers rules v fuel
    let made ← sequences.anyM fun s => return (← producer? rules s v).isSome
    withLetDecl n t v (nondep := nondep) fun x => do
      let b' := b.instantiate1 x
      if made && reads x.fvarId! b' == 1 && (← rules.still? v).isNone then inlineProducers rules (b.instantiate1 v) fuel
      else mkLetFVars #[x] (← inlineProducers rules b' fuel) (usedLetOnly := false) (generalizeNondepLet := false)
  | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← inlineProducers rules b fuel)
  | _ => return e

mutual

/-- Use `hit?` everywhere in `e`, add what it did to `log`, and prove `e = new`. -/
def joinIn (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (log : IO.Ref Log) (e : Expr) (fuel : Nat := depth) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars then return .continue
    if e.isLet then
      let before ← log.get
      try
        let (new, proof) ← (withNewMCtxDepth (withConfig (fun _ => {}) (joinLet hit? log e fuel)) : MetaM _)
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
def joinLet (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (log : IO.Ref Log) (e : Expr) (fuel : Nat) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  let .letE n t v b nondep := e | joinIn hit? log e fuel
  let (v', pv) ← joinIn hit? log v fuel
  -- the rest does not see the value, or the joined value would have to be put into its types
  let (b', pb) ← withLocalDeclD n t fun x => do
    let (b', pb) ← joinIn hit? log (b.instantiate1 x) fuel
    return (← mkLambdaFVars #[x] b', ← mkLambdaFVars #[x] pb)
  let new := .letE n t v' b'.bindingBody! nondep
  let first ← mkCongrArg (.lam n t b .default) pv
  return (new, ← mkExpectedTypeHint (← mkEqTrans first (pb.beta #[v'])) (← mkEq e new))

end

/-- What became of a body: the rewrites, why other places were left, the new body and a proof of `body = new`. -/
structure Result extends Log where
  new : Expr
  proof : Expr

/-- Use `hit?` everywhere in `body`. Nothing was done if `found` is empty. -/
def everywhere (hit? : IO.Ref Log → Expr → MetaM (Option Hit)) (body : Expr) (start : Expr := body) : MetaM Result := do
  let log ← IO.mkRef {}
  let (new, proof) ← joinIn hit? log start
  let { found, left } ← log.get
  return { found := found.reverse, left := left.reverse.eraseDups, new, proof := ← mkExpectedTypeHint proof (← mkEq body new) }

/-- Join every fold in `body`. -/
def rewrite (rules : Rules) (body : Expr) : MetaM Result := do
  everywhere (fuse? rules) body (← inlineProducers rules body)

end LeanNative.Driver.FoldFusion
