import Lean

/-! # Fusion of `map`, `filter` and `filterMap` into the fold that reads them

A rewrite of definitions, proved per program: for a function `f` of the program with a fold over a chain of producers, this
module defines `f._fused`, whose only loop is the fold, and proves `f = f._fused`. The equations are theorems of Lean's own
library, for all element types, functions and predicates, so the chain can have any length, the operator needs no law, and
producers may stand in helper functions or `let`s of the program.

Nothing here is trusted: a wrong proposal is not a theorem, and the kernel refuses it. What the equation does not cover is
output from pure code (`dbg_trace`, panics), whose order would change; `quiet?` refuses such functions. -/

namespace LeanNative.Driver.FoldFusion
open Lean Meta

/-- A producer, the fold that reads it, and the theorem that joins them. -/
inductive Stage where
  | map | filter | filterMap
  deriving BEq, Repr

/-- Producers and folds of one sequence type. `take` gives (stage, function, source) of a producer. -/
structure Sequence where
  fold : Name
  take : Expr → Option (Stage × Expr × Expr)
  law : Stage → Name

/-- `e` without its last two arguments, if they say "from 0 to the end of `a`", the argument before them. -/
def whole? (e : Expr) : Option Expr := do
  let .app (.app e' start) stop := e | none
  guard (start.nat? == some 0 || start.rawNatLit? == some 0)
  guard (stop.isAppOfArity ``Array.size 2 && stop.appArg! == e'.appArg!)
  return e'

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

/-- The producer behind `e`: below `mdata`, and in the body of a helper function of the program that is not recursive. -/
def producer? (own : Name → Bool) (s : Sequence) (e : Expr) (fuel : Nat := 8) : MetaM (Option (Stage × Expr × Expr)) := do
  let e := e.consumeMData.headBeta
  if let some r := s.take e then return some r
  let .const c us := e.getAppFn | return none
  let fuel + 1 := fuel | return none
  unless own c do return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  if d.safety != .safe || (← isRecursiveDefinition c) then return none
  producer? own s ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs) fuel

/-- The step of the joined loop. A mapped element gets a `let`, so it is computed once also if `op` reads it twice. -/
def join (stage : Stage) (g op elem acc : Expr) : MetaM Expr :=
  withLocalDeclD `acc acc fun r => withLocalDeclD `x elem fun x => do
    let gx := (mkApp g x).headBeta
    let body ← match stage with
      | .map => withLetDecl `y (← inferType gx) gx fun y => do mkLetFVars #[y] (mkApp2 op r y).headBeta
      | .filter => mkAppOptM ``ite #[none, ← mkEq gx (mkConst ``true), none, (mkApp2 op r x).headBeta, r]
      | .filterMap =>
        let .app _ b ← whnfR (← inferType gx) | throwError "not an option"
        let some := ← withLocalDeclD `y b fun y => do mkLambdaFVars #[y] (mkApp2 op r y).headBeta
        mkAppM ``Option.elim #[gx, r, some]
    mkLambdaFVars #[r, x] body

structure Hit where
  stages : List Stage
  new : Expr
  proof : Expr

/-- Join all producers that the fold `e` reads. -/
def fuse? (own : Name → Bool) (e : Expr) : MetaM (Option Hit) := do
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
    let some (stage, g, a) ← producer? own s src | break
    let next ← join stage g op (← inferType a).appArg! acc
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
  return some { stages, new := ← whole op src, proof }

/-- How often the variable `x` is read. The end `x.size` of a fold over all of `x` does not count: it goes with the fold. -/
def reads (x : FVarId) : Expr → Nat
  | .fvar y => if x == y then 1 else 0
  | .app f a => reads x f + if (whole? (.app f a)).isSome then 0 else reads x a
  -- below a binder a value could be computed many times
  | .lam _ t b _ | .forallE _ t b _ => 2 * (reads x t + reads x b)
  | .letE _ t v b _ => reads x t + reads x v + reads x b
  | .mdata _ b | .proj _ _ b => reads x b
  | _ => 0

/-- How deep `let`s are followed. -/
def depth : Nat := 200

/-- Put the value of a `let` in its place if it is a producer that is read once. -/
def inlineProducers (own : Name → Bool) (e : Expr) (fuel : Nat := depth) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  match e with
  | .mdata _ b => inlineProducers own b fuel
  | .letE n t v b nondep =>
    let v ← inlineProducers own v fuel
    let made ← sequences.anyM fun s => return (← producer? own s v).isSome
    withLetDecl n t v (nondep := nondep) fun x => do
      let b' := b.instantiate1 x
      if made && reads x.fvarId! b' == 1 then inlineProducers own (b.instantiate1 v) fuel
      else mkLetFVars #[x] (← inlineProducers own b' fuel) (usedLetOnly := false) (generalizeNondepLet := false)
  | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← inlineProducers own b fuel)
  | _ => return e

mutual

/-- Join the folds in `e`, which are added to `found`, and prove `e = new`. -/
def joinIn (own : Name → Bool) (found : IO.Ref (List (List Stage))) (e : Expr) (fuel : Nat := depth) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars then return .continue
    if e.isLet then
      let some (new, proof) ← (withNewMCtxDepth (withConfig (fun _ => {}) (observing? (joinLet own found e fuel))) : MetaM _) | return .continue
      return .done { expr := new, proof? := some proof }
    match ← (withNewMCtxDepth (withConfig (fun _ => {}) (fuse? own e)) : MetaM _) with
    | none => return .continue
    | some h =>
      found.modify (h.stages :: ·)
      -- on into the elements, which can have folds of their own
      return .visit { expr := h.new, proof? := some h.proof }
  -- the simplifier only visits the subterms and assembles the congruence proof
  let ctx ← Simp.mkContext {
    zeta := false, zetaUnused := false, zetaHave := false, beta := false, eta := false, proj := false, iota := false
    dsimp := false, implicitDefEqProofs := false, letToHave := false }
  let (r, _) ← Simp.main e ctx (methods := { pre, post := fun _ => return .continue, discharge? := fun _ => return none })
  return (r.expr, ← r.getProof)

/-- The same in both parts of a `let`, which the simplifier leaves alone. -/
def joinLet (own : Name → Bool) (found : IO.Ref (List (List Stage))) (e : Expr) (fuel : Nat) : MetaM (Expr × Expr) := do
  let fuel + 1 := fuel | return (e, ← mkEqRefl e)
  let .letE n t v b nondep := e | joinIn own found e fuel
  let (v', pv) ← joinIn own found v fuel
  -- the rest does not see the value, or the joined value would have to be put into its types
  let (b', pb) ← withLocalDeclD n t fun x => do
    let (b', pb) ← joinIn own found (b.instantiate1 x) fuel
    return (← mkLambdaFVars #[x] b', ← mkLambdaFVars #[x] pb)
  let new := .letE n t v' b'.bindingBody! nondep
  let first ← mkCongrArg (.lam n t b .default) pv
  return (new, ← mkExpectedTypeHint (← mkEqTrans first (pb.beta #[v'])) (← mkEq e new))

end

/-- Join every fold in `body`: the stages of each, the new body and a proof of `body = new body`. -/
def rewrite? (own : Name → Bool) (body : Expr) : MetaM (Option (List (List Stage) × Expr × Expr)) := do
  let found ← IO.mkRef []
  let (new, proof) ← joinIn own found (← inlineProducers own body)
  let hits ← found.get
  if hits.isEmpty then return none
  return some (hits.reverse, new, ← mkExpectedTypeHint proof (← mkEq body new))

end LeanNative.Driver.FoldFusion
