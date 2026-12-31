import LeanNative.Driver.FoldFusion
import LeanNative.Driver.SearchLaws
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # A start near the first hit, for a loop that looks for it in sorted data

`def firstGE a q i := if h : i < a.size then if a[i] ≥ q then i else firstGE a q (i + 1) else a.size` reads one element after the
other. If the caller has a proof that `a` is sorted, the test stays true once it is true, and `SearchLaws.skip` finds with a few tests an index
from which the loop gives the same: `firstGE a q i` becomes `firstGE a q (skip a.size (fun i _ => a[i] ≥ q) i)`. The rule knows such a
function by its equation, not by its name: one argument counts up to a bound, one test ends it, all other arguments stay. The proof that the
test stays true comes from `grind`, out of what the scope of the call says about `i` and `i + 1`: hypotheses, and proofs in structures.
Without one the loop stays. Nothing here is trusted for the equation. -/

namespace LeanNative.Driver.LinearSearch
open Lean Meta FoldFusion

def laws : String := carried% [SearchLaws.first, SearchLaws.firstNot]

/-- Give the laws to the program, with `skip` as a function that Lean copies for each test, as `Carried.define` does for its loops. -/
def addLaws : MetaM Unit := do
  let skip := Carried.here ``SearchLaws.skip
  if (← getEnv).contains skip then return
  Carried.add laws
  Attribute.add skip `specialize (← `(attr| specialize))
  compileDecls #[skip]

/-- Is `g` a function of the program that calls itself? -/
def candidate (env : Environment) (g : Name) : Bool := (env.getModuleIdxFor? g).isNone && env.contains (Compiler.mkUnsafeRecName g)

/-- What the scope knows: hypotheses, and the proofs in structures that it has. -/
def facts (e : Expr) (depth : Nat := 3) : MetaM (Array Expr) := do
  let type ← instantiateMVars (← inferType e)
  if ← isProp type then return #[e]
  let depth + 1 := depth | return #[]
  let .const s _ := (← whnf type).getAppFn | return #[]
  let some info := getStructureInfo? (← getEnv) s | return #[]
  if isClass (← getEnv) s then return #[]
  let mut all := #[]
  for f in info.fieldNames do
    if let some x ← observing? (mkProjection e f) then all := all ++ (← facts x depth)
  return all

/-- What a fact about all positions, or about all pairs of them, says of `i` and `i + 1`. -/
def near (i : Expr) (h : Expr) : MetaM Expr := do
  let h ← match (← instantiateMVars (← inferType h)).getAppFnArgs with
    | (``List.Pairwise, #[α, r, l]) => do mkAppM ``Iff.mp #[← mkAppOptM ``List.pairwise_iff_getElem #[α, r, l], h]
    | _ => pure h
  let rec go (h : Expr) (at' : List Expr) (fuel : Nat) : MetaM Expr := do
    let fuel + 1 := fuel | return h
    let .forallE _ d _ _ ← whnfR (← inferType h) | return h
    if (← whnfR d).isConstOf ``Nat then
      let x :: rest := at' | return h
      go (mkApp h x) rest fuel
    else if ← isProp d then withLocalDeclD `side d fun x => do mkLambdaFVars #[x] (← go (mkApp h x) at' fuel)
    else return h
  go h [i, ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]] 8

/-- A proof of `goal`, that a test stays true at the next position, from the facts. -/
def prove? (goal : Expr) (known : Array Expr) : MetaM (Option Expr) := observing? go
where go : MetaM Expr := do
  forallBoundedTelescope goal (some 3) fun xs goal => do
    let #[i, _, _] := xs | throwError "another goal"
    let known ← known.filterMapM fun h => do
      let h ← near i h
      return if (← inferType h).containsFVar i.fvarId! then some h else none
    let m ← mkFreshExprSyntheticOpaqueMVar goal.headBeta
    let mut goal' := m.mvarId!
    for h in known ++ xs[1:] do
      let type ← Core.betaReduce (← instantiateMVars (← inferType h))
      goal' := (← (← goal'.assert `known type h).intro1).2
    let (left, _) ← Elab.runTactic goal' (← `(tactic| grind))
    unless left.isEmpty do throwError "open"
    mkLambdaFVars xs (← instantiateMVars m)

/-- Can `e` be computed again at each test, for no more than the loop paid for a variable? -/
def cheap : Expr → Bool
  | .fvar _ | .lit _ | .const .. | .sort _ => true
  | .mdata _ e | .proj _ _ e => cheap e
  | e => e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit

/-- `act` with a `let` for each argument of the call `e` that takes work: the loop got its value, and so must the test. -/
def withValues (e : Expr) (act : Expr → MetaM (Option (Expr × Expr))) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let rec go (todo : List Expr) (lets args : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let a :: todo := todo | do
      let some (new, proof) ← act (mkAppN e.getAppFn args) | return none
      let new ← mkLetFVars lets new (usedLetOnly := false)
      return some (new, ← mkExpectedTypeHint (← mkLetFVars lets proof (usedLetOnly := false)) (← mkEq e new))
    let field := (a.getAppFn.constName?.bind env.getProjectionFnInfo?).any fun i => !i.fromClass && a.getAppNumArgs == i.numParams + 1 && cheap a.appArg!
    let type ← inferType a
    if cheap a || field || (← isProp type) || (← isType a) then go todo lets (args.push a)
    else withLetDecl `arg type a fun x => go todo (lets.push x) (args.push x)
  go e.getAppArgs.toList #[] #[]

/-- Steps on a number that take no longer than reading it, however big it is. A product or a quotient could. -/
def linear : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.beq, ``Nat.ble, ``Nat.add, ``Nat.sub, ``Nat.pred, ``Nat.succ,
  ``Int.decEq, ``Int.instDecidableEq, ``Int.decLt, ``Int.decLe, ``Int.add, ``Int.sub, ``Int.neg, ``Int.ofNat]

/-- Does `e`, the test or the bound of the loop, take a few steps of the library for each element? `skip` tests elements behind the first hit, which the loop never
reached. If it had a loop of its own, one of them could take longer than the whole old loop. Lean compiles it alone to show what it calls,
with the variables `lets` as arguments: their values are computed once. -/
def short (f : Name) (lets : List FVarId) (e : Expr) : MetaM Bool := do
  if let x :: lets := lets then
    return ← withLocalDeclD `arg (← x.getType) fun y => short f lets (e.replaceFVar (.fvar x) y)
  let (core, types) := (← getThe Core.State, ← getThe Meta.State)
  let name ← Carried.fresh (f ++ `_test)
  let _ ← Carried.alone name e
  let calls ← (Silent.callsOf name).run' { root := name, choose := max, byName := true }
  set core; set types
  return calls.toList.all fun (k, _) => match k with | .small => true | .function n => Silent.isFixed n || linear.contains n | _ => false

/-- `e` as a function of its own, with the variables `lets` as arguments. -/
def apart (f : Name) (lets : List FVarId) (e : Expr) : MetaM Expr := do
  let x :: lets := lets | Carried.alone (← Carried.fresh (f ++ `_skip)) e
  withLocalDeclD `arg (← x.getType) fun y => return (← apart f lets (e.replaceFVar (.fvar x) y)).replaceFVar y (.fvar x)

/-- The loop `e`, a call of the function `g` with the equation `unfold`, with another start, and the proof. -/
def start? (f : Name) (log : IO.Ref Log) (known : Array Expr) (unfold : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const g us := e.getAppFn | return none
  let args := e.getAppArgs
  let lets ← (args.filter (·.isFVar)).map (·.fvarId!) |>.filterM (·.isLetVar)
  for k in [0:args.size] do
    unless (← whnfR (← inferType args[k]!)).isConstOf ``Nat do continue
    let r : Option (String ⊕ Expr) ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      let at' (i : Expr) := mkAppN e.getAppFn (args.set! k i)
      let equation := mkAppN (.const unfold us) (args.set! k i)
      let some (_, _, body) := (← instantiateMVars (← inferType equation)).eq? | return none
      let #[β, c, cd, yes, no] := body.consumeMData.getAppArgs | return none
      let (yes, no) ← match body.consumeMData.getAppFn.constName? with
        | some ``dite => pure (yes, no)
        | some ``ite => pure (.lam `h c yes .default, .lam `h (mkNot c) no .default)
        | _ => return none
      let some (l, n) := (match c.getAppFnArgs with | (``LT.lt, #[_, _, l, n]) => some (l, n) | (``GT.gt, #[_, _, n, l]) => some (l, n) | _ => none) | return none
      unless l == i && !n.containsFVar i.fvarId! do return none
      unless ← isDefEq cd (← mkAppOptM ``Nat.decLt #[i, n]) do return none
      withLocalDeclD `h c fun h => do
        let inner := (yes.beta #[h]).headBeta.consumeMData
        let some none' ← lambdaTelescope no fun xs b => return if xs.any (b.containsFVar ·.fvarId!) then none else some b | return none
        let (``ite, #[_, P, dec, a, b]) := inner.getAppFnArgs | return none
        let next := at' (← mkAppM ``HAdd.hAdd #[i, mkNatLit 1])
        let (law, hit) ← if ← isDefEq b next then pure (Carried.here ``SearchLaws.first, a) else if ← isDefEq a next then pure (Carried.here ``SearchLaws.firstNot, b) else return none
        unless (← short f lets.toList (mkApp2 (mkConst ``Decidable.decide) P dec)) && (← short f lets.toList n) do
          return some (.inl "the test could take longer for an element that the loop does not reach")
        let fn ← mkLambdaFVars #[i] (at' i)
        let ih (x : Expr) := mkLambdaFVars #[i, h] x
        let (P, dec, hit) := (← ih P, ← ih dec, ← ih hit)
        addLaws
        let start ← mkAppOptM law #[β, fn, n, P, dec, hit, ← mkLambdaFVars #[i] none']
        let .forallE _ eq _ _ ← whnfR (← inferType start) | return none
        let start := mkApp start (← mkExpectedTypeHint (← mkLambdaFVars #[i] equation) eq)
        let .forallE _ stays _ _ ← whnfR (← inferType start) | return none
        let some still ← prove? (← zetaDeltaFVars stays lets) known | return some (Sum.inl "nothing says that the test stays true along the data")
        return some (.inr (mkApp start still))
    match r with
    | none => continue
    | some (.inl why) => do
      log.modify fun l => { l with left := s!"{g}: {why}" :: l.left }
      return none
    | some (.inr law) =>
      let proof := mkApp law args[k]!
      let some (_, _, new) := (← inferType proof).eq? | return none
      -- the start is a function of its own, which holds the bound and the test only (`Silent.isSkip`)
      let start ← apart f lets.toList (← Core.betaReduce new.headBeta.getAppArgs[k]!)
      return some (mkAppN e.getAppFn (args.set! k start), proof)
  return none

/-- A start near the first hit for the loop `e`. -/
def skip? (f : Name) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  let .const g _ := e.getAppFn | return none
  -- the new call is looked at again
  if !candidate (← getEnv) g || e.getAppArgs.any (·.getAppFn.constName?.any Silent.isSkip) then return none
  let some unfold ← getUnfoldEqnFor? g (nonRec := false) | return none
  let known := (← (← getLCtx).getFVars.mapM (facts ·)).flatten
  let some (new, proof) ← withValues e (start? f log known unfold) | return none
  return some { rule := "linear-search", parts := [toString g], new, proof }

/-- The body of the function `f` with such a start for each such loop. -/
def rewrite (f : Name) (body : Expr) : MetaM Result := do
  everywhere (skip? f) (← IO.mkRef 0) body body

end LeanNative.Driver.LinearSearch
