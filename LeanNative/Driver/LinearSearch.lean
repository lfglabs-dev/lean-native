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
Without one the loop stays. Nothing here is trusted for the equation, but `short` is for the work: `Silent` does not count what the search does. -/

namespace LeanNative.Driver.LinearSearch
open Lean Meta FoldFusion

def laws : String := carried% [SearchLaws.first, SearchLaws.firstNot]

/-- Give the laws to the program, with `skip` as a part of its caller and `far` as a function that Lean copies for each test, as `Carried.define` does for its loops. -/
def addLaws : MetaM Unit := do
  let skip := Carried.here ``SearchLaws.skip
  if (← getEnv).contains skip then return
  Carried.add laws
  let far := Carried.here ``SearchLaws.far
  Attribute.add far `specialize (← `(attr| specialize))
  compileDecls #[far]
  setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) skip .inline))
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

/-- What `act` gives, or `none` if it fails or takes more than about a tenth of a second: most functions have no search. -/
def orNone {α : Type} (act : MetaM (Option α)) : MetaM (Option α) := do
  let (core, types) := (← getThe Core.State, ← getThe Meta.State)
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 5000 * 1000 }) act)
    fun _ => do set core; set types; return none

/-- The facts that say something about the position `i` and a variable of `e`. -/
def about (i e : Expr) (known : Array Expr) : MetaM (Array Expr) :=
  known.filterMapM fun h => do
    let h ← near i h
    let type ← instantiateMVars (← inferType h)
    return if type.containsFVar i.fvarId! && type.hasAnyFVar fun x => x != i.fvarId! && e.containsFVar x then some h else none

/-- A proof of `goal`, that a test stays true at the next position, from the facts. -/
def prove? (goal : Expr) (known : Array Expr) : MetaM (Option Expr) := orNone (some <$> go)
where go : MetaM Expr := do
  forallBoundedTelescope goal (some 3) fun xs goal => do
    let #[i, _, _] := xs | throwError "another goal"
    let known ← about i goal known
    let m ← mkFreshExprSyntheticOpaqueMVar goal.headBeta
    let mut goal' := m.mvarId!
    for h in known ++ xs[1:] do
      let type ← Core.betaReduce (← instantiateMVars (← inferType h))
      goal' := (← (← goal'.assert `known type h).intro1).2
    let (left, _) ← Elab.runTactic goal' (← `(tactic| grind))
    unless left.isEmpty do throwError "open"
    mkLambdaFVars xs (← instantiateMVars m)

/-- Is `e` an instance of the library, for a type and a literal? One of the program, or one written at its place, could take work. -/
def fromLibrary (env : Environment) (depth : Nat) (e : Expr) : Bool := Id.run do
  let depth + 1 := depth | return false
  return e.getAppFn.constName?.any (fun c => Silent.toolchain env c && isInstanceCore env c) &&
    e.getAppArgs.all fun a => a.isRawNatLit || a.isConst && !(a.constName?.any fun c => (env.find? c).any (!·.type.isSort)) || fromLibrary env depth a

/-- Can `e` be computed again at each test, for no more than the loop paid for a variable? -/
def cheap (env : Environment) : Expr → Bool
  | .fvar _ | .lit _ | .const .. | .sort _ => true
  | .mdata _ e | .proj _ _ e => cheap env e
  | e => e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit && fromLibrary env 4 e.appArg!

/-- `act` with a `let` for each argument of the call `e` that takes work: the loop got its value, and so must the test. -/
def withValues (e : Expr) (act : Expr → MetaM (Option (Expr × Expr))) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let rec go (todo : List Expr) (lets args : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let a :: todo := todo | do
      let some (new, proof) ← act (mkAppN e.getAppFn args) | return none
      let new ← mkLetFVars lets new (usedLetOnly := false)
      return some (new, ← mkExpectedTypeHint (← mkLetFVars lets proof (usedLetOnly := false)) (← mkEq e new))
    let field := (a.getAppFn.constName?.bind env.getProjectionFnInfo?).any fun i => !i.fromClass && a.getAppNumArgs == i.numParams + 1 && cheap env a.appArg!
    let type ← inferType a
    if cheap env a || field || (← isProp type) || (← isType a) then go todo lets (args.push a)
    else withLetDecl `arg type a fun x => go todo (lets.push x) (args.push x)
  go e.getAppArgs.toList #[] #[]

/-- The order of two numbers without a fixed width. It makes no new number, and it takes long only for two big ones that begin the same. -/
def order : List Name := [``Nat.decLt, ``Nat.decLe, ``Int.decLt, ``Int.decLe]

/-- Does `e`, the test, the bound or the start of the loop, take a few steps of a fixed size? `skip` tests elements behind the first hit, which the
loop never reached. If it had a loop of its own, or made a new number from a big one, one of them could take longer than the whole old loop.
Lean compiles it alone to show what it calls, with the variables `lets` as arguments: their values are computed once. A name says nothing: a
function of the program can be called `UInt64.f`. With `compares`, one comparison `order` may be among the steps. -/
def short (f : Name) (lets : List FVarId) (e : Expr) (compares := false) : MetaM Bool := do
  if let x :: lets := lets then
    return ← withLocalDeclD `arg (← x.getType) fun y => short f lets (e.replaceFVar (.fvar x) y) compares
  let (core, types) := (← getThe Core.State, ← getThe Meta.State)
  let name ← Carried.fresh (f ++ `_test)
  let _ ← Carried.alone name e
  let calls (n : Name) := (Silent.callsOf n).run' { root := n, choose := max, byName := true }
  let ofTest ← calls name
  -- A constant that Lean made of a part without variables is computed when it is read first, which the loop perhaps never did: it has to be as
  -- short. One of the source without functions is there from the start of the program.
  let made ← (← (Silent.once name).run ({}, [])).2.2.filterM fun c => return !(core.env.contains c && (← Silent.isValue c))
  let ofMade ← made.mapM fun c => return (core.env.contains c, ← calls c)
  set core; set types
  let env ← getEnv
  let compared := ofTest.fold (init := 0) fun k n times => match n with | .function n => if order.contains n then k + times else k | _ => k
  let fixed (k : Silent.Key) := match k with
    | .small => true
    | .function n => Silent.small env n && Silent.isFixed n
    | _ => false
  return compared ≤ (if compares then 1 else 0) && ofMade.all (fun (old, calls) => !old && calls.toList.all (fixed ·.1)) &&
    ofTest.toList.all fun (k, _) => fixed k || (match k with | .function n => order.contains n | _ => false)

/-- Is the test `P`, which `dec` decides, one comparison of a `Nat` or `Int` with a value that stays the same for all `i`? The comparison has to be
the library's: an order of the program can compare anything. And neither side may compare, so that it is the one that `short` finds in the code. -/
def withFixed (f : Name) (lets : List FVarId) (i h P dec : Expr) : MetaM Bool := do
  let some (a, b, strict) := (match P.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) => some (a, b, true)
    | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) => some (a, b, false)
    | _ => none) | return false
  let fixed (e : Expr) := !e.containsFVar i.fvarId! && !e.containsFVar h.fvarId!
  unless fixed a || fixed b do return false
  let law ← match (← whnfR (← inferType a)).constName? with
    | some ``Nat => pure (if strict then ``Nat.decLt else ``Nat.decLe)
    | some ``Int => pure (if strict then ``Int.decLt else ``Int.decLe)
    | _ => return false
  return (← withReducibleAndInstances <| isDefEq dec (mkApp2 (mkConst law) a b)) && (← short f lets a) && (← short f lets b)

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
        -- first what is quick to see: without a fact about the data there is no proof, but for a test of the position itself
        let ofPosition := (P.getAppFnArgs.2.extract 2 4).contains i
        if !ofPosition && (← about i (← zetaDeltaFVars P lets) known).isEmpty then return some (.inl "nothing says that the test stays true along the data")
        unless (← short f lets.toList (mkApp2 (mkConst ``Decidable.decide) P dec) (compares := ← withFixed f lets.toList i h P dec)) && (← short f lets.toList n) &&
            (← short f lets.toList args[k]!) do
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
  -- what a proof needs of the program, and Lean's compiler with it, stays only if there is one
  let before ← getEnv
  let found ← orNone (α := Expr × Expr) do
    let some unfold ← getUnfoldEqnFor? g (nonRec := false) | return none
    let known := (← (← getLCtx).getFVars.mapM (facts ·)).flatten
    let some (new, proof) ← withValues e (start? f log known unfold) | return none
    let _ ← ofExceptKernelException (Kernel.check (← getEnv) (← getLCtx) (← instantiateMVars proof))
    return some (new, proof)
  let some (new, proof) := found | setEnv before; return none
  return some { rule := "linear-search", parts := [toString g], new, proof }

/-- The body of the function `f` with such a start for each such loop. -/
def rewrite (f : Name) (body : Expr) : MetaM Result := do
  everywhere (skip? f) (← IO.mkRef 0) body body

end LeanNative.Driver.LinearSearch
