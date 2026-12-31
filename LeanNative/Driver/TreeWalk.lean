import LeanNative.Driver.FoldFusion
import LeanNative.Driver.WalkLaws
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # One walk over a tree instead of one per round

`n.fold (fun _ _ t => pass t) t`, where `pass` goes through all of the tree `t` and gives back a tree of the same form, builds `n`
trees. The same result comes from one walk that does the work of all `n` rounds at each node. `pass` may change the data of a node, and
move its subterms to other places, as a mirror does.

This module reads what `pass` does from its definition, defines the new walk, and proves by induction over the tree that both are
equal; `WalkLaws` has the part of the proof that is the same for all types. It works for any inductive type of the program that is not
nested or mutual, and asks nothing of the work on the data. As in `FoldFusion` nothing here is trusted for the equation. -/

namespace LeanNative.Driver.TreeWalk
open Lean Meta FoldFusion

def laws : String := carried% [WalkLaws.walk, WalkLaws.stay, WalkLaws.guarded, WalkLaws.repeated, WalkLaws.list, WalkLaws.array]

/-- The functions that a walk adds to those of the program. -/
def added : List Name := [``Nat.fold, ``ite, ``instDecidableEqNat]

/-- Up to this number of rounds the places of the subterms after all rounds are computed here. -/
def most : Nat := 256

/-- `F` repeated: the function, the number of rounds, the start, and the law that makes a `Nat.fold` of it. -/
def rounds? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Option Name)) := do
  let element (step : Expr) (n t : Expr) (law : Name) := do
    let .lam a α (.lam _ _ body _) j := step | return none
    if body.hasLooseBVar 0 then return none
    return some (Expr.lam a α (body.lowerLooseBVars 1 1) j, n, t, some law)
  match e.getAppFnArgs, (whole? e).map (·.getAppArgs) with
  | (``Nat.fold, #[_, n, step, t]), _ => withLocalDeclD `i (mkConst ``Nat) fun i => do
    let f := (mkApp step i).headBeta
    let .lam _ _ g _ := f | return none
    if g.hasLooseBVar 0 || g.containsFVar i.fvarId! then return none
    return some (g.lowerLooseBVars 1 1, n, t, none)
  | (``Nat.repeat, #[_, f, n, t]), _ => return some (f, n, t, some (Carried.here ``WalkLaws.repeated))
  | (``List.foldl, #[_, _, step, t, r]), _ => if r.isAppOfArity ``List.range 1 then element step r.appArg! t (Carried.here ``WalkLaws.list) else return none
  | (``Array.foldl, _), some #[_, _, step, t, r] => if r.isAppOfArity ``Array.range 1 then element step r.appArg! t (Carried.here ``WalkLaws.array) else return none
  | _, _ => return none

/-- `n.fold (fun _ _ x => f x) x`, with `f` a function of one argument. -/
def repeated (f n x : Expr) : MetaM Expr := do
  let α ← inferType x
  let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[i, n]) fun h => withLocalDeclD `x α fun x => do mkLambdaFVars #[i, h, x] (mkApp f x).headBeta
  return mkAppN (.const ``Nat.fold [← getDecLevel α]) #[α, n, step, x]

/-- The type of the tree. -/
structure Shape where
  type : Expr
  info : InductiveVal
  levels : List Level
  params : Array Expr

def shape? (type : Expr) : MetaM (Option Shape) := do
  let type ← whnf type
  let .const n levels := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.isUnsafe || !info.isRec || info.numIndices != 0 || info.numNested != 0 || info.all.length != 1 then return none
  return some { type, info, levels, params := type.getAppArgs }

def Shape.ctor (s : Shape) (c : Name) : Expr := mkAppN (.const c s.levels) s.params

/-- For `act`: the fields of the constructor `c`, and which of them are subterms. -/
def Shape.withFields {α : Type} [Inhabited α] (s : Shape) (c : Name) (act : Array Expr → Array Bool → MetaM α) : MetaM α := do
  forallTelescope (← inferType (s.ctor c)) fun ys _ => do act ys (← ys.mapM fun y => return (← whnf (← inferType y)) == s.type)

/-- What `pass` does with the fields of a constructor. -/
inductive Slot where
  /-- the subterm from this place, changed by `pass` -/
  | sub (place : Nat)
  /-- data, changed by this function -/
  | data (change : Expr)
  | same
  deriving Inhabited

/-- `act` for the first `let`s of `e` and what is behind them. -/
def underLets {α : Type} (act : Array Expr → Expr → MetaM α) (e : Expr) (lets : Array Expr := #[]) (fuel : Nat := 64) : MetaM α := do
  match fuel, (← withConfig ({ · with zeta := false }) (whnfCore e)).consumeMData with
  | fuel + 1, .letE n t v b _ => withLetDecl n t v fun x => underLets act (b.instantiate1 x) (lets.push x) fuel
  | _, e => act lets e

/-- What `fn` does with the constructor `c`. `none`: not known, but `c` has no subterms, so all rounds can be done there. -/
def slots? (s : Shape) (fn : Expr) (c : Name) : MetaM (Except String (Option (Array Slot))) := do
  s.withFields c fun ys isSub => do
    let unknown (why : String) : Except String (Option (Array Slot)) := if isSub.any id then .error why else .ok none
    let some rhs ← unfoldDefinition? (mkApp fn (mkAppN (s.ctor c) ys)) | return .error "its definition is not by the structure of its argument"
    rhs |> underLets fun lets rhs => do
    unless rhs.getAppFn.isConstOf c && rhs.getAppNumArgs == s.params.size + ys.size do
      return unknown s!"it does not keep the constructor {c}"
    let mut slots := #[]
    let mut places := #[]
    for z in rhs.getAppArgs.extract s.params.size rhs.getAppNumArgs, y in ys, sub in isSub do
      let bare := (← inlined lets z).consumeMData
      if sub then
        let some place := (if bare.isApp && bare.appFn! == fn then ys.idxOf? bare.appArg! else none)
          | return unknown s!"it does not call itself on each subterm of {c}"
        if places.contains place then return unknown s!"it does not call itself on each subterm of {c}"
        places := places.push place
        slots := slots.push (.sub place)
      else if bare == y then slots := slots.push .same
      else
        let change ← mkLambdaFVars #[y] (← mkLetFVars lets z)
        if ys.any (change.containsFVar ·.fvarId!) then return unknown s!"the data of {c} depend on each other"
        slots := slots.push (.data change)
    return .ok (some slots)

/-- `T.rec` with the value for each constructor given by `minor`, from the fields and the induction hypotheses. -/
def byRec (s : Shape) (motive : Expr) (minor : Name → Array Expr → Array (Option Expr) → MetaM Expr) : MetaM Expr := do
  let mut r := mkApp (mkAppN (.const (mkRecName s.info.name) (.zero :: s.levels)) s.params) motive
  for c in s.info.ctors do
    let .forallE _ type _ _ ← whnfCore (← inferType r) | throwError "unexpected recursor"
    let count := (← getConstInfoCtor c).numFields
    let m ← forallTelescope type fun xs _ => do
      let ys := xs.extract 0 count
      let mut hyps := #[]
      let mut next := count
      for y in ys do
        if (← whnf (← inferType y)) == s.type then hyps := hyps.push (some xs[next]!); next := next + 1
        else hyps := hyps.push none
      mkLambdaFVars xs (← minor c ys hyps)
    r := mkApp r m
  return r

/-- `fun i : Fin k => xs[i]`, for `k` values of type `α`. -/
def choose (α : Expr) (xs : Array Expr) : MetaM Expr := withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit xs.size)) fun i => do
  let some first := xs[0]? | mkLambdaFVars #[i] (mkApp2 (.const ``Fin.elim0 [← getLevel α]) α i)
  mkLambdaFVars #[i] (← mkAppM ``List.getD #[← mkListLit α xs.toList, ← mkAppM ``Fin.val #[i], first])

def place (k i : Nat) : MetaM Expr := do
  mkAppM ``Fin.mk #[mkNatLit i, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit k])]

/-- The place that a subterm comes from after `n` rounds. -/
def source (to : Array Nat) (n i : Nat) : Nat := n.fold (fun _ _ i => to[i]!) i

/-- What `n` rounds make of the constructor `c` with the fields `ys`: for each field the subterm that all rounds change, or the new
data. And the proof. -/
def allRounds (s : Shape) (fn n : Expr) (c : Name) (slots : Array Slot) (ys : Array Expr) : MetaM (Array (Nat ⊕ Expr) × Expr) := do
  let subs := (Array.range ys.size).filter fun i => slots[i]! matches .sub _
  let datas := (Array.range ys.size).filter fun i => !(slots[i]! matches .sub _)
  let to := subs.map fun i => match slots[i]! with | .sub j => subs.idxOf j | _ => 0
  let fixed := to == Array.range to.size
  let k := subs.size
  let index := mkApp (mkConst ``Fin) (mkNatLit k)
  -- the data as one value: a nested pair
  let types ← datas.mapM fun i => inferType ys[i]!
  let unit := mkConst ``Unit
  let dataType ← types.foldrM (init := unit) fun a b => mkAppM ``Prod #[a, b]
  let pack (xs : Array Expr) : MetaM Expr := xs.foldrM (init := mkConst ``Unit.unit) fun a b => mkAppM ``Prod.mk #[a, b]
  let parts (x : Expr) : MetaM (Array Expr) := do
    let mut x := x
    let mut out := #[]
    for _ in datas do
      out := out.push (← mkAppM ``Prod.fst #[x])
      x ← mkAppM ``Prod.snd #[x]
    return out
  let change (m : Option Expr) (i : Nat) (x : Expr) : MetaM Expr := match slots[i]!, m with
    | .data f, none => return (mkApp f x).headBeta
    | .data f, some m => repeated f m x
    | _, _ => return x
  let make ← withLocalDeclD `ts (← mkArrow index s.type) fun ts => withLocalDeclD `x dataType fun x => do
    let ps ← parts x
    let args ← (Array.range ys.size).mapM fun i => do
      if let some j := subs.idxOf? i then return mkApp ts (← place k j) else return ps[datas.idxOf i]!
    mkLambdaFVars #[ts, x] (mkAppN (s.ctor c) args)
  let once ← withLocalDeclD `x dataType fun x => do
    mkLambdaFVars #[x] (← pack (← (datas.zip (← parts x)).mapM fun (i, p) => change none i p))
  let each ← withLocalDeclD `m (mkConst ``Nat) fun m => withLocalDeclD `x dataType fun x => do
    mkLambdaFVars #[m, x] (← pack (← (datas.zip (← parts x)).mapM fun (i, p) => change (some m) i p))
  let zero ← withLocalDeclD `x dataType fun x => do mkLambdaFVars #[x] (← mkEqRefl x)
  let succ ← withLocalDeclD `m (mkConst ``Nat) fun m => withLocalDeclD `x dataType fun x => do
    mkLambdaFVars #[m, x] (← mkEqRefl (mkApp once (mkApp2 each m x)).headBeta)
  let step ← withLocalDeclD `ts (← mkArrow index s.type) fun ts => withLocalDeclD `x dataType fun x => do
    mkLambdaFVars #[ts, x] (← mkEqRefl (mkApp fn (mkApp2 make ts x).headBeta))
  let ts ← choose s.type (subs.map (ys[·]!))
  let x ← pack (datas.map (ys[·]!))
  let law (name : Name) (places : List Expr) : MetaM Expr := do
    let us := [← getDecLevel s.type, ← getDecLevel dataType]
    let args := [s.type, dataType, mkNatLit k, fn, make] ++ places ++ [once, each, zero, succ, step, n, ts, x]
    return mkAppN (.const name us) args.toArray
  let (proof, from_) ← if fixed then pure (← law (Carried.here ``WalkLaws.stay) [], id) else do
    let some count := (← whnf n).rawNatLit? | throwError "the places of the subterms depend on the number of rounds"
    let places ← choose index (← to.mapM (place k))
    pure (← law (Carried.here ``WalkLaws.walk) [places], source to count)
  let fields ← (Array.range ys.size).mapM fun i => do
    if let some j := subs.idxOf? i then return .inl subs[from_ j]! else return .inr (← change (some n) i ys[i]!)
  let args ← fields.mapM fun | .inl j => repeated fn n ys[j]! | .inr e => pure e
  return (fields, ← mkExpectedTypeHint proof (← mkEq (← repeated fn n (mkAppN (s.ctor c) ys)) (mkAppN (s.ctor c) args)))

/-- Define the walk and prove `∀ params t, n.fold (fun _ _ t => fn t) t = walk params t`, with the variables of `n` and `fn` as
parameters. The walk and the theorem, applied to them. -/
def define (s : Shape) (fn n : Expr) (slots : Name → Option (Array Slot)) : MetaM (Expr × Expr) := do
  let vars ← (collectFVars (collectFVars {} fn) n).addDependencies
  let params := ((← getLCtx).sortFVarsByContextOrder vars.fvarIds).map mkFVar
  let base := fn.getAppFn.constName!
  let mut k := 1
  while (← getEnv).contains (.num (base ++ `_walk) k) do k := k + 1
  let name := Name.num (base ++ `_walk) k
  let walk := mkAppN (.const name []) params
  let old (c : Name) (ys : Array Expr) : MetaM Expr := repeated fn n (mkAppN (s.ctor c) ys)
  let arrow ← mkArrow s.type s.type
  let value ← withLocalDeclD `t s.type fun x => do
    let mut r := mkApp (mkAppN (.const (mkCasesOnName s.info.name) ((← getLevel s.type) :: s.levels)) s.params) (← mkLambdaFVars #[x] s.type)
    r := mkApp r x
    for c in s.info.ctors do
      r := mkApp r (← s.withFields c fun ys _ => do
        let some a := slots c | mkLambdaFVars ys (← old c ys)
        let (fields, _) ← allRounds s fn n c a ys
        mkLambdaFVars ys (mkAppN (s.ctor c) (fields.map fun | .inl j => mkApp walk ys[j]! | .inr e => e)))
    mkLambdaFVars (params.push x) r
  let d : Elab.PreDefinition := {
    ref := .missing, kind := .def, levelParams := [], modifiers := { attrs := #[{ name := `nospecialize }] }, declName := name, binders := .missing
    type := ← mkForallFVars params arrow, value, termination := .none }
  -- as for a definition in the source: Lean finds the recursion, compiles it, and the kernel checks it
  withLCtx {} {} <| Elab.Term.TermElabM.run' <| Elab.structuralRecursion ({}, {}) #[d] #[none]
  let motive ← withLocalDeclD `t s.type fun t => do mkLambdaFVars #[t] (← mkEq (← repeated fn n t) (mkApp walk t))
  let proof ← byRec s motive fun c ys hyps => do
    let goal ← mkEq (← old c ys) (mkApp walk (mkAppN (s.ctor c) ys))
    let some a := slots c | mkExpectedTypeHint (← mkEqRefl (← old c ys)) goal
    let (fields, first) ← allRounds s fn n c a ys
    let mut second ← mkEqRefl (s.ctor c)
    for f in fields do
      second ← mkCongr second (← match f with | .inl j => pure hyps[j]!.get! | .inr e => mkEqRefl e)
    mkExpectedTypeHint (← mkEqTrans first second) goal
  let thm := Name.num (base ++ `_walk_eq) k
  let type ← withLocalDeclD `t s.type fun t => do mkForallFVars (params.push t) (← mkEq (← repeated fn n t) (mkApp walk t))
  addDecl <| .thmDecl { name := thm, levelParams := [], type, value := ← instantiateMVars (← mkLambdaFVars params proof) }
  return (walk, mkAppN (.const thm []) params)

/-- Is `e` a number, by an instance of the library, or a constructor with such arguments? -/
def isKnown (env : Environment) (e : Expr) : Bool :=
  let library (i : Expr) := i.getAppFn.constName?.any fun c => (env.getModuleIdxFor? c).isSome
  match e with
  | .lit _ | .sort _ => true
  | .const c _ => (env.find? c).any fun i => i.isCtor || (i matches .inductInfo _)
  | .mdata _ e => isKnown env e
  | .app f a => f.isAppOfArity ``OfNat.ofNat 2 && f.appArg!.isRawNatLit && !e.hasFVar && !e.hasLooseBVars && library a || isKnown env f && isKnown env a
  | _ => false

/-- The first name of this kind that is free. -/
def fresh (base : Name) : MetaM Name := do
  let mut k := 1
  while (← getEnv).contains (.num base k) do k := k + 1
  return .num base k

/-- `value` with its free variables as parameters, as a function that Lean compiles alone; applied to them. -/
def alone (name : Name) (value : Expr) : MetaM Expr := do
  let vars ← (collectFVars {} value).addDependencies
  let params := ((← getLCtx).sortFVarsByContextOrder vars.fvarIds).map mkFVar
  let value ← instantiateMVars (← mkLambdaFVars params value)
  addDecl <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
  Carried.compileApart name
  return mkAppN (.const name []) params

/-- What a search for walks does with the loops that it finds. -/
inductive Mode where
  /-- put the walk in the place of the loop, and add the loop as a function to `loops` -/
  | walk (loops : IO.Ref (Array Expr))
  /-- make each loop that is one of `loops` a function of its own, a part of `f` -/
  | apart (f : Name) (loops : Array Expr)

/-- All rounds of `e` in one walk, if `e` is such a loop. -/
def walk? (mode : Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  -- a term without a variable is computed only once anyway
  unless e.hasFVar && !e.hasLevelParam do return none
  let some (f, n, t, law) ← rounds? e | return none
  let some s ← shape? (← inferType t) | return none
  let env ← getEnv
  -- by the structure of an argument
  let recursive (f : Expr) := (f.constName?.bind env.find?).bind (·.value?) |>.any (·.getUsedConstants.any fun | .str _ s => s == "brecOn" | _ => false)
  let fn? ← withLocalDeclD `t s.type fun x => do
    opened rules (fun b => b.isApp && b.appArg! == x && recursive b.getAppFn && !b.appFn!.containsFVar x.fvarId!) (lets := #[]) (e := (mkApp f x).headBeta) fun lets b => do
      let c := b.getAppFn.constName!
      return if lets.isEmpty && !Silent.toolchain env c then some b.appFn! else none
  let some fn := fn? | return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"{fn.getAppFn}: {why}" :: l.left }
    return none
  unless (← fn.getAppArgs.allM (isAtom ·)) do return ← refuse "an argument takes work that is done once per round"
  -- `@[specialize k]`: Lean puts the value of any such argument in its place, also of a number, which is a variable in the walk
  if (Compiler.getSpecializationArgs? env fn.getAppFn.constName!).any (!·.isEmpty) then return ← refuse "the source names arguments to specialize"
  let count := (← whnf n).rawNatLit?
  if count.any (· < 2) then return none
  -- the loop as a function of the tree, and of the number of rounds if this has to be computed
  let given := if isKnown env n then #[t] else #[n, t]
  let mut loop := e
  for a in given.reverse do loop := .lam `a (← inferType a) (← kabstract loop a) .default
  let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
  if let .apart f loops := mode then
    unless loops.contains whole do return none
    let new := mkAppN (← alone (← fresh (f ++ `_loop)) loop) given
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  -- What `pass` gets is a variable in the walk, too: Lean does not know it in `pass` either. Else a step could go away in the walk only and hide
  -- another one that it has more, or a constructor could fall apart into fields that share work. Only a function or an instance is put in its place, for the walk to
  -- call it directly; but how a constructor falls apart is what it is without this
  let args := fn.getAppArgs
  -- also two arguments that are the same are two variables, as in `pass`; but not one that is part of the type of another
  let types ← args.mapM inferType
  let copied := (Compiler.LCNF.getSpecEntryCore? env fn.getAppFn.constName!).elim #[] (·.paramsInfo)
  let kinds ← (args.zip types).zipIdx.mapM fun ((a, type), i) => do
    let ofType := a.isFVar && types.any (·.containsFVar a.fvarId!)
    if ofType && args.count a > 1 then throwError "an argument in a type is there twice"
    -- an instance is like a function: Lean can make a copy of `pass` for it, or not, also if it is a variable. What Lean noted for this parameter
    -- counts too: the type of the argument can be another name of the class
    let own := match copied[i]? with | none | some .other | some .fixedNeutral => false | _ => true
    let known := ofType || (← isTypeFormer a)
    return (known, !known && own, !known && (own || (← whnf type).isForall || (← isClass? type).isSome))
  -- which arguments are in their place: none, those that Lean makes a copy for, or all functions and instances, as in the installed walk
  let (none', byLean, inWalk) := (kinds.map fun _ => false, kinds.map (·.2.1), kinds.map (·.2.2))
  let places (kept : Array Bool) := (Array.range args.size).filter fun i => !kinds[i]!.1 && !kept[i]!
  let within {α : Type} [Inhabited α] (kept : Array Bool) (k : Array Expr → Expr → MetaM α) : MetaM α := do
    let places := places kept
    withLocalDeclsD (places.map fun i => (`g, fun _ => pure types[i]!)) fun gs => do
      let general := mkAppN fn.getAppFn ((Array.range args.size).map fun i => match places.idxOf? i with | some j => gs[j]! | none => args[i]!)
      unless ← isTypeCorrect general do throwError "the type of an argument depends on another one"
      k gs general
  let mut whole? := []
  for c in s.info.ctors do
    match ← within none' fun _ general => slots? s general c with
    | .error why => return ← refuse why
    | .ok a =>
      let moves := (a.getD #[]).zipIdx.any fun | (.sub j, i) => i != j | _ => false
      if moves && !count.any (· ≤ most) then return ← refuse "it moves subterms, and the number of rounds is not a small constant"
      if a.isNone then whole? := c :: whole?
  let slotsOf (general : Expr) : MetaM (Except String (Name → Option (Array Slot))) := do
    let mut all := []
    for c in s.info.ctors do
      unless whole?.contains c do
        match ← slots? s general c with
        | .error why => return .error why
        | .ok a => all := (c, a) :: all
    return .ok fun c => (all.lookup c).join
  if let some why ← rules.still? e then return ← refuse why
  unless (← getEnv).contains (Carried.here ``WalkLaws.array) do Carried.add laws
  -- the walk gets the number itself: what computes `n` would run at each node
  let rounds := count.elim n mkNatLit
  let first ← match law with
    | none => mkEqRefl e
    | some l => pure (mkAppN (.const l [← getDecLevel s.type]) #[s.type, f, n, t])
  -- a walk alone against the loop alone; and with functions and instances in their place, if Lean makes a copy of `pass` for them. Then the
  -- environment and the numbers of new variables are as before
  let (core, types) := (← getThe Core.State, ← getThe Meta.State)
  let compare (kept : Array Bool) : MetaM (Option String) := within kept fun _ general => do
    match ← slotsOf general with
    | .error why => return some why
    | .ok slots => withLocalDeclD `n (mkConst ``Nat) fun m => withLocalDeclD `t s.type fun x => do
      let m := if count.isSome then rounds else m
      let old ← alone (← fresh (fn.getAppFn.constName! ++ `_loop)) (← mkLambdaFVars #[x] (← repeated general m x))
      let (walk, _) ← define s general m slots
      Silent.longer? old.getAppFn.constName! walk.getAppFn.constName! s.info.ctors (kept == none')
  -- An argument for which Lean makes no copy stays a variable in the second one: what goes away with its value could hide a step that is there twice
  let mut longer ← compare none'
  if longer.isNone && byLean != none' then longer ← compare byLean
  if longer.isNone && inWalk != byLean then longer ← compare inWalk
  set core; set types
  if let some why := longer then return ← refuse why
  let make (m : Expr) := within inWalk fun gs general => do
    let .ok slots ← slotsOf general | throwError "it is another function now"
    let (walk, thm) ← define s general m slots
    let hidden := (places inWalk).map (args[·]!)
    return (walk.replaceFVars gs hidden, thm.replaceFVars gs hidden)
  let (new, proof) ← if count.isSome then do
      let (walk, thm) ← make rounds
      pure (mkApp walk t, mkApp thm t)
    else withLocalDeclD `n (mkConst ``Nat) fun m => withLocalDeclD `t s.type fun x => do
      let (walk, thm) ← make m
      let guarded ← mkAppM ``ite #[← mkEq m (mkNatLit 0), x, ← mkAppM ``ite #[← mkEq m (mkNatLit 1), mkApp fn x, mkApp walk x]]
      let proof := mkAppN (.const (Carried.here ``WalkLaws.guarded) [← getDecLevel s.type]) #[s.type, fn, m, x, mkApp walk x, mkApp thm x]
      let start ← alone (← fresh (fn.getAppFn.constName! ++ `_start)) (← mkLambdaFVars #[m, x] guarded)
      pure (mkAppN start #[n, t], (← mkLambdaFVars #[m, x] proof).beta #[n, t])
  if let .walk loops := mode then loops.modify (·.push whole)
  let proof ← mkEqTrans first (← mkExpectedTypeHint proof (← mkEq (← repeated f n t) new))
  return some { rule := "tree-walk", parts := [toString fn.getAppFn, toString (count.elim "n" toString)], new, proof := ← mkExpectedTypeHint proof (← mkEq e new) }

/-- Put one walk in the place of every such loop in `body`. A `let` for a known value goes away first: the walk would get it as a
variable, and Lean could not use there that it is known. -/
def rewrite (mode : Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let env ← getEnv
  let start ← Core.transform body fun
    | .letE _ _ v b _ => return if isKnown env v then .visit (b.instantiate1 v) else .continue
    | _ => return .continue
  let r ← everywhere (walk? mode rules) (← IO.mkRef 0) body start
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.TreeWalk
