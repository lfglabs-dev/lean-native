import LeanNative.Driver.FoldFusion
import LeanNative.Driver.BucketLaws
import LeanNative.Driver.Carried

/-! # One table instead of one pass per bucket

`(Array.range m).map fun b => a.foldl (fun s x => if key x = b then step x s else s) init` reads all of `a` for each of the `m`
numbers `b`. The same table comes from one pass, in which each `x` changes the entry `key x`. `BucketLaws` proves this for any
step, state and key; the step needs no law, since each entry sees the same elements in the same order.

The outer loop can be written with `Array.range`, `List.range` or `Array.ofFn`, the inner one is a fold over numbers, an array or a
list, also behind helpers, `let`s, or a `filter` that `FoldFusion` joins. The key is a `Nat` or a `UInt8` to `UInt64`.
It looks at terms only. As in `FoldFusion` nothing here is trusted for the equation. -/

namespace LeanNative.Driver.BucketTable
open Lean Meta FoldFusion

def laws : String := carried% [BucketLaws.nat, BucketLaws.list, BucketLaws.array, BucketLaws.ofFn, BucketLaws.list_range,
  BucketLaws.uint8, BucketLaws.uint16, BucketLaws.uint32, BucketLaws.uint64]

/-- The least number of buckets for a table. With fewer, the passes over the input can be faster: each is a loop without a write,
which the C compiler turns into vector code. On ARM64 with the cheapest step, both take the same time at about 64. -/
def fewest : Nat := 128

/-- The functions that a table adds to those of the program. -/
def added : List Name := [``Array.modify, ``Array.range, ``Array.map, ``Array.toList, ``Nat.fold, ``Array.foldl, ``List.foldl,
  ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat, ``UInt64.toNat]

/-- How the outer loop is written. -/
inductive Outer where
  | array | list | ofFn

/-- The outer loop `e`: the number of its rounds, and the value of round `b`. -/
def outer? (e b : Expr) : MetaM (Option (Outer × Expr × Expr)) := do
  match e.getAppFnArgs with
  | (``Array.map, #[_, _, f, r]) => return if r.isAppOfArity ``Array.range 1 then some (.array, r.appArg!, (mkApp f b).headBeta) else none
  | (``List.map, #[_, _, f, r]) => return if r.isAppOfArity ``List.range 1 then some (.list, r.appArg!, (mkApp f b).headBeta) else none
  | (``Array.ofFn, #[_, m, f]) => withLocalDeclD `i (mkApp (mkConst ``Fin) m) fun i => do
    let body := (mkApp f i).headBeta.replace fun t => if t.isAppOfArity ``Fin.val 2 && t.appArg! == i then some b else none
    return if body.containsFVar i.fvarId! then none else some (.ofFn, m, body)
  | _ => return none

/-- The inner loop: its law, what it runs over, its step and its start. -/
structure Inner where
  law : Name
  source : Expr
  /-- the arguments of the step; the state is the last one, or the first in a fold over elements -/
  arity : Nat
  step : Expr
  start : Expr

def inner? (e : Expr) : Option Inner :=
  match e.getAppFnArgs, (whole? e).map (·.getAppArgs) with
  | (``Nat.fold, #[_, n, step, start]), _ => some { law := ``BucketLaws.nat, source := n, arity := 3, step, start }
  | (``List.foldl, #[_, _, step, start, l]), _ => some { law := ``BucketLaws.list, source := l, arity := 2, step, start }
  | (``Array.foldl, _), some #[_, _, step, start, a] => some { law := ``BucketLaws.array, source := a, arity := 2, step, start }
  | _, _ => none

/-- The same loop with another step and start. -/
def Inner.with (l : Inner) (step start : Expr) : MetaM Expr := do
  if l.arity == 3 then mkAppM ``Nat.fold #[l.source, step, start]
  else if l.law == ``BucketLaws.list then mkAppM ``List.foldl #[step, start, l.source]
  else mkAppOptM ``Array.foldl #[none, none, step, start, l.source, mkNatLit 0, ← mkAppM ``Array.size #[l.source]]

/-- The body of a helper of the program for `e`, if `e` calls one. An argument that takes work becomes a `let`. -/
def unfold? (rules : Rules) (e : Expr) : MetaM (Option Expr) := do
  let .const c us := e.getAppFn | return none
  unless rules.helper c && e.isApp do return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  if d.safety != .safe || (← isRecursiveDefinition c) then return none
  let rec go (f : Expr) : List Expr → MetaM Expr
    | [] => return f
    | a :: rest => do
      if (← isAtom a) then go (f.beta #[a]) rest
      else withLetDecl `x (← inferType a) a fun x => do mkLetFVars #[x] (← go (f.beta #[x]) rest)
  go (d.value.instantiateLevelParams d.levelParams us) e.getAppArgs.toList

/-- Open the `let`s and helpers around `e` until `stop` accepts it; `act` gets the variables of the `let`s and the rest. -/
def opened {α : Type} (rules : Rules) (stop : Expr → Bool) (e : Expr) (act : Array Expr → Expr → MetaM (Option α))
    (lets : Array Expr := #[]) (fuel : Nat := 32) : MetaM (Option α) := do
  let fuel + 1 := fuel | return none
  let e := e.consumeMData.headBeta
  if stop e then return ← act lets e
  if let .letE n t v b _ := e then
    return ← withLetDecl n t v fun x => opened rules stop (b.instantiate1 x) act (lets.push x) fuel
  let some body ← unfold? rules e | return none
  opened rules stop body act lets fuel

/-- Put the values of `lets` in their place. -/
def inlined (lets : Array Expr) (e : Expr) : MetaM Expr :=
  lets.foldrM (init := e) fun x e => do return e.replaceFVar x ((← x.fvarId!.getValue?).getD x)

/-- The sides of an equation behind the condition `p`, and a proof of `p ↔ x = y`. -/
def sides? (rules : Rules) (p : Expr) (fuel : Nat := 8) : MetaM (Option (Expr × Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let some (_, l, r) := p.consumeMData.eq? | return none
  unless r.isConstOf ``Bool.true do return some (l, r, ← mkAppM ``Iff.refl #[p])
  let l := l.consumeMData.headBeta
  match l.getAppFnArgs with
  | (``BEq.beq, #[k, same, x, y]) =>
    -- for a comparison of the program this needs its proof that equal means equal
    return some (x, y, ← mkAppOptM ``beq_iff_eq #[k, same, none, x, y])
  | (``Decidable.decide, #[q, _]) =>
    let some (x, y, proof) ← sides? rules q fuel | return none
    return some (x, y, ← mkAppM ``Iff.trans #[← mkAppOptM ``decide_eq_true_iff #[q, none], proof])
  | _ =>
    let some l ← unfold? rules l | return none
    if l.isLet then return none
    let some (x, y, proof) ← sides? rules (← mkEq l r) fuel | return none
    return some (x, y, ← mkExpectedTypeHint proof (mkIff p (← mkEq x y)))

/-- The key types besides `Nat`: the function from a number, to a number, the law, and the number of values. -/
def words : List (Name × Name × Name × Name × Nat) := [
  (``UInt8, ``Nat.toUInt8, ``UInt8.toNat, ``BucketLaws.uint8, 2 ^ 8), (``UInt16, ``Nat.toUInt16, ``UInt16.toNat, ``BucketLaws.uint16, 2 ^ 16),
  (``UInt32, ``Nat.toUInt32, ``UInt32.toNat, ``BucketLaws.uint32, 2 ^ 32), (``UInt64, ``Nat.toUInt64, ``UInt64.toNat, ``BucketLaws.uint64, 2 ^ 64)]

/-- What the test says: the place in the table, and from `b` and `b < m` a proof of `key = bucket ↔ place = b`. -/
def place? (key bucket b m : Expr) (buckets : Nat) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let .const k _ ← whnfR (← inferType key) | return none
  if k == ``Nat then
    return if ← isDefEq bucket b then some (key, fun _ => do mkAppM ``Iff.refl #[← mkEq key b]) else none
  let some (_, ofNat, toNat, law, values) := words.find? (·.1 == k) | return none
  unless buckets ≤ values && (← isDefEq bucket (mkApp (mkConst ofNat) b)) do return none
  return some (mkApp (mkConst toNat) key, fun h => do
    mkAppM law #[key, b, m, ← mkDecideProof (← mkAppM ``LE.le #[m, mkNatLit values]), h])

/-- One pass instead of the loops in `e`, if `e` is such a pair of loops. -/
def table? (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  -- a table without a variable is computed only once anyway
  unless e.hasFVar && (e.isAppOf ``Array.map || e.isAppOf ``List.map || e.isAppOf ``Array.ofFn) do return none
  withLocalDeclD `b (mkConst ``Nat) fun b => do
  let some (outer, m, round) ← outer? e b | return none
  opened rules (inner? · |>.isSome) (← inlineProducers rules round) fun outside loop => do
  -- a `filter` that picks the bucket becomes the test of the loop
  let fused ← fuse? rules (← IO.mkRef {}) loop
  let some inner := inner? (fused.elim loop (·.new)) | return none
  -- what is computed once per bucket to get the step would be computed once per element
  unless ← settled inner.step do return none
  forallBoundedTelescope (← inferType inner.step) (some inner.arity) fun xs _ => do
  unless xs.size == inner.arity do return none
  let (state, vars) := if inner.arity == 3 then (xs[2]!, xs.pop) else (xs[0]!, xs.drop 1)
  opened rules (·.isAppOfArity ``ite 5) (mkAppN inner.step xs) fun inside choice => do
  let #[_, test, dec, yes, no] := choice.getAppArgs | return none
  -- the values that belong to one bucket; the others stay as they are in the new loop
  let mut perBucket := #[b] ++ outside
  let mut kept := #[]
  for x in inside do
    let some v ← x.fvarId!.getValue? | return none
    if perBucket.any (v.containsFVar ·.fvarId!) then perBucket := perBucket.push x else kept := kept.push x
  let of (e : Expr) := perBucket.any (e.containsFVar ·.fvarId!)
  let some (x, y, equation) ← sides? rules test | return none
  unless of x != of y do return none
  let (key, bucket) := if of y then (x, y) else (y, x)
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := why :: l.left }
    return none
  unless no == state do return ← refuse "an element changes other buckets than its own"
  let some buckets := (← whnf m).rawNatLit? | return ← refuse "the number of buckets is not a constant"
  if buckets < fewest then return ← refuse s!"for {buckets} buckets a table may be slower than the loops"
  if of yes || of inner.source then return ← refuse "a step needs the number of the bucket"
  if outside.any (inner.start.containsFVar ·.fvarId!) then return ← refuse "the start of a bucket needs a value from outside the loop"
  let readsState (e : Expr) : MetaM Bool := return (← inlined inside e).containsFVar state.fvarId!
  if (← readsState key) || (← kept.anyM readsState) then return ← refuse "the key depends on the state"
  let lets := outside ++ inside
  let some (place, isPlace) ← place? key (← inlined lets bucket) b m buckets | return ← refuse "the key is not compared with the number of the bucket"
  -- all code of the old loops: it runs less often now
  if let some why ← rules.still? round then return ← refuse why
  unless (← getEnv).contains ``BucketLaws.uint64 do Carried.add laws
  let entry ← mkLambdaFVars #[state] yes
  let start ← mkLambdaFVars #[b] inner.start
  let same ← withLocalDeclD `h (← mkAppM ``LT.lt #[b, m]) fun h => do
    let turned ← if of y then mkAppM ``Iff.refl #[← mkEq x y] else mkAppOptM ``eq_comm #[none, x, y]
    let proof ← mkAppM ``Iff.trans #[← mkAppM ``Iff.trans #[equation, turned], ← mkExpectedTypeHint (← isPlace h)
      (mkIff (← mkEq key bucket) (← mkEq place b))]
    mkLambdaFVars (vars ++ #[b, h]) (← inlined lets proof)
  let given : Array Expr := #[← mkLambdaFVars (vars.push b) (← inlined lets test), ← mkLambdaFVars (vars.push b) (← inlined lets dec),
    ← mkLambdaFVars vars (← mkLetFVars kept place), ← mkLambdaFVars (vars.push state) (← mkLetFVars kept yes), start, same]
  let proof ← mkAppOptM inner.law <|
    (if inner.arity == 3 then #[none, some inner.source, some m] else #[none, none, some m, some inner.source]) ++ given.map some
  let range ← mkAppM ``Array.range #[m]
  let table ← withLocalDeclD `table (← mkAppM ``Array #[← inferType state]) fun t => do
    let body ← mkLetFVars kept (← mkAppM ``Array.modify #[t, place, entry])
    inner.with (← mkLambdaFVars (if inner.arity == 3 then vars.push t else #[t] ++ vars) body) (← mkAppM ``Array.map #[start, range])
  let rounds ← mkLambdaFVars #[b] round
  let old ← mkAppM ``Array.map #[rounds, range]
  let proof ← match fused with
    | none => mkExpectedTypeHint proof (← mkEq old table)
    | some f => do
      let joined ← mkLambdaFVars #[b] (← inlined outside f.new)
      let each ← mkLambdaFVars #[b] (← mkExpectedTypeHint (← inlined outside f.proof) (← mkEq (mkApp rounds b).headBeta (mkApp joined b).headBeta))
      let first ← withLocalDeclD `g (← inferType rounds) fun g => do
        mkCongrArg (← mkLambdaFVars #[g] (← mkAppM ``Array.map #[g, range])) (← mkAppM ``funext #[each])
      mkEqTrans (← mkExpectedTypeHint first (← mkEq old (← mkAppM ``Array.map #[joined, range]))) (← mkExpectedTypeHint proof
        (← mkEq (← mkAppM ``Array.map #[joined, range]) table))
  let (new, proof) ← match outer with
    | .array => pure (table, proof)
    | .ofFn => pure (table, ← mkEqTrans (← mkAppM ``BucketLaws.ofFn #[m, rounds]) proof)
    | .list =>
      let toList := mkApp (mkConst ``Array.toList [← getDecLevel (← inferType state)]) (← inferType state)
      pure (mkApp toList table, ← mkEqTrans (← mkAppM ``BucketLaws.list_range #[m, rounds]) (← mkCongrArg toList proof))
  return some { rule := "bucket-table", parts := [toString buckets], new, proof := ← mkExpectedTypeHint proof (← mkEq e new) }

/-- Put a table in the place of every such pair of loops in `body`. -/
def rewrite (rules : Rules) (body : Expr) : MetaM Result := everywhere (table? rules) body

end LeanNative.Driver.BucketTable
