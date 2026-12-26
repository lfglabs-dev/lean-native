import LeanNative.Transform.JoinInit
import LeanNative.Transform.UnboxScalarTuple

/-! Factor a fresh multi-field scalar allocation (`fields : List ScalarTy`, `k ≥ 1` scalar fields)
through a literal dispatch. The intermediate join rebuilds the identical object from its `k` scalar
arguments. The ordinary verified tuple pass then forwards projections and deletes the balanced
allocation/drop pair. No speculative edge rewrite survives a failed check on another arm. -/
namespace LeanNative.Transform.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0 FoldScalarInit

structure Layout where
  tag : Nat
  fields : List ScalarTy

def paramsFrom : VarId → List ScalarTy → List Param
  | _, [] => []
  | n, s :: rest => { id := n, ty := .scalar s } :: paramsFrom (n + 1) rest

def slotsFrom : VarId → List ScalarTy → Slots
  | _, [] => []
  | n, s :: rest => (n, s) :: slotsFrom (n + 1) rest

def Layout.params (l : Layout) (n : VarId) : List Param := paramsFrom n l.fields
def Layout.freshSlots (l : Layout) (n : VarId) : Slots := slotsFrom n l.fields

def alignedFields : Nat → List ScalarTy → Bool
  | _, [] => true
  | off, s :: rest => (off % s.byteSize == 0) && alignedFields (off + s.byteSize) rest

def layout : Code → Option Layout
  | .letLit _ _ _ k | .letOp _ _ _ _ k => layout k
  | .cases _ (.litAlt _ k :: _) none => layout k
  | .alloc _ tag [] ss _ =>
    if ss.isEmpty then none else some ⟨tag, ss.map Prod.snd⟩
  | _ => none

/-- Exclude recursive edges, nested joins and reads of the `k` fresh names `[n, n + k)`. -/
def clean (n k : Nat) (xs : List VarId) : Bool :=
  xs.all fun x => decide (x < n ∨ n + k ≤ x)

def linear (n k : Nat) : Code → Bool
  | .letLit _ _ _ c => linear n k c
  | .letOp _ _ _ xs c | .call _ _ _ xs c => clean n k xs && linear n k c
  | .rcDec x _ c => clean n k [x] && linear n k c
  | .ret x => clean n k [x]
  | _ => false

/-- A jump discards the arm environment. Never let a use of an arm-local
name in the consumer masquerade as a captured value. -/
def inScope (xs : List VarId) : Code → Bool
  | .letLit d _ _ k => inScope (d::xs) k
  | .letOp d _ _ args k | .call d _ _ args k => args.all xs.contains && inScope (d::xs) k
  | .rcDec x _ k => xs.contains x && inScope xs k
  | .ret x => xs.contains x
  | _ => false

def consumer (l : Layout) (p : VarId) : Code → Bool
  | .letLit _ _ _ k => consumer l p k
  | .letOp _ ty op args k =>
    let ok := if args.contains p then
      match ty, op, args with
      | .scalar t, .projScalar off s, [_] =>
        t == s && (UnboxScalarTuple.lookupScalarVarAtByte? off s (l.freshSlots 0)).isSome
      | _, _, _ => false
    else op != .isShared
    ok && consumer l p k
  | .rcDec x 1 k => x == p && !k.usesVar p
  | _ => false

def edge (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts)
    (d tag : Nat) (os : List VarId) (ss : Slots) (k : Code) : Option Code :=
  if tag = l.tag ∧ os = [] ∧ ss.map Prod.snd = l.fields ∧
      !ts.any (·.1 == d) ∧ ss.all (fun a => known ts a.1 a.2 false) then
    match JoinInit.sources ds ts d j ss k with
    | some vs =>
      if vs.map Prod.snd = l.fields ∧ vs.all (fun a => known ts a.1 a.2 false) then
        some (.jmp j (vs.map Prod.fst))
      else none
    | none => none
  else none

mutual
def edges (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts) : Code → Option Code
  | .letLit d t v k => (edges ds l j ((d,t,isZero t v)::ts) k).map (.letLit d t v)
  | .letOp d t op xs k =>
    if xs.all (ts.map Prod.fst).contains then
      (edges ds l j ((d,t,false)::ts) k).map (.letOp d t op xs)
    else none
  | .alloc d tag os ss k => edge ds l j ts d tag os ss k
  | .cases x as none =>
    if (ts.map Prod.fst).contains x then (arms ds l j ts as).map (fun bs => .cases x bs none)
    else none
  | _ => none
def arms (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts) :
    List (Alt Code) → Option (List (Alt Code))
  | [] => some []
  | .litAlt v b :: as => do
    let b' ← edges ds l j ts b
    let rest ← arms ds l j ts as
    return .litAlt v b' :: rest
  | _ => none
end

mutual
def maxScalarArityAlt : Alt Code → Nat
  | .ctorAlt _ _ _ b => maxScalarArity b
  | .litAlt _ b => maxScalarArity b

def maxScalarArityAlts : List (Alt Code) → Nat
  | [] => 0
  | a :: as => max (maxScalarArityAlt a) (maxScalarArityAlts as)

def maxScalarArity : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k =>
    maxScalarArity k
  | .alloc _ _ _ ss k | .reuse _ _ _ _ ss k => max ss.length (maxScalarArity k)
  | .cases _ alts d? =>
    let md := match d? with | some d => maxScalarArity d | none => 0
    max (maxScalarArityAlts alts) md
  | .jp _ _ b k | .guard _ b k => max (maxScalarArity b) (maxScalarArity k)
  | .jmp _ _ | .ret _ | .unreachable => 0
end

/-- Disjoint fresh-variable bands: `≤ 2`-field joins unconditionally preserve legacy `base + 2 * pid`
    numbering in `[base, 3 * base)`, while `> 2`-field joins allocate above `3 * base` at `stride`. -/
def slotBase (base stride arity pid : Nat) : Nat :=
  if arity ≤ 2 then base + 2 * pid else 3 * base + stride * pid

def factor (ds : List Decl) (base stride : Nat) (ts : Facts) (j : JoinPointId)
    (ps : List Param) (b k : Code) : Code :=
  let original := Code.jp j ps b k
  match ps, layout k with
  | [p], some l =>
    let arity := l.fields.length
    let n := slotBase base stride arity p.id
    if p.ty = .obj ∧ p.borrow = false ∧ arity > 0 ∧ !ts.any (·.1 == p.id) ∧ !k.usesVar p.id ∧
        alignedFields 0 l.fields ∧ linear n arity b ∧ consumer l p.id b ∧
        inScope (p.id :: ts.map Prod.fst) b then
      match edges ds l j ts k with
      | some k' => .jp j (l.params n) (.alloc p.id l.tag [] (l.freshSlots n) b) k'
      | none => original
    else original
  | _, _ => original

/-- Global binder uniqueness with two-band `slotBase` gives disjoint fresh ranges across sibling
    joins while unconditionally preserving `base + 2 * p.id` on all 1- and 2-field joins (even in
    mixed-arity declarations). -/
def rules (ds : List Decl) (d : Decl) : Rule :=
  if (d.params.map Param.id ++ CopyForward.binders d.body).Nodup then
    { join := factor ds (d.maxVar + 1) (max 2 (maxScalarArity d.body)) }
  else {}

def factorModule (m : Module) := applyModule (rules m.decls) m
def runModule (m : Module) := UnboxScalarTuple.runModule (factorModule m)

end LeanNative.Transform.ScalarJoinArgs
