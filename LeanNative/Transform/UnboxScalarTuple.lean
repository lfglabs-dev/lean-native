import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Pass 2: Scalar & Non-Escaping Tuple Unboxing (`LeanNative.Transform.UnboxScalarTuple`)

Deterministic verified default pass #2:
1. **Scalar `box` → `unbox` roundtrip elimination**:
   Rewrites `unbox s (box s x) → copy x` and removes dead `box s x` bindings when the boxed
   temporary has zero remaining uses.
2. **Constructor field projection forwarding & non-escaping flat tuple unboxing**:
   Forwards `projObj idx` / `projScalar byteOff s` on locally allocated tuples/records (`alloc t tag objs scalars`)
   directly to `copy obj_idx` / `copy sc_var` (matching `m_objs[0]` byte layout `objs.length * 8 + cumulativeScalarByteOffset`),
   and eliminates non-escaping `alloc t ... (.rcDec t 1 k)`
   allocations (emitting balanced `rcDec obj_i 1` drops for any object fields `objs` so reference counts
   of caller-held objects remain exact!).
-/

namespace LeanNative.Transform.UnboxScalarTuple

open LeanNative.IR
open LeanNative.IR.LNIR0

structure UnboxEnv where
  boxedScalars : List (VarId × ScalarTy × VarId) := []
  localTuples  : List (VarId × Nat × List VarId × List (VarId × ScalarTy)) := []
  /-- Tuples built before some later drop. That drop may have freed a field, so forwarding an
      object field from here needs a witness that the field is still alive. -/
  heldTuples   : List (VarId × Nat × List VarId × List (VarId × ScalarTy)) := []
  deriving Repr, Inhabited

def UnboxEnv.erase (u : UnboxEnv) (x : VarId) : UnboxEnv :=
  { boxedScalars := u.boxedScalars.filter (fun (b, _, src) => b != x && src != x)
    localTuples  := u.localTuples.filter (fun (t, _, objs, scs) =>
      t != x && !objs.contains x && !scs.any (·.1 == x))
    heldTuples   := u.heldTuples.filter (fun (t, _, objs, scs) =>
      t != x && !objs.contains x && !scs.any (·.1 == x)) }

/-- Forget every tuple: a call or a reuse may write to its cell. -/
def UnboxEnv.clearTuples (u : UnboxEnv) : UnboxEnv := { boxedScalars := u.boxedScalars }

/-- A drop may free cells, and it never changes the fields of a cell that stays alive. -/
def UnboxEnv.drop (u : UnboxEnv) : UnboxEnv :=
  { boxedScalars := u.boxedScalars, heldTuples := u.localTuples ++ u.heldTuples }

def UnboxEnv.bindBox (u : UnboxEnv) (dst : VarId) (s : ScalarTy) (src : VarId) : UnboxEnv :=
  let u1 := u.erase dst
  if dst == src then u1
  else { u1 with boxedScalars := (dst, s, src) :: u1.boxedScalars }

def UnboxEnv.bindTuple (u : UnboxEnv) (dst : VarId) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : UnboxEnv :=
  let u1 := u.erase dst
  if objs.contains dst || scalars.any (·.1 == dst) then u1
  else { u1 with localTuples := (dst, tag, objs, scalars) :: u1.localTuples }

def UnboxEnv.lookupBox? (u : UnboxEnv) (b : VarId) (s : ScalarTy) : Option VarId :=
  (u.boxedScalars.find? (fun (id, s', _) => id == b && s' == s)).map (fun (_, _, src) => src)

def UnboxEnv.lookupObjField? (u : UnboxEnv) (t : VarId) (idx : Nat) : Option VarId := do
  let (_, _, objs, _) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  objs[idx]?

/-- Look up a scalar variable of exact type `s` at byte offset `off` inside a constructor's scalar payload list. -/
def lookupScalarVarAtByte? : Nat → ScalarTy → List (VarId × ScalarTy) → Option VarId
  | _, _, [] => none
  | 0, s, (v, sStored) :: _ =>
    if sStored == s then some v else none
  | off, s, (_, sStored) :: rest =>
    let w := sStored.byteSize
    if off < w then none else lookupScalarVarAtByte? (off - w) s rest

def UnboxEnv.lookupScalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId := do
  let (_, _, objs, scs) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  let objBytes := objs.length * 8
  if byteOff < objBytes then none
  else lookupScalarVarAtByte? (byteOff - objBytes) s scs

/-- The next steps of `k` need `x` alive, so `x` is alive before `k`. -/
def witnessed (x : VarId) : Code → Bool
  | .rcInc y _ k | .rcDec y _ k => y == x || witnessed x k
  | .letLit dst _ _ k | .letOp dst _ _ _ k => dst != x && witnessed x k
  | .alloc _ _ objs _ _ => objs.contains x
  | .ret y => y == x
  | _ => false

/-- The variable that holds object field `idx` of `t`; `dst` is its new name in `k`. -/
def UnboxEnv.objField? (u : UnboxEnv) (t : VarId) (idx : Nat) (dst : VarId) (k : Code) : Option VarId :=
  match u.lookupObjField? t idx with
  | some x => some x
  | none => if witnessed dst k then { u with localTuples := u.heldTuples }.lookupObjField? t idx else none

/-- The variable that holds the scalar of type `s` at `byteOff` of `t`. -/
def UnboxEnv.scalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId :=
  match u.lookupScalarField? t byteOff s with
  | some x => some x
  | none => { u with localTuples := u.heldTuples }.lookupScalarField? t byteOff s

/-- Check if `k` consumes `t` solely via a single `.rcDec t 1 kRest` after pure `letLit`/`letOp` steps
    that no longer reference `t`, replacing `.rcDec t 1 kRest` with `objs` drops + `kRest`. -/
def eliminateDeadTupleDrop? (t : VarId) (objs : List VarId) : Code → Option Code
  | .rcDec src n kRest =>
    if src == t && n == 1 && !kRest.usesVar t then
      some (objs.foldr (fun oi acc => .rcDec oi 1 acc) kRest)
    else if src != t && !objs.contains src then
      (eliminateDeadTupleDrop? t objs kRest).map (.rcDec src n)
    else
      none
  | .letLit dst ty lit k =>
    if dst == t || objs.contains dst then none
    else (eliminateDeadTupleDrop? t objs k).map (.letLit dst ty lit)
  | .letOp dst ty op args k =>
    if dst == t || objs.contains dst || args.contains t || op == .isShared then none
    else (eliminateDeadTupleDrop? t objs k).map (.letOp dst ty op args)
  | .rcInc src n k =>
    if src == t then none else (eliminateDeadTupleDrop? t objs k).map (.rcInc src n)
  | _ => none

/-- Delete the drop that balances an increment of `x`. Only pure steps and other increments
    may stand between them, and `x` must stay in use, so its owner still holds it. -/
def dropPair? (x : VarId) : Code → Option Code
  | .rcDec y n k => if y == x && n == 1 && k.usesVar x then some k else none
  | .letLit dst ty lit k => if dst == x then none else (dropPair? x k).map (.letLit dst ty lit)
  | .letOp dst ty op args k =>
    if dst == x || op == .isShared then none else (dropPair? x k).map (.letOp dst ty op args)
  | .rcInc y n k => (dropPair? x k).map (.rcInc y n)
  | _ => none

/-- An increment, unless a later drop balances it. -/
def incStep (x : VarId) (n : Nat) (k : Code) : Code :=
  if n == 1 then (dropPair? x k).getD (.rcInc x n k) else .rcInc x n k

/-- The deleted drop may have hidden the drop of a later increment: try those again. -/
def settle : Code → Code
  | .rcInc x n k => incStep x n (settle k)
  | k => k

mutual

def unboxAlt (u : UnboxEnv) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl UnboxEnv.erase u
    .ctorAlt tag ob sb (unboxCode u' body)
  | .litAlt l body =>
    .litAlt l (unboxCode u body)

def unboxAltList (u : UnboxEnv) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => unboxAlt u a :: unboxAltList u rest

def unboxOpt (u : UnboxEnv) : Option Code → Option Code
  | none => none
  | some d => some (unboxCode u d)

/-- Total single-pass scalar `box`/`unbox` & non-escaping tuple unboxing over `LNIR0.Code`. -/
def unboxCode (u : UnboxEnv) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.box s) [src] k =>
    if s.bits ≤ 32 then
      let k' := unboxCode (u.bindBox dst s src) k
      if !k'.usesVar dst then k'
      else .letOp dst .obj (.box s) [src] k'
    else
      .letOp dst .obj (.box s) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.unbox s') [src] k =>
    if s == s' && s.bits ≤ 32 then
      match u.lookupBox? src s with
      | some rawScalar =>
        .letOp dst (.scalar s) .copy [rawScalar] (unboxCode (u.erase dst) k)
      | none =>
        .letOp dst (.scalar s) (.unbox s') [src] (unboxCode (u.erase dst) k)
    else
      .letOp dst (.scalar s) (.unbox s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.projObj idx) [src] k =>
    match u.objField? src idx dst k with
    | some fieldVar =>
      .letOp dst .obj .copy [fieldVar] (unboxCode (u.erase dst) k)
    | none =>
      .letOp dst .obj (.projObj idx) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.projScalar byteOff s') [src] k =>
    if s == s' then
      match u.scalarField? src byteOff s with
      | some fieldVar =>
        .letOp dst (.scalar s) .copy [fieldVar] (unboxCode (u.erase dst) k)
      | none =>
        .letOp dst (.scalar s) (.projScalar byteOff s') [src] (unboxCode (u.erase dst) k)
    else
      .letOp dst (.scalar s) (.projScalar byteOff s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (unboxCode (u.erase dst) k)
  | .alloc dst tag objs scalars k =>
    let k' := unboxCode (u.bindTuple dst tag objs scalars) k
    match eliminateDeadTupleDrop? dst objs k' with
    | some kElim => kElim
    | none => .alloc dst tag objs scalars k'
  | .reuse dst slot tag objs scalars k =>
    let uCleared := (u.erase slot).clearTuples
    .reuse dst slot tag objs scalars (unboxCode (uCleared.bindTuple dst tag objs scalars) k)
  | .rcInc src n k =>
    settle (incStep src n (unboxCode u k))
  | .rcDec src n k =>
    if n == 0 then unboxCode u k
    else .rcDec src n (unboxCode u.drop k)
  | .call dst ty fn args k =>
    let u' := (args.foldl UnboxEnv.erase (u.erase dst)).clearTuples
    .call dst ty fn args (unboxCode u' k)
  | .cases scrut alts default? =>
    .cases scrut (unboxAltList u alts) (unboxOpt u default?)
  | .jp id params body k =>
    let uBody := (params.foldl (fun acc p => acc.erase p.id) u).clearTuples
    .jp id params (unboxCode uBody body) (unboxCode u k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast ref =>
    .guard cond (unboxCode u fast) (unboxCode u ref)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

def runDecl (d : Decl) : Decl :=
  { d with body := unboxCode {} d.body }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.UnboxScalarTuple
