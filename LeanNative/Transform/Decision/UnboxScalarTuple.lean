import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.UnboxScalarTuple

/-! Decision records of `UnboxScalarTuple`: boxes, unboxes, field reads, allocations, increments and empty
decrements, in the forms the pass has a rule for. A decrement that goes away together with its increment or its
tuple is counted there. -/

namespace LeanNative.Transform.Decision.UnboxScalarTuple
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.UnboxScalarTuple

inductive Reason where
  /-- The pass's own reason. -/
  | kept (why : Kept)
  /-- The box is still used in the code the pass has made of the rest. -/
  | used

instance : Explains Reason where
  code
    | .kept .type => "other-type" | .kept .wide => "too-wide" | .kept .unknown => "value-unknown"
    | .kept .count => "count-not-one" | .kept (.far _) => "search-limit" | .kept (.drop _) => stopped
    | .used => "still-used"
  at? | .kept (.drop at_) | .kept (.far at_) => some at_ | _ => none
  codes := ["other-type", "too-wide", "value-unknown", "count-not-one", "search-limit", "still-used", stopped]
  code_mem r := by rcases r with (_ | _ | _ | _ | _ | _) | _ <;> simp

/-- The log up to and after the first increment that stays. -/
def firstKept : Log Reason → Log Reason × Log Reason
  | [] => ([], [])
  | a :: log =>
    if a.kind = .rcInc ∧ a.why?.isSome then ([], log) else let r := firstKept log; (a :: r.1, r.2)

/-- `settle`, which asks again at the increments that the code begins with. The log holds the increments that
stay in the order of the code, so each new answer replaces the first one left. -/
def settleLog : Nat → Code → Log Reason → Code × Log Reason
  | w+1, .rcInc x n k, log =>
    let s := firstKept log
    let r := settleLog w k s.2
    let v := (balance x n r.1).1
    let a := judged .rcInc x (v.mapError .kept)
    match v with
    | .ok k' => let b := settleLog w k' r.2; (b.1, s.1 ++ a :: b.2)
    | .error _ => (.rcInc x n r.1, s.1 ++ a :: r.2)
  | _, k, log => (k, log)

theorem settleLog_fst : ∀ w c log, (settleLog w c log).1 = (settle w c).1
  | w+1, .rcInc x n k, log => by
    simp only [settleLog, settle, settleLog_fst w k]
    cases (balance x n (settle w k).1).1 <;> simp only [settleLog_fst w]
  | 0, _, _ => by simp only [settleLog, settle]
  | _+1, .letLit .., _ | _+1, .letOp .., _ | _+1, .alloc .., _ | _+1, .reuse .., _ | _+1, .rcDec .., _
  | _+1, .call .., _ | _+1, .cases .., _ | _+1, .jp .., _ | _+1, .jmp .., _ | _+1, .guard .., _
  | _+1, .ret _, _ | _+1, .unreachable, _ => by simp only [settleLog, settle]

/-- `incStep` in front of the finished code `k`. -/
def increment (x : VarId) (n : Nat) (k : Code) (log : Log Reason) : Code × Log Reason :=
  let v := (balance x n k).1
  let a := judged .rcInc x (v.mapError .kept)
  match v with
  | .ok k' => let b := settleLog reach k' log; (b.1, a :: b.2)
  | .error _ => (.rcInc x n k, a :: log)

theorem increment_fst (x : VarId) (n : Nat) (k : Code) (log : Log Reason) :
    (increment x n k log).1 = (incStep x n k).1 := by
  simp only [increment, incStep]
  cases (balance x n k).1 <;> simp only [settleLog_fst]

mutual
def traceAlt (u : UnboxEnv) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let r := trace ((ob ++ sb.map Prod.fst).foldl UnboxEnv.erase u) body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt l body => let r := trace u body; (.litAlt l r.1, r.2)

def traceAltList (u : UnboxEnv) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest => let r := traceAlt u a; let s := traceAltList u rest; (r.1 :: s.1, r.2 ++ s.2)

def traceOpt (u : UnboxEnv) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some d => let r := trace u d; (some r.1, r.2)

def trace (u : UnboxEnv) : Code → Code × Log Reason
  | .letLit dst ty lit k => let r := trace (u.erase dst) k; (.letLit dst ty lit r.1, r.2)
  | .letOp dst .obj (.box s) [src] k =>
    if s.bits ≤ 32 then
      let r := trace (u.bindBox dst s src) k
      if !r.1.usesVar dst then (r.1, ⟨.box, dst, none⟩ :: r.2)
      else (.letOp dst .obj (.box s) [src] r.1, ⟨.box, dst, some .used⟩ :: r.2)
    else
      let r := trace (u.erase dst) k
      (.letOp dst .obj (.box s) [src] r.1, ⟨.box, dst, some (.kept .wide)⟩ :: r.2)
  | .letOp dst (.scalar s) (.unbox s') [src] k =>
    let r := trace (u.erase dst) k
    let v := u.raw src s s'
    (match v with
      | .ok raw => .letOp dst (.scalar s) .copy [raw] r.1
      | .error _ => .letOp dst (.scalar s) (.unbox s') [src] r.1,
      judged .unbox dst (v.mapError .kept) :: r.2)
  | .letOp dst .obj (.projObj idx) [src] k =>
    match u.objField? src idx dst k with
    | some field =>
      let r := trace (u.erase dst).copied k
      (.letOp dst .obj .copy [field] r.1, ⟨.objField, dst, none⟩ :: r.2)
    | none =>
      let r := trace (u.erase dst) k
      (.letOp dst .obj (.projObj idx) [src] r.1, ⟨.objField, dst, some (.kept .unknown)⟩ :: r.2)
  | .letOp dst (.scalar s) (.projScalar off s') [src] k =>
    match u.field src off s s' with
    | .ok field =>
      let r := trace (u.erase dst).copied k
      (.letOp dst (.scalar s) .copy [field] r.1, ⟨.scalarField, dst, none⟩ :: r.2)
    | .error why =>
      let r := trace (u.erase dst) k
      (.letOp dst (.scalar s) (.projScalar off s') [src] r.1, ⟨.scalarField, dst, some (.kept why)⟩ :: r.2)
  | .letOp dst ty op args k => let r := trace (u.erase dst) k; (.letOp dst ty op args r.1, r.2)
  | .alloc dst tag objs scalars k =>
    let r := trace (u.bindTuple dst tag objs scalars) k
    let v := (dropTuple dst objs u.fuel r.1).1
    (match v with | .ok k' => k' | .error _ => .alloc dst tag objs scalars r.1,
      judged .tuple dst (v.mapError .kept) :: r.2)
  | .reuse dst slot tag objs scalars k =>
    let r := trace ((u.erase slot).clearTuples.bindTuple dst tag objs scalars) k
    (.reuse dst slot tag objs scalars r.1, r.2)
  | .rcInc src n k =>
    let r := trace u k
    increment src n r.1 r.2
  | .rcDec src n k =>
    if n == 0 then let r := trace u k; (r.1, ⟨.rcDec, src, none⟩ :: r.2)
    else let r := trace u.drop k; (.rcDec src n r.1, r.2)
  | .call dst ty fn args k =>
    let r := trace (args.foldl UnboxEnv.erase (u.erase dst)).clearTuples k
    (.call dst ty fn args r.1, r.2)
  | .cases scrut alts default? =>
    let a := traceAltList u alts; let b := traceOpt u default?
    (.cases scrut a.1 b.1, a.2 ++ b.2)
  | .jp id params body k =>
    let a := trace (params.foldl (fun acc p => acc.erase p.id) u).clearTuples body
    let r := trace u k
    (.jp id params a.1 r.1, a.2 ++ r.2)
  | .jmp id args => (.jmp id args, [])
  | .guard cond fast ref =>
    let a := trace u fast; let b := trace u ref
    (.guard cond a.1 b.1, a.2 ++ b.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem traceAlt_fst (u : UnboxEnv) : ∀ a, (traceAlt u a).1 = unboxAlt u a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, unboxAlt, trace_fst _ b]
theorem traceAltList_fst (u : UnboxEnv) : ∀ as, (traceAltList u as).1 = unboxAltList u as
  | [] => by simp only [traceAltList, unboxAltList]
  | a :: as => by simp only [traceAltList, unboxAltList, traceAlt_fst u a, traceAltList_fst u as]
theorem traceOpt_fst (u : UnboxEnv) : ∀ o, (traceOpt u o).1 = unboxOpt u o
  | none => by simp only [traceOpt, unboxOpt]
  | some b => by simp only [traceOpt, unboxOpt, trace_fst u b]
theorem trace_fst (u : UnboxEnv) : ∀ c, (trace u c).1 = unboxCode u c
  | .letOp dst ty op args k => by
    have ih := fun u => trace_fst u k
    unfold trace
    split <;> try contradiction
    all_goals
      have heq := ‹Code.letOp _ _ _ _ _ = _›
      simp only [Code.letOp.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      simp only [unboxCode, ih]
      repeat' split
      all_goals simp_all
  | .alloc dst tag objs scalars k => by
    simp only [trace, unboxCode, trace_fst _ k, dropTuple?]
    cases (dropTuple dst objs u.fuel (unboxCode (u.bindTuple dst tag objs scalars) k)).1 <;> rfl
  | .rcInc src n k => by simp only [trace, unboxCode, increment_fst, trace_fst _ k]
  | .rcDec src n k => by
    simp only [trace, unboxCode]
    split <;> simp only [trace_fst _ k]
  | .letLit _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => by
    simp only [trace, unboxCode, trace_fst _ k]
  | .cases _ as df => by simp only [trace, unboxCode, traceAltList_fst u as, traceOpt_fst u df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, unboxCode, trace_fst _ b, trace_fst _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, unboxCode]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace { fuel := dropFuel d.body } d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.UnboxScalarTuple
