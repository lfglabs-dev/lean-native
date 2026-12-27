import LeanNative.Transform.Decision.FoldScalarInit
import LeanNative.Transform.ScalarJoinArgs

/-! Decision records of `ScalarJoinArgs`: every join point is a site. The pass runs in rounds and asks at every
join again. A join counts as applied if some round took it apart; otherwise the last answer stands. -/

namespace LeanNative.Transform.Decision.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.ScalarJoinArgs
open LeanNative.Transform.FoldScalarInit (runtimeSetters)

instance : Explains Kept where
  code
    | .work => "declaration-too-large" | .fresh => "no-new-object" | .borrowed => "parameter-not-owned" | .long _ => "search-limit"
    | .names => "names-clash" | .unit => "unit-parameter" | .used => "still-used" | .prefix _ => stopped
  at? | .long at_ | .prefix at_ => some at_ | _ => none
  codes := ["declaration-too-large", "no-new-object", "parameter-not-owned", "search-limit", "names-clash", "unit-parameter",
    "still-used", stopped]
  code_mem r := by cases r <;> simp

mutual
def trace (fresh : VarId → Bool) (S : Splits) (n : Nat) : Code → (Code × Nat) × Log Kept
  | .letLit d t l k => let r := trace fresh S n k; ((.letLit d t l r.1.1, r.1.2), r.2)
  | .letOp d t op args k => let r := trace fresh S n k; ((.letOp d t op args r.1.1, r.1.2), r.2)
  | .alloc d tag os ss k => let r := trace fresh S n k; ((.alloc d tag os ss r.1.1, r.1.2), r.2)
  | .reuse d slot tag os ss k => let r := trace fresh S n k; ((.reuse d slot tag os ss r.1.1, r.1.2), r.2)
  | .rcInc x c k => let r := trace fresh S n k; ((.rcInc x c r.1.1, r.1.2), r.2)
  | .rcDec x c k => let r := trace fresh S n k; ((.rcDec x c r.1.1, r.1.2), r.2)
  | .call d t f args k => let r := trace fresh S n k; ((.call d t f args r.1.1, r.1.2), r.2)
  | .cases x as df =>
    let r := traceAlts fresh S n as
    let q := traceOpt fresh S r.1.2 df
    ((.cases x r.1.1 q.1.1, q.1.2), r.2 ++ q.2)
  | .jp j ps b k =>
    let v := divide fresh ps b k
    let r := trace fresh (S.set j v.toOption) n b
    let q := trace fresh (S.set j v.toOption) r.1.2 k
    let log := judged .join j v :: (r.2 ++ q.2)
    match v with
    | .ok s => ((.jp j s.kept (dropSteps s.steps.length r.1.1) q.1.1, q.1.2), log)
    | .error _ => ((.jp j ps r.1.1 q.1.1, q.1.2), log)
  | .jmp j args =>
    match S j with
    | some s => (jump s j args n, [])
    | none => ((.jmp j args, n), [])
  | .guard c f r =>
    let a := trace fresh S n f
    let b := trace fresh S a.1.2 r
    ((.guard c a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .ret x => ((.ret x, n), [])
  | .unreachable => ((.unreachable, n), [])
def traceAlts (fresh : VarId → Bool) (S : Splits) (n : Nat) :
    List (Alt Code) → (List (Alt Code) × Nat) × Log Kept
  | [] => (([], n), [])
  | .litAlt l b :: as =>
    let r := trace fresh S n b
    let q := traceAlts fresh S r.1.2 as
    ((.litAlt l r.1.1 :: q.1.1, q.1.2), r.2 ++ q.2)
  | .ctorAlt t os ss b :: as =>
    let r := trace fresh S n b
    let q := traceAlts fresh S r.1.2 as
    ((.ctorAlt t os ss r.1.1 :: q.1.1, q.1.2), r.2 ++ q.2)
def traceOpt (fresh : VarId → Bool) (S : Splits) (n : Nat) : Option Code → (Option Code × Nat) × Log Kept
  | none => ((none, n), [])
  | some b => let r := trace fresh S n b; ((some r.1.1, r.1.2), r.2)
end

mutual
theorem trace_fst (fresh : VarId → Bool) (S : Splits) (n : Nat) :
    ∀ c, (trace fresh S n c).1 = sink fresh S n c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => by simp only [trace, sink, trace_fst _ _ _ k]
  | .cases _ as df => by simp only [trace, sink, traceAlts_fst _ _ _ as, traceOpt_fst _ _ _ df]
  | .jp j ps b k => by
    simp only [trace, sink, split, trace_fst _ _ _ b, trace_fst _ _ _ k]
    cases divide fresh ps b k <;> rfl
  | .jmp j args => by simp only [trace, sink]; cases S j <;> rfl
  | .guard _ f r => by simp only [trace, sink, trace_fst _ _ _ f, trace_fst _ _ _ r]
  | .ret _ | .unreachable => by simp only [trace, sink]
theorem traceAlts_fst (fresh : VarId → Bool) (S : Splits) (n : Nat) :
    ∀ as, (traceAlts fresh S n as).1 = sinkAlts fresh S n as
  | [] => by simp only [traceAlts, sinkAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [traceAlts, sinkAlts, trace_fst _ _ _ b, traceAlts_fst _ _ _ as]
theorem traceOpt_fst (fresh : VarId → Bool) (S : Splits) (n : Nat) :
    ∀ o, (traceOpt fresh S n o).1 = sinkOpt fresh S n o
  | none => by simp only [traceOpt, sinkOpt]
  | some b => by simp only [traceOpt, sinkOpt, trace_fst _ _ _ b]
end

/-- The logs of two rounds. A round neither adds, removes nor moves a join, so they speak of the same joins in
the same order. -/
def merge : Log Kept → Log Kept → Log Kept
  | a :: as, b :: bs => (if a.why?.isNone then a else b) :: merge as bs
  | as, [] => as
  | [], bs => bs

def traceRounds : Nat → Decl → Decl × Log Kept
  | 0, d => (d, [])
  | n+1, d =>
    match findFresh d with
    | .error why => (d, (trace (fun _ => false) (fun _ => none) 0 d.body).2.map ({ · with why? := some why }))
    | .ok f =>
      let r := trace f.testBit (fun _ => none) (d.maxVar + 1) d.body
      if f = 0 then (d, r.2)
      else
        let s := traceRounds n { d with body := r.1.1 }
        (s.1, merge r.2 s.2)

theorem traceRounds_fst : ∀ n d, (traceRounds n d).1 = sinkDecls n d
  | 0, _ => rfl
  | n+1, d => by
    unfold traceRounds sinkDecls sinkDecl freshNames
    cases findFresh d with
    | error => rfl
    | ok f =>
      simp only [toOption_ok, Option.getD_some, trace_fst]
      by_cases h : f = 0
      · simp only [h, ite_true]
      · simp only [h, ite_false]; exact traceRounds_fst n _

/-- The stage ends with `FoldScalarInit`, whose records follow. -/
def traceModule (m : Module) : Module × List Record :=
  let r := overDecls (traceRounds rounds) m
  let s := overDecls (FoldScalarInit.traceDecl (runtimeSetters r.1.decls)) r.1
  (s.1, r.2 ++ s.2)

theorem traceModule_fst (m : Module) : (traceModule m).1 = factorModule m := by
  simp only [traceModule, overDecls_fst (traceRounds_fst rounds), overDecls_fst (FoldScalarInit.traceDecl_fst _)]
  rfl

end LeanNative.Transform.Decision.ScalarJoinArgs
