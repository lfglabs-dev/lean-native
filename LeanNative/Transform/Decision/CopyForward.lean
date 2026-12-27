import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.CopyForward

/-! Decision records of `CopyForward`: every `copy` is a site. -/

namespace LeanNative.Transform.Decision.CopyForward
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.CopyForward

instance : Explains Kept where
  code
    | .shape => "not-one-source" | .type => "source-type" | .target => "name-bound-again"
    | .source => "source-bound-again"
  codes := ["not-one-source", "source-type", "name-bound-again", "source-bound-again"]
  code_mem r := by cases r <;> simp

mutual
def trace (ts : Types) (σ : Rename) : Code → Code × Log Kept
  | .letLit d t l k => let r := trace ((d,t)::ts) σ k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k =>
    let log := if op = .copy then [judged .copy d (source ts d t k op args)] else []
    match source ts d t k op args with
    | .ok s => let r := trace ((d,t)::ts) (fun x => if x = d then σ s else σ x) k; (r.1, log ++ r.2)
    | .error _ => let r := trace ((d,t)::ts) σ k; (.letOp d t op (args.map σ) r.1, log ++ r.2)
  | .alloc d tag os ss k =>
    let r := trace ((d,.obj)::ts) σ k
    (.alloc d tag (os.map σ) (ss.map fun p => (σ p.1, p.2)) r.1, r.2)
  | .reuse d slot tag os ss k =>
    let r := trace ((d,.obj)::ts) σ k
    (.reuse d (σ slot) tag (os.map σ) (ss.map fun p => (σ p.1, p.2)) r.1, r.2)
  | .rcInc x n k => let r := trace ts σ k; (.rcInc (σ x) n r.1, r.2)
  | .rcDec x n k => let r := trace ts σ k; (.rcDec (σ x) n r.1, r.2)
  | .call d t f args k => let r := trace ((d,t)::ts) σ k; (.call d t f (args.map σ) r.1, r.2)
  | .cases x as df =>
    let a := traceAlts ts σ as; let b := traceOpt ts σ df
    (.cases (σ x) a.1 b.1, a.2 ++ b.2)
  | .jp i ps b k =>
    let a := trace (params ts ps) σ b; let r := trace ts σ k
    (.jp i ps a.1 r.1, a.2 ++ r.2)
  | .jmp i args => (.jmp i (args.map σ), [])
  | .guard c f r =>
    let a := trace ts σ f; let b := trace ts σ r
    (.guard (c.renameVars σ) a.1 b.1, a.2 ++ b.2)
  | .ret x => (.ret (σ x), [])
  | .unreachable => (.unreachable, [])
def traceAlts (ts : Types) (σ : Rename) : List (Alt Code) → List (Alt Code) × Log Kept
  | [] => ([], [])
  | .litAlt l b :: as =>
    let a := trace ts σ b; let r := traceAlts ts σ as
    (.litAlt l a.1 :: r.1, a.2 ++ r.2)
  | .ctorAlt t os ss b :: as =>
    let a := trace (fields ts os ss) σ b; let r := traceAlts ts σ as
    (.ctorAlt t os ss a.1 :: r.1, a.2 ++ r.2)
def traceOpt (ts : Types) (σ : Rename) : Option Code → Option Code × Log Kept
  | none => (none, [])
  | some b => let r := trace ts σ b; (some r.1, r.2)
end

mutual
theorem trace_fst (ts : Types) (σ : Rename) : ∀ c, (trace ts σ c).1 = forward ts σ c
  | .letLit .. | .alloc .. | .reuse .. | .rcInc .. | .rcDec .. | .call .. => by
    simp only [trace, forward, trace_fst]
  | .letOp d t op args k => by
    cases h : source ts d t k op args <;> simp only [trace, forward, candidate, h, toOption_ok, toOption_error, trace_fst]
  | .cases _ as df => by simp only [trace, forward, traceAlts_fst ts σ as, traceOpt_fst ts σ df]
  | .jp .. | .guard .. => by simp only [trace, forward, trace_fst]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, forward]
theorem traceAlts_fst (ts : Types) (σ : Rename) : ∀ as, (traceAlts ts σ as).1 = forwardAlts ts σ as
  | [] => by simp only [traceAlts, forwardAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [traceAlts, forwardAlts, trace_fst _ σ b, traceAlts_fst ts σ as]
theorem traceOpt_fst (ts : Types) (σ : Rename) : ∀ o, (traceOpt ts σ o).1 = forwardOpt ts σ o
  | none => by simp only [traceOpt, forwardOpt]
  | some b => by simp only [traceOpt, forwardOpt, trace_fst ts σ b]
end

def traceDecl (d : Decl) : Decl × Log Kept :=
  let r := trace (params [] d.params) id d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.CopyForward
