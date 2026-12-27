import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.SignedDivBranch

/-! Decision records of `SignedDivBranch`: every signed division and remainder is a site. -/

namespace LeanNative.Transform.Decision.SignedDivBranch
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SignedDivBranch

inductive Reason where
  /-- The divisor is bound to a literal other than zero: LLVM sees that no test is needed. -/
  | nonzeroLiteral

instance : Explains Reason where
  code | .nonzeroLiteral => "divisor-is-a-nonzero-literal"
  codes := ["divisor-is-a-nonzero-literal"]
  code_mem r := by cases r; simp

def judge (nz : List VarId) (d : VarId) (op : PrimOp) (args : List VarId) : Log Reason :=
  match op, args with
  | .srem _, [_, b] | .sdiv _, [_, b] => [⟨.word, d, if nz.contains b then some .nonzeroLiteral else none⟩]
  | _, _ => []

/-- The record says "applied" exactly where the pass changes the instruction. -/
theorem judge_applied (j : JoinPointId) (y : VarId) (nz : List VarId) (d : VarId) (t : LNIRType) (op : PrimOp)
    (args : List VarId) (k : Code) :
    (∃ r ∈ judge nz d op args, r.why?.isNone) ↔ letOp j y nz d t op args k ≠ .letOp d t op args k := by
  unfold judge letOp
  split
  · rename_i b; by_cases h : b ∈ nz <;> simp [split, h]
  · rename_i b; by_cases h : b ∈ nz <;> simp [split, h]
  · rename_i h₁ h₂
    split
    · exact (h₁ _ _ _ rfl rfl).elim
    · exact (h₂ _ _ _ rfl rfl).elim
    · simp

mutual
def trace (j : JoinPointId) (y : VarId) (nz : List VarId) : Code → Code × Log Reason
  | .letLit d t l k =>
    let r := trace j y (if nonzero l then d :: nz else nz.filter (· != d)) k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k =>
    let r := trace j y (nz.filter (· != d)) k; (letOp j y nz d t op args r.1, judge nz d op args ++ r.2)
  | .alloc d tag os ss k => let r := trace j y nz k; (.alloc d tag os ss r.1, r.2)
  | .reuse d slot tag os ss k => let r := trace j y nz k; (.reuse d slot tag os ss r.1, r.2)
  | .rcInc x n k => let r := trace j y nz k; (.rcInc x n r.1, r.2)
  | .rcDec x n k => let r := trace j y nz k; (.rcDec x n r.1, r.2)
  | .call d t f args k => let r := trace j y nz k; (.call d t f args r.1, r.2)
  | .cases x as df => let a := traceAlts j y nz as; let b := traceOpt j y nz df; (.cases x a.1 b.1, a.2 ++ b.2)
  | .jp i ps b k => let a := trace j y nz b; let r := trace j y nz k; (.jp i ps a.1 r.1, a.2 ++ r.2)
  | .guard c f r => let a := trace j y nz f; let b := trace j y nz r; (.guard c a.1 b.1, a.2 ++ b.2)
  | .ret x => (.ret x, [])
  | .jmp i args => (.jmp i args, [])
  | .unreachable => (.unreachable, [])
def traceAlts (j : JoinPointId) (y : VarId) (nz : List VarId) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | .litAlt l b :: as => let a := trace j y nz b; let r := traceAlts j y nz as; (.litAlt l a.1 :: r.1, a.2 ++ r.2)
  | .ctorAlt t os ss b :: as =>
    let a := trace j y nz b; let r := traceAlts j y nz as; (.ctorAlt t os ss a.1 :: r.1, a.2 ++ r.2)
def traceOpt (j : JoinPointId) (y : VarId) (nz : List VarId) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some b => let r := trace j y nz b; (some r.1, r.2)
end

mutual
theorem trace_fst (j : JoinPointId) (y : VarId) (nz : List VarId) : ∀ c, (trace j y nz c).1 = go j y nz c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => by simp only [trace, go, trace_fst _ _ _ k]
  | .cases _ as df => by simp only [trace, go, traceAlts_fst _ _ _ as, traceOpt_fst _ _ _ df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, go, trace_fst _ _ _ b, trace_fst _ _ _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, go]
theorem traceAlts_fst (j : JoinPointId) (y : VarId) (nz : List VarId) : ∀ as, (traceAlts j y nz as).1 = goAlts j y nz as
  | [] => by simp only [traceAlts, goAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [traceAlts, goAlts, trace_fst _ _ _ b, traceAlts_fst _ _ _ as]
theorem traceOpt_fst (j : JoinPointId) (y : VarId) (nz : List VarId) : ∀ o, (traceOpt j y nz o).1 = goOpt j y nz o
  | none => by simp only [traceOpt, goOpt]
  | some b => by simp only [traceOpt, goOpt, trace_fst _ _ _ b]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace (d.body.maxJp + 1) (d.maxVar + 1) [] d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.SignedDivBranch
