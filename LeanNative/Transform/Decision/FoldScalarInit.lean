import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.FoldScalarInit

/-! Decision records of `FoldScalarInit`: every `alloc` is a site. -/

namespace LeanNative.Transform.Decision.FoldScalarInit
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.FoldScalarInit

instance : Explains Kept where
  code
    | .start => "no-write-next" | .scalar => "no-scalar-field" | .fields => "too-many-fields" | .step _ => stopped
  at? | .step at_ => some at_ | _ => none
  codes := ["no-scalar-field", "too-many-fields", "no-write-next", stopped]
  code_mem r := by cases r <;> simp

/-- A window that fits has folded a write: `.ok` is an applied rewrite. -/
theorem fill_changes {free : List String} {d : VarId} {os : List VarId} {ss vs : Slots} {k body : Code}
    (h : fill free d os ss k = .ok (vs, body)) : body ≠ k := by
  unfold fill at h
  split at h
  · cases h
  rename_i hs
  repeat (split at h; · cases h)
  unfold startsWrite at hs
  split at hs
  · rw [gather.eq_def] at h
    split at h
    · rename_i heq _ _
      cases heq
      split at h
      · split at h
        · split at h <;> cases h
          intro e; cases e
        · cases h
      · cases h
    · simp only [localUse] at h
      split at h <;> rename_i hu
      · split at hu <;> cases hu
      · cases h
  · simp at hs

/-- What becomes of an allocation in front of the finished code `k`. -/
def judge (free : List String) (d : VarId) (tag : Nat) (os : List VarId) (ss : Slots) (k : Code) :
    Code × Decision Kept :=
  match fill free d os ss k with
  | .ok (vs, body) => (.alloc d tag os vs body, ⟨.record, d, none⟩)
  | .error why => (.alloc d tag os ss k, ⟨.record, d, some why⟩)

theorem judge_fst (free : List String) (d : VarId) (tag : Nat) (os : List VarId) (ss : Slots) (k : Code) :
    (judge free d tag os ss k).1 = window free d tag os ss k := by
  unfold judge window
  cases fill free d os ss k <;> rfl

mutual
def trace (free : List String) : Code → Code × Log Kept
  | .letLit d t l k => let r := trace free k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := trace free k; (.letOp d t op args r.1, r.2)
  | .alloc d tag os ss k =>
    let r := trace free k; let a := judge free d tag os ss r.1
    (a.1, a.2 :: r.2)
  | .reuse d slot tag os ss k =>
    let r := trace free k; (.reuse d slot tag os ss r.1, r.2)
  | .rcInc x n k => let r := trace free k; (.rcInc x n r.1, r.2)
  | .rcDec x n k => let r := trace free k; (.rcDec x n r.1, r.2)
  | .call d t f args k => let r := trace free k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let a := traceAlts free as; let b := traceOpt free df
    (.cases x a.1 b.1, a.2 ++ b.2)
  | .jp i ps b k =>
    let a := trace free b; let r := trace free k
    (.jp i ps a.1 r.1, a.2 ++ r.2)
  | .guard c f r =>
    let a := trace free f; let b := trace free r
    (.guard c a.1 b.1, a.2 ++ b.2)
  | .ret x => (.ret x, [])
  | .jmp i args => (.jmp i args, [])
  | .unreachable => (.unreachable, [])
def traceAlts (free : List String) : List (Alt Code) → List (Alt Code) × Log Kept
  | [] => ([], [])
  | .litAlt l b :: as =>
    let a := trace free b; let r := traceAlts free as
    (.litAlt l a.1 :: r.1, a.2 ++ r.2)
  | .ctorAlt t os ss b :: as =>
    let a := trace free b; let r := traceAlts free as
    (.ctorAlt t os ss a.1 :: r.1, a.2 ++ r.2)
def traceOpt (free : List String) : Option Code → Option Code × Log Kept
  | none => (none, [])
  | some b => let r := trace free b; (some r.1, r.2)
end

mutual
theorem trace_fst (free : List String) : ∀ c, (trace free c).1 = foldCode free c
  | .letLit .. | .letOp .. | .alloc .. | .reuse .. | .rcInc .. | .rcDec .. | .call .. => by
    simp only [trace, foldCode, judge_fst, trace_fst free]
  | .cases _ as df => by simp only [trace, foldCode, traceAlts_fst free as, traceOpt_fst free df]
  | .jp .. | .guard .. => by simp only [trace, foldCode, trace_fst free]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, foldCode]
theorem traceAlts_fst (free : List String) :
    ∀ as, (traceAlts free as).1 = foldAlts free as
  | [] => by simp only [traceAlts, foldAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [traceAlts, foldAlts, trace_fst free b, traceAlts_fst free as]
theorem traceOpt_fst (free : List String) :
    ∀ o, (traceOpt free o).1 = foldOpt free o
  | none => by simp only [traceOpt, foldOpt]
  | some b => by simp only [traceOpt, foldOpt, trace_fst free b]
end

def traceDecl (free : List String) (d : Decl) : Decl × Log Kept :=
  let r := trace free d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (free : List String) (d : Decl) : (traceDecl free d).1 = runDecl free d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.FoldScalarInit
