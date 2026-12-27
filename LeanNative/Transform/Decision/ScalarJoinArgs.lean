import LeanNative.Transform.Decision.FoldScalarInit
import LeanNative.Transform.ScalarJoinArgs

/-! Decision records of `ScalarJoinArgs`: every join point is a site. -/

namespace LeanNative.Transform.Decision.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.FoldScalarInit LeanNative.Transform.ScalarJoinArgs
open LeanNative.Transform.Decision.FoldScalarInit (Judge judgeDecl judgeDecl_fst)

inductive Reason where
  | paramCount (count : Nat)
  | noPairBuilt
  | pairNotPassed
  | notOwnedObject
  | duplicateBinders
  | paramInScope
  | paramReadByEntry
  | fieldOrder (first second : Nat)
  | bodyNotLinear
  | usedOtherwise
  | bodyReadsArmLocal
  /-- Some path of the entry does not build the same two scalars and jump at once. -/
  | pathNotDirect
  deriving Repr, DecidableEq

instance : Explains Reason where
  code
    | .paramCount _ => "parameter-count" | .noPairBuilt => "no-scalar-pair-built"
    | .pairNotPassed => "scalar-pair-not-passed"
    | .notOwnedObject => "parameter-not-owned-object" | .duplicateBinders => "duplicate-binders"
    | .paramInScope => "parameter-already-in-scope" | .paramReadByEntry => "parameter-read-by-entry"
    | .fieldOrder .. => "field-size-order" | .bodyNotLinear => "body-not-linear"
    | .usedOtherwise => "object-used-otherwise" | .bodyReadsArmLocal => "body-reads-arm-local"
    | .pathNotDirect => "entry-path-not-direct"
  refusal | .paramCount _ | .noPairBuilt | .pairNotPassed | .notOwnedObject => false | _ => true
  numbers
    | .paramCount n => [("parameters", n)] | .fieldOrder a b => [("first", a), ("second", b)] | _ => []
  codes := [("parameter-count", false), ("no-scalar-pair-built", false),
    ("scalar-pair-not-passed", false),
    ("parameter-not-owned-object", false), ("duplicate-binders", true),
    ("parameter-already-in-scope", true), ("parameter-read-by-entry", true), ("field-size-order", true),
    ("body-not-linear", true), ("object-used-otherwise", true), ("body-reads-arm-local", true),
    ("entry-path-not-direct", true)]
  code_mem r := by cases r <;> simp

def needs (n : VarId) (ts : Facts) (p : Param) (l : Layout) (b k : Code) : List (Bool × Reason) :=
  [ (p.ty = .obj ∧ p.borrow = false, .notOwnedObject), (!ts.any (·.1 == p.id), .paramInScope)
  , (!k.usesVar p.id, .paramReadByEntry)
  , (l.first.byteSize % l.second.byteSize = 0, .fieldOrder l.first.byteSize l.second.byteSize)
  , (linear n b, .bodyNotLinear), (consumer l p.id b, .usedOtherwise)
  , (inScope (p.id :: ts.map Prod.fst) b, .bodyReadsArmLocal) ]

/-- `factor` with the reason for a refusal. -/
def explain (ds : List Decl) (base : Nat) (ts : Facts) (j : JoinPointId) (ps : List Param) (b k : Code) :
    Except Reason Code :=
  match ps, layout k with
  | [p], some l =>
    let n := base + 2 * p.id
    match firstFailed (needs n ts p l b k) with
    | some why => .error why
    | none =>
      match edges ds l j ts k with
      | some k' => .ok (.jp j (l.params n) (.alloc p.id l.tag [] (l.slots n (n+1)) b) k')
      | none => .error .pathNotDirect
  | [_], none => .error .pathNotDirect
  | ps, _ => .error (.paramCount ps.length)

theorem needs_iff (n : VarId) (ts : Facts) (p : Param) (l : Layout) (b k : Code) :
    firstFailed (needs n ts p l b k) = none ↔
      (p.ty = .obj ∧ p.borrow = false ∧ !ts.any (·.1 == p.id) ∧ !k.usesVar p.id ∧
        l.first.byteSize % l.second.byteSize = 0 ∧ linear n b ∧ consumer l p.id b ∧
        inScope (p.id :: ts.map Prod.fst) b) := by
  rw [firstFailed_eq_none]
  simp only [needs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    decide_eq_true_eq, and_assoc]

theorem explain_eq (ds : List Decl) (base : Nat) (ts : Facts) (j : JoinPointId) (ps : List Param)
    (b k : Code) :
    (explain ds base ts j ps b k).toOption.getD (.jp j ps b k) = factor ds base ts j ps b k := by
  rcases ps with _ | ⟨p, _ | ⟨q, qs⟩⟩
  · simp [explain, factor, Except.toOption]
  · cases hl : layout k with
    | none => simp [explain, factor, hl, Except.toOption]
    | some l =>
      have hn := needs_iff (base + 2 * p.id) ts p l b k
      cases h : firstFailed (needs (base + 2 * p.id) ts p l b k) with
      | some why =>
        simp only [explain, factor, hl, h]
        rw [ite_eq_right (mt hn.2 (by simp [h]))]; rfl
      | none =>
        simp only [explain, factor, hl, h]
        rw [ite_eq_left (hn.1 h)]
        cases edges ds l j ts k <;> rfl
  · simp [explain, factor, Except.toOption]

/-- A condition stops the pass only at a join that some path of the entry gives a pair it built. -/
def orNoPair (j : JoinPointId) (k : Code) (why : Reason) : Reason :=
  let passed := (steps [] k).filterMap fun
    | .alloc x _ [] [_, _] k => some ((steps [x] k).any fun | .jmp i args => i == j && args.contains x | _ => false)
    | _ => none
  if !Explains.refusal why || passed.contains true then why
  else if passed.isEmpty then .noPairBuilt else .pairNotPassed

def judge (ds : List Decl) (d : Decl) : Judge Reason :=
  if (d.params.map Param.id ++ CopyForward.binders d.body).Nodup then
    { join := fun ts j ps b k =>
        let v := explain ds (d.maxVar + 1) ts j ps b k
        (v.toOption.getD (.jp j ps b k), [judged .join j (v.mapError (orNoPair j k))]) }
  else
    { join := fun ts j ps b k =>
        let why := match explain ds (d.maxVar + 1) ts j ps b k |>.mapError (orNoPair j k) with
          | .error why => if Explains.refusal why then .duplicateBinders else why
          | .ok _ => .duplicateBinders
        (.jp j ps b k, [⟨.join, j, some why⟩]) }

theorem judge_rule (ds : List Decl) (d : Decl) : (judge ds d).rule = rules ds d := by
  simp only [judge, rules]
  split
  · simp only [Judge.rule, explain_eq]
  · rfl

def traceDecl (ds : List Decl) (d : Decl) : Decl × Log Reason := judgeDecl (judge ds) d

theorem traceDecl_fst (ds : List Decl) (d : Decl) : (traceDecl ds d).1 = applyDecl (rules ds) d :=
  judgeDecl_fst (judge_rule ds) d

end LeanNative.Transform.Decision.ScalarJoinArgs
