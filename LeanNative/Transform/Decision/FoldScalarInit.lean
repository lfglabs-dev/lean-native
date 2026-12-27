import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.FoldScalarInit

/-! Decision records of the shared `foldCode` traversal and of `FoldScalarInit`: every `alloc` is a site. -/

namespace LeanNative.Transform.Decision.FoldScalarInit
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.FoldScalarInit
open LeanNative.Transform (CopyForward.params CopyForward.fields CopyForward.bindsVar)

/-! ## The traversal shared with `ScalarJoinArgs` -/

/-- A `Rule` that also says what it decided. -/
structure Judge (ρ : Type) where
  alloc : Facts → VarId → Nat → List VarId → Slots → Code → Code × Log ρ :=
    fun _ d tag os ss k => (.alloc d tag os ss k, [])
  join : Facts → JoinPointId → List Param → Code → Code → Code × Log ρ :=
    fun _ i ps b k => (.jp i ps b k, [])

/-- The rule a `Judge` carries out. -/
def Judge.rule {ρ : Type} (j : Judge ρ) : Rule where
  alloc ts d tag os ss k := (j.alloc ts d tag os ss k).1
  join ts i ps b k := (j.join ts i ps b k).1

mutual
def trace {ρ : Type} (j : Judge ρ) (ts : Facts) : Code → Code × Log ρ
  | .letLit d t l k => let r := trace j ((d,t,isZero t l)::ts) k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := trace j ((d,t,false)::ts) k; (.letOp d t op args r.1, r.2)
  | .alloc d tag os ss k =>
    let r := trace j ((d,.obj,false)::ts) k; let a := j.alloc ts d tag os ss r.1
    (a.1, a.2 ++ r.2)
  | .reuse d slot tag os ss k =>
    let r := trace j ((d,.obj,false)::ts) k; (.reuse d slot tag os ss r.1, r.2)
  | .rcInc x n k => let r := trace j ts k; (.rcInc x n r.1, r.2)
  | .rcDec x n k => let r := trace j ts k; (.rcDec x n r.1, r.2)
  | .call d t f args k => let r := trace j ((d,t,false)::ts) k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let a := traceAlts j ts as; let b := traceOpt j ts df
    (.cases x a.1 b.1, a.2 ++ b.2)
  | .jp i ps b k =>
    let a := trace j (extend ts (CopyForward.params [] ps)) b; let r := trace j ts k
    let v := j.join ts i ps a.1 r.1
    (v.1, v.2 ++ a.2 ++ r.2)
  | .guard c f r =>
    let a := trace j ts f; let b := trace j ts r
    (.guard c a.1 b.1, a.2 ++ b.2)
  | .ret x => (.ret x, [])
  | .jmp i args => (.jmp i args, [])
  | .unreachable => (.unreachable, [])
def traceAlts {ρ : Type} (j : Judge ρ) (ts : Facts) : List (Alt Code) → List (Alt Code) × Log ρ
  | [] => ([], [])
  | .litAlt l b :: as =>
    let a := trace j ts b; let r := traceAlts j ts as
    (.litAlt l a.1 :: r.1, a.2 ++ r.2)
  | .ctorAlt t os ss b :: as =>
    let a := trace j (extend ts (CopyForward.fields [] os ss)) b; let r := traceAlts j ts as
    (.ctorAlt t os ss a.1 :: r.1, a.2 ++ r.2)
def traceOpt {ρ : Type} (j : Judge ρ) (ts : Facts) : Option Code → Option Code × Log ρ
  | none => (none, [])
  | some b => let r := trace j ts b; (some r.1, r.2)
end

mutual
theorem trace_fst {ρ : Type} (j : Judge ρ) (ts : Facts) : ∀ c, (trace j ts c).1 = foldCode j.rule ts c
  | .letLit .. | .letOp .. | .alloc .. | .reuse .. | .rcInc .. | .rcDec .. | .call .. => by
    simp only [trace, foldCode, Judge.rule, trace_fst j]
  | .cases _ as df => by simp only [trace, foldCode, traceAlts_fst j ts as, traceOpt_fst j ts df]
  | .jp .. | .guard .. => by simp only [trace, foldCode, Judge.rule, trace_fst j]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, foldCode]
theorem traceAlts_fst {ρ : Type} (j : Judge ρ) (ts : Facts) :
    ∀ as, (traceAlts j ts as).1 = foldAlts j.rule ts as
  | [] => by simp only [traceAlts, foldAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [traceAlts, foldAlts, trace_fst j _ b, traceAlts_fst j ts as]
theorem traceOpt_fst {ρ : Type} (j : Judge ρ) (ts : Facts) :
    ∀ o, (traceOpt j ts o).1 = foldOpt j.rule ts o
  | none => by simp only [traceOpt, foldOpt]
  | some b => by simp only [traceOpt, foldOpt, trace_fst j ts b]
end

def judgeDecl {ρ : Type} (j : Decl → Judge ρ) (d : Decl) : Decl × Log ρ :=
  let r := trace (j d) (extend [] (CopyForward.params [] d.params)) d.body
  ({ d with body := r.1 }, r.2)

theorem judgeDecl_fst {ρ : Type} {j : Decl → Judge ρ} {rules : Decl → Rule}
    (h : ∀ d, (j d).rule = rules d) (d : Decl) : (judgeDecl j d).1 = applyDecl rules d := by
  simp only [judgeDecl, applyDecl, trace_fst, h]

/-! ## The initialisation window -/

inductive Reason where
  | noScalars
  | objectFields (count : Nat)
  | noSetter
  | targetRebound
  | writesStop (byte : Nat)
  | otherTarget
  | wrongSetter
  | setterRedefined
  | wrongOffset (expected found : Nat)
  | misaligned (byte size : Nat)
  | defaultNotZero
  | valueTypeUnknown
  | nameReused
  | usedOtherwise
  deriving Repr, DecidableEq

instance : Explains Reason where
  code
    | .noScalars => "no-scalar-fields" | .objectFields _ => "object-fields" | .noSetter => "no-setter-follows"
    | .targetRebound => "target-rebound" | .writesStop _ => "writes-stop-early"
    | .otherTarget => "setter-for-another-object" | .wrongSetter => "setter-of-another-type"
    | .setterRedefined => "setter-redefined" | .wrongOffset .. => "setter-out-of-order"
    | .misaligned .. => "field-not-aligned"
    | .defaultNotZero => "default-not-zero" | .valueTypeUnknown => "value-type-unknown"
    | .nameReused => "name-reused" | .usedOtherwise => "object-used-otherwise"
  refusal | .noScalars | .objectFields _ | .noSetter => false | _ => true
  numbers
    | .objectFields n => [("fields", n)] | .writesStop n => [("byte", n)]
    | .wrongOffset e f => [("expected", e), ("found", f)] | .misaligned b s => [("byte", b), ("size", s)]
    | _ => []
  codes := [("no-scalar-fields", false), ("object-fields", false), ("no-setter-follows", false),
    ("target-rebound", true), ("writes-stop-early", true), ("setter-for-another-object", true),
    ("setter-of-another-type", true), ("setter-redefined", true), ("setter-out-of-order", true),
    ("field-not-aligned", true),
    ("default-not-zero", true), ("value-type-unknown", true), ("name-reused", true),
    ("object-used-otherwise", true)]
  code_mem r := by cases r <;> simp

/-- The runtime functions that write a scalar field, those the pass does not fold included. -/
def isSetter (fn : String) : Bool := fn.startsWith "lean_native_rt_ctor_set_u"

/-- The requirements of one step of `collect`. A call that sets no field at the offset just bound is no setter
out of place: the writes stop there. -/
def stepNeeds (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId)
    (z : VarId) (s : ScalarTy) (i : VarId) (off : BitVec 64) (r : VarId) (fn : String)
    (a b x : VarId) (k : Code) : List (Bool × Reason) :=
  let ofSetter why := if isSetter fn && b == i then why else .writesStop pos
  [ (a = d, ofSetter .otherTarget), (shim s = some fn, ofSetter .wrongSetter), (b = i, .writesStop pos)
  , ((ds.find? (·.name == fn)).isNone, .setterRedefined)
  , (off.toNat = pos ∧ (ScalarTy.i32.clamp off).toNat = pos, .wrongOffset pos off.toNat)
  , (pos % s.byteSize = 0, .misaligned pos s.byteSize)
  , (known ts z s true, .defaultNotZero), (known ts x s false, .valueTypeUnknown)
  , (i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ i ∉ bound ∧ r ∉ bound ∧ i ≠ r ∧
      ts.any (fun p => p.1 == i || p.1 == r) = false ∧ k.usesVar r = false ∧ k.usesVar i = false ∧
      CopyForward.bindsVar k r = false ∧ CopyForward.bindsVar k i = false ∧
      CopyForward.bindsVar k x = false, .nameReused) ]

/-- `collect` with the reason for a stop. -/
def explain (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId) :
    Slots → Code → Except Reason (Slots × Code)
  | [], k => if localUse d k then .ok ([], k) else .error .usedOtherwise
  | (z,s)::ss, .letLit i (.scalar .i32) (.word .i32 off) (.call r .unit fn [a,b,x] k) =>
    match firstFailed (stepNeeds ds ts d pos bound z s i off r fn a b x k) with
    | some why => .error why
    | none =>
      match explain ds ts d (pos + s.byteSize) (r::i::bound) ss k with
      | .ok (vs, body) => .ok ((x,s)::vs,
          .letLit i (.scalar .i32) (.word .i32 off) (.letLit r .unit .unit body))
      | .error why => .error why
  | _, _ => .error (.writesStop pos)

theorem stepNeeds_iff (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId)
    (z : VarId) (s : ScalarTy) (i : VarId) (off : BitVec 64) (r : VarId) (fn : String)
    (a b x : VarId) (k : Code) :
    firstFailed (stepNeeds ds ts d pos bound z s i off r fn a b x k) = none ↔
      (a = d ∧ b = i ∧ i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ i ∉ bound ∧ r ∉ bound ∧ shim s = some fn ∧
        ds.find? (·.name == fn) = none ∧ (ScalarTy.i32.clamp off).toNat = pos ∧
        off.toNat = pos ∧ pos % s.byteSize = 0 ∧ safeStep ts z i r x s k) := by
  rw [firstFailed_eq_none]
  simp only [stepNeeds, safeStep, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, decide_eq_true_eq, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true', bne_iff_ne]
  constructor <;> (intro h; simp only [h, and_true, not_false_eq_true, ne_eq]; try simp [h])

theorem explain_eq (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId)
    (ss : Slots) (k : Code) :
    (explain ds ts d pos bound ss k).toOption = collect ds ts d pos bound ss k := by
  induction pos, bound, ss, k using explain.induct ds ts d with
  | case1 | case2 => simp_all [explain, collect, Except.toOption]
  | case3 pos bound z s ss i off r fn a b x k why h =>
    have hn := mt (stepNeeds_iff ds ts d pos bound z s i off r fn a b x k).2 (by simp [h])
    simp only [explain, collect, h, ite_eq_right hn, Except.toOption]
  | case4 pos bound z s ss i off r fn a b x k h vs body he ih =>
    have hp := (stepNeeds_iff ds ts d pos bound z s i off r fn a b x k).1 h
    simp only [explain, collect, h, ite_eq_left hp, ← ih, he, Except.toOption]
  | case5 pos bound z s ss i off r fn a b x k h why he ih =>
    have hp := (stepNeeds_iff ds ts d pos bound z s i off r fn a b x k).1 h
    simp only [explain, collect, h, ite_eq_left hp, ← ih, he, Except.toOption]
  | case6 => simp_all [explain, collect, Except.toOption]

def windowNeeds (ts : Facts) (d : VarId) (os : List VarId) (ss : Slots) (k : Code) : List (Bool × Reason) :=
  [ (!ss.isEmpty, .noScalars), (os = [], .objectFields os.length)
  , (!ts.any (·.1 == d) && !CopyForward.bindsVar k d, .targetRebound) ]

theorem windowNeeds_iff (ts : Facts) (d : VarId) (os : List VarId) (ss : Slots) (k : Code) :
    firstFailed (windowNeeds ts d os ss k) = none ↔
      (os = [] ∧ !ss.isEmpty ∧ !ts.any (·.1 == d) ∧ !CopyForward.bindsVar k d) := by
  rw [firstFailed_eq_none]
  simp only [windowNeeds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, decide_eq_true_eq, Bool.and_eq_true]
  exact and_left_comm

def judgeWindow (ds : List Decl) (ts : Facts) (d : VarId) (os : List VarId) (ss : Slots) (k : Code) :
    Except Reason (Slots × Code) :=
  match firstFailed (windowNeeds ts d os ss k) with
  | some why => .error why
  | none => explain ds ts d 0 [d] ss k

/-- A condition stops the pass only at a record that some setter writes to. -/
def orNoSetter (d : VarId) (k : Code) (why : Reason) : Reason :=
  let written := (steps [d] k).any fun
    | .call _ .unit fn (a :: _) _ => isSetter fn && a == d
    | _ => false
  if Explains.refusal why && !written then .noSetter else why

def judge (ds : List Decl) : Judge Reason where
  alloc ts d tag os ss k :=
    let v := judgeWindow ds ts d os ss k
    (match v with | .ok (vs, body) => .alloc d tag [] vs body | .error _ => .alloc d tag os ss k,
      [judged .record d (v.mapError (orNoSetter d k))])

theorem judge_rule (ds : List Decl) (d : Decl) : (judge ds).rule = initRule ds d := by
  simp only [Judge.rule, judge, initRule, Rule.mk.injEq, and_true]
  funext ts d tag os ss k
  have hn := windowNeeds_iff ts d os ss k
  simp only [window, ← explain_eq, judgeWindow]
  cases h : firstFailed (windowNeeds ts d os ss k) with
  | some why => rw [ite_eq_right (mt hn.2 (by simp [h]))]
  | none =>
    rw [ite_eq_left (hn.1 h)]
    cases explain ds ts d 0 [d] ss k <;> rfl

def traceDecl (ds : List Decl) (d : Decl) : Decl × Log Reason := judgeDecl (fun _ => judge ds) d

theorem traceDecl_fst (ds : List Decl) (d : Decl) : (traceDecl ds d).1 = runDecl ds d :=
  judgeDecl_fst (judge_rule ds) d

end LeanNative.Transform.Decision.FoldScalarInit
