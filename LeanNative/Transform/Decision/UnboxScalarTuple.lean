import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.UnboxScalarTuple

/-! Decision records of `UnboxScalarTuple`: boxes, unboxes, field reads, allocations and empty releases.
The pass forgets a tuple at every call, release, reuse and join body. `Lost` remembers which of them it
was; it only feeds reasons, never a rewrite. -/

namespace LeanNative.Transform.Decision.UnboxScalarTuple
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.UnboxScalarTuple

inductive Cause where
  | call | release | reuse | join | rebound
  /-- A box that was never known, because its content is too wide. -/
  | wide (bits : Nat)
  deriving Repr, DecidableEq

abbrev Lost := List (VarId × Cause)

inductive Reason where
  | malformed
  | typeDiffers
  | tooWide (bits limit : Nat)
  | originUnknown
  | forgottenAtCall
  | forgottenAtRelease
  | forgottenAtReuse
  | forgottenAtJoin
  | forgottenAtRebinding
  | noSuchField (offset : Nat)
  | stillUsed
  | returned
  | passedToCall
  | passedToJoin
  | storedInObject
  | retained
  | releaseCount (count : Nat)
  | usedAfterRelease
  | readBeforeRelease
  | fieldReleasedFirst
  | nameRebound
  | sharedTest
  | callBeforeRelease
  | allocationBeforeRelease
  | branchBeforeRelease
  | retainBeforeRelease
  | noRelease
  deriving Repr, DecidableEq

instance : Explains Reason where
  code
    | .malformed => "malformed" | .typeDiffers => "type-differs" | .tooWide .. => "too-wide"
    | .originUnknown => "origin-unknown" | .forgottenAtCall => "forgotten-at-call"
    | .forgottenAtRelease => "forgotten-at-release" | .forgottenAtReuse => "forgotten-at-reuse"
    | .forgottenAtJoin => "forgotten-at-join" | .forgottenAtRebinding => "forgotten-at-rebinding"
    | .noSuchField _ => "no-such-field" | .stillUsed => "still-used" | .returned => "returned"
    | .passedToCall => "passed-to-call" | .passedToJoin => "passed-to-join"
    | .storedInObject => "stored-in-object" | .retained => "retained"
    | .releaseCount _ => "release-count" | .usedAfterRelease => "used-after-release"
    | .readBeforeRelease => "read-before-release" | .fieldReleasedFirst => "field-released-first"
    | .nameRebound => "name-rebound" | .sharedTest => "shared-test"
    | .callBeforeRelease => "call-before-release"
    | .allocationBeforeRelease => "allocation-before-release"
    | .branchBeforeRelease => "branch-before-release"
    | .retainBeforeRelease => "retain-before-release" | .noRelease => "no-release"
  refusal
    | .malformed | .originUnknown | .returned | .passedToCall | .passedToJoin
    | .storedInObject | .retained | .noRelease => false
    | _ => true
  numbers
    | .tooWide b l => [("bits", b), ("limit", l)] | .noSuchField o => [("offset", o)]
    | .releaseCount n => [("count", n)] | _ => []
  codes := [("malformed", false), ("type-differs", true), ("too-wide", true), ("origin-unknown", false),
    ("forgotten-at-call", true), ("forgotten-at-release", true), ("forgotten-at-reuse", true),
    ("forgotten-at-join", true), ("forgotten-at-rebinding", true), ("no-such-field", true),
    ("still-used", true), ("returned", false), ("passed-to-call", false), ("passed-to-join", false),
    ("stored-in-object", false), ("retained", false), ("release-count", true),
    ("used-after-release", true), ("read-before-release", true), ("field-released-first", true),
    ("name-rebound", true), ("shared-test", true), ("call-before-release", true),
    ("allocation-before-release", true), ("branch-before-release", true),
    ("retain-before-release", true), ("no-release", false)]
  code_mem r := by cases r <;> simp

/-- The boxes and tuples known in `u` and no longer in `v`. The names in `bound` are new ones: nothing was lost of them. -/
def lose (c : Cause) (bound : List VarId) (u v : UnboxEnv) (g : Lost) : Lost :=
  let names := fun (w : UnboxEnv) => w.boxedScalars.map (·.1) ++ w.localTuples.map (·.1)
  (((names u).filter fun x => !(names v).contains x).map (·, c) ++ g).filter fun p => !bound.contains p.1

def rebind (g : Lost) (u v : UnboxEnv) (x : VarId) : Lost := lose .rebound [x] u v g

/-- Why nothing is known of `x`. -/
def missing (g : Lost) (x : VarId) : Reason :=
  match g.lookup x with
    | none => .originUnknown
    | some .call => .forgottenAtCall
    | some .release => .forgottenAtRelease
    | some .reuse => .forgottenAtReuse
    | some .join => .forgottenAtJoin
    | some .rebound => .forgottenAtRebinding
    | some (.wide bits) => .tooWide bits 32

/-- Why `unbox s'` of `x` to a variable of type `s` stays. -/
def unboxStays (u : UnboxEnv) (g : Lost) (x : VarId) (s s' : ScalarTy) : Reason :=
  if s != s' then .malformed else if u.boxedScalars.any (·.1 == x) then .typeDiffers else missing g x

/-- Why a read of `x` at `offset` stays. `hit` tells for a scalar type whether a field of that type is there. -/
def readStays (u : UnboxEnv) (g : Lost) (x : VarId) (offset : Nat) (hit : ScalarTy → Bool) : Reason :=
  match u.localTuples.find? (·.1 == x) with
  | some (_, _, _, scalars) => if scalars.any (hit ·.2) then .typeDiffers else .noSuchField offset
  | none => missing g x

def orElse {α : Type} (o : Option α) (why : Reason) : Except Reason α :=
  match o with | some a => .ok a | none => .error why

/-- The first place in `c` where the object `t` is handed on. -/
def leaves (t : VarId) (c : Code) : Option Reason :=
  (steps [t] c).findSome? fun
    | .call _ _ _ args _ => if args.contains t then some .passedToCall else none
    | .alloc _ _ os _ _ | .reuse _ _ _ os _ _ => if os.contains t then some .storedInObject else none
    | .rcInc src _ _ => if src == t then some .retained else none
    | .jmp _ args => if args.contains t then some .passedToJoin else none
    | .ret src => if src == t then some .returned else none
    | _ => none

/-- Why the walk from the allocation of `t` stops at `c`: for `why` if `t` stays here and is released there or later. -/
def stop (t : VarId) (c : Code) (why : Reason) : Reason :=
  (leaves t c).getD <| if (steps [t] c).any fun | .rcDec x _ _ => x == t | _ => false then why else .noRelease

/-- `eliminateDeadTupleDrop?` with the reason for a refusal. -/
def explainDrop (t : VarId) (objs : List VarId) : Code → Except Reason Code
  | c@(.rcDec src n kRest) =>
    if src == t && n == 1 && !kRest.usesVar t then
      .ok (objs.foldr (fun oi acc => .rcDec oi 1 acc) kRest)
    else if src != t && !objs.contains src then
      (explainDrop t objs kRest).map (.rcDec src n)
    else .error (if src != t then stop t c .fieldReleasedFirst else if n != 1 then .releaseCount n else .usedAfterRelease)
  | c@(.letLit dst ty lit k) =>
    if dst == t || objs.contains dst then .error (stop t c .nameRebound)
    else (explainDrop t objs k).map (.letLit dst ty lit)
  | c@(.letOp dst ty op args k) =>
    if dst == t || objs.contains dst || args.contains t || op == .isShared then
      .error (stop t c <| if args.contains t then .readBeforeRelease
        else if op == .isShared then .sharedTest else .nameRebound)
    else (explainDrop t objs k).map (.letOp dst ty op args)
  | c => .error <| stop t c <| match c with
    | .call .. => .callBeforeRelease
    | .alloc .. | .reuse .. => .allocationBeforeRelease
    | .rcInc .. => .retainBeforeRelease
    | _ => .branchBeforeRelease

theorem map_toOption {ε α β : Type} (f : α → β) (e : Except ε α) :
    (e.map f).toOption = e.toOption.map f := by cases e <;> rfl

theorem explainDrop_eq (t : VarId) (objs : List VarId) :
    ∀ c, (explainDrop t objs c).toOption = eliminateDeadTupleDrop? t objs c
  | .rcDec .. | .letLit .. | .letOp .. => by
    simp only [explainDrop, eliminateDeadTupleDrop?]
    repeat' split
    all_goals first | rfl | rw [map_toOption, explainDrop_eq t objs]
  | .call .. | .alloc .. | .reuse .. | .rcInc .. | .cases .. | .jp .. | .guard .. | .jmp .. | .ret _
  | .unreachable => by simp [explainDrop, eliminateDeadTupleDrop?, Except.toOption]

/-- The site of an operation that has no form the pass rewrites. -/
def malformedSite (dst : VarId) : PrimOp → Log Reason
  | .box _ => [⟨.box, dst, some .malformed⟩]
  | .unbox _ => [⟨.unbox, dst, some .malformed⟩]
  | .projObj _ => [⟨.objField, dst, some .malformed⟩]
  | .projScalar .. => [⟨.scalarField, dst, some .malformed⟩]
  | _ => []

mutual
def traceAlt (u : UnboxEnv) (g : Lost) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl UnboxEnv.erase u
    let r := trace u' (lose .rebound (ob ++ sb.map Prod.fst) u u' g) body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt l body => let r := trace u g body; (.litAlt l r.1, r.2)

def traceAltList (u : UnboxEnv) (g : Lost) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest => let r := traceAlt u g a; let s := traceAltList u g rest; (r.1 :: s.1, r.2 ++ s.2)

def traceOpt (u : UnboxEnv) (g : Lost) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some d => let r := trace u g d; (some r.1, r.2)

def trace (u : UnboxEnv) (g : Lost) : Code → Code × Log Reason
  | .letLit dst ty lit k =>
    let r := trace (u.erase dst) (rebind g u (u.erase dst) dst) k; (.letLit dst ty lit r.1, r.2)
  | .letOp dst .obj (.box s) [src] k =>
    if s.bits ≤ 32 then
      let u' := u.bindBox dst s src
      let r := trace u' (rebind g u u' dst) k
      if !r.1.usesVar dst then (r.1, ⟨.box, dst, none⟩ :: r.2)
      else (.letOp dst .obj (.box s) [src] r.1, ⟨.box, dst, some ((leaves dst r.1).getD .stillUsed)⟩ :: r.2)
    else
      let r := trace (u.erase dst) ((dst, .wide s.bits) :: rebind g u (u.erase dst) dst) k
      (.letOp dst .obj (.box s) [src] r.1, ⟨.box, dst, some ((leaves dst r.1).getD (.tooWide s.bits 32))⟩ :: r.2)
  | .letOp dst (.scalar s) (.unbox s') [src] k =>
    let r := trace (u.erase dst) (rebind g u (u.erase dst) dst) k
    if s == s' && s.bits ≤ 32 then
      match u.lookupBox? src s with
      | some raw => (.letOp dst (.scalar s) .copy [raw] r.1, ⟨.unbox, dst, none⟩ :: r.2)
      | none =>
        (.letOp dst (.scalar s) (.unbox s') [src] r.1, ⟨.unbox, dst, some (unboxStays u g src s s')⟩ :: r.2)
    else
      (.letOp dst (.scalar s) (.unbox s') [src] r.1, ⟨.unbox, dst, some (unboxStays u g src s s')⟩ :: r.2)
  | .letOp dst .obj (.projObj idx) [src] k =>
    let r := trace (u.erase dst) (rebind g u (u.erase dst) dst) k
    match u.lookupObjField? src idx with
    | some field => (.letOp dst .obj .copy [field] r.1, ⟨.objField, dst, none⟩ :: r.2)
    | none =>
      (.letOp dst .obj (.projObj idx) [src] r.1,
        ⟨.objField, dst, some (readStays u g src idx fun _ => false)⟩ :: r.2)
  | .letOp dst (.scalar s) (.projScalar off s') [src] k =>
    let r := trace (u.erase dst) (rebind g u (u.erase dst) dst) k
    if s == s' then
      match u.lookupScalarField? src off s with
      | some field => (.letOp dst (.scalar s) .copy [field] r.1, ⟨.scalarField, dst, none⟩ :: r.2)
      | none =>
        (.letOp dst (.scalar s) (.projScalar off s') [src] r.1,
          ⟨.scalarField, dst, some (readStays u g src off fun t => (u.lookupScalarField? src off t).isSome)⟩ :: r.2)
    else
      (.letOp dst (.scalar s) (.projScalar off s') [src] r.1, ⟨.scalarField, dst, some .malformed⟩ :: r.2)
  | .letOp dst ty op args k =>
    let r := trace (u.erase dst) (rebind g u (u.erase dst) dst) k
    (.letOp dst ty op args r.1, malformedSite dst op ++ r.2)
  | .alloc dst tag objs scalars k =>
    let u' := u.bindTuple dst tag objs scalars
    let r := trace u' (rebind g u u' dst) k
    let v := explainDrop dst objs r.1
    (match v with | .ok k' => k' | .error _ => .alloc dst tag objs scalars r.1,
      judged .tuple dst v :: r.2)
  | .reuse dst slot tag objs scalars k =>
    let uCleared := { (u.erase slot) with localTuples := [] }
    let u' := uCleared.bindTuple dst tag objs scalars
    let r := trace u' (lose .reuse [dst] u u' g) k
    (.reuse dst slot tag objs scalars r.1, r.2)
  | .rcInc src n k => let r := trace u g k; (.rcInc src n r.1, r.2)
  | .rcDec src n k =>
    if n == 0 then let r := trace u g k; (r.1, ⟨.release, src, none⟩ :: r.2)
    else
      let u' := { (u.erase src) with localTuples := [] }
      let r := trace u' (lose .release [] u u' g) k
      (.rcDec src n r.1, r.2)
  | .call dst ty fn args k =>
    let u' := { (args.foldl UnboxEnv.erase (u.erase dst)) with localTuples := [] }
    let r := trace u' (lose .call [dst] u u' g) k
    (.call dst ty fn args r.1, r.2)
  | .cases scrut alts default? =>
    let a := traceAltList u g alts; let b := traceOpt u g default?
    (.cases scrut a.1 b.1, a.2 ++ b.2)
  | .jp id params body k =>
    let uBody := { (params.foldl (fun acc p => acc.erase p.id) u) with localTuples := [] }
    let a := trace uBody (lose .join (params.map (·.id)) u uBody g) body
    let r := trace u g k
    (.jp id params a.1 r.1, a.2 ++ r.2)
  | .jmp id args => (.jmp id args, [])
  | .guard cond fast ref =>
    let a := trace u g fast; let b := trace u g ref
    (.guard cond a.1 b.1, a.2 ++ b.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem traceAlt_fst (u : UnboxEnv) (g : Lost) : ∀ a, (traceAlt u g a).1 = unboxAlt u a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, unboxAlt, trace_fst _ _ b]
theorem traceAltList_fst (u : UnboxEnv) (g : Lost) : ∀ as, (traceAltList u g as).1 = unboxAltList u as
  | [] => by simp only [traceAltList, unboxAltList]
  | a :: as => by simp only [traceAltList, unboxAltList, traceAlt_fst u g a, traceAltList_fst u g as]
theorem traceOpt_fst (u : UnboxEnv) (g : Lost) : ∀ o, (traceOpt u g o).1 = unboxOpt u o
  | none => by simp only [traceOpt, unboxOpt]
  | some b => by simp only [traceOpt, unboxOpt, trace_fst u g b]
theorem trace_fst (u : UnboxEnv) (g : Lost) : ∀ c, (trace u g c).1 = unboxCode u c
  | .letOp dst ty op args k => by
    have ih := fun u g => trace_fst u g k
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
    simp only [trace, unboxCode, trace_fst _ _ k, ← explainDrop_eq]
    cases explainDrop dst objs (unboxCode (u.bindTuple dst tag objs scalars) k) <;> rfl
  | .rcDec src n k => by
    simp only [trace, unboxCode]
    split <;> simp only [trace_fst _ _ k]
  | .letLit _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .call _ _ _ _ k => by
    simp only [trace, unboxCode, trace_fst _ _ k]
  | .cases _ as df => by simp only [trace, unboxCode, traceAltList_fst u g as, traceOpt_fst u g df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, unboxCode, trace_fst _ _ b, trace_fst _ _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, unboxCode]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace {} [] d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.UnboxScalarTuple
