import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.PerceusReuse

/-! Decision records of `PerceusReuse`: every `rcInc` and every `rcDec` is a site. -/

namespace LeanNative.Transform.Decision.PerceusReuse
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.PerceusReuse

inductive Reason where
  | noRelease
  | otherReleaseFirst
  | releaseSmaller (retained released : Nat)
  | takenByReuse
  | sharedTest
  | callBeforeRelease
  | allocationBeforeRelease
  | retainBeforeRelease
  | branchBeforeRelease
  | noAllocationFollows
  | releaseCount (count : Nat)
  | slotNotObject
  | slotIsField
  deriving Repr, DecidableEq

instance : Explains Reason where
  code
    | .noRelease => "no-release" | .otherReleaseFirst => "other-release-first"
    | .releaseSmaller .. => "release-smaller" | .takenByReuse => "taken-by-reuse"
    | .sharedTest => "shared-test" | .callBeforeRelease => "call-before-release"
    | .allocationBeforeRelease => "allocation-before-release"
    | .retainBeforeRelease => "retain-before-release" | .branchBeforeRelease => "branch-before-release"
    | .noAllocationFollows => "no-allocation-follows" | .releaseCount _ => "release-count"
    | .slotNotObject => "slot-not-object" | .slotIsField => "slot-is-field"
  refusal | .noRelease | .noAllocationFollows => false | _ => true
  numbers
    | .releaseSmaller a b => [("retained", a), ("released", b)] | .releaseCount n => [("count", n)]
    | _ => []
  codes := [("no-release", false), ("other-release-first", true), ("release-smaller", true),
    ("taken-by-reuse", true), ("shared-test", true), ("call-before-release", true),
    ("allocation-before-release", true), ("retain-before-release", true),
    ("branch-before-release", true), ("no-allocation-follows", false), ("release-count", true),
    ("slot-not-object", true), ("slot-is-field", true)]
  code_mem r := by cases r <;> simp

/-- Why the walk from a retain of `x` stops at `c`: for `why` if `x` is released there or later, or its cell is reused. -/
def stop (x : VarId) (c : Code) (why : Reason) : Reason :=
  if (steps [x] c).any fun | .rcDec y _ _ | .reuse _ y _ _ _ _ => y == x | _ => false then why else .noRelease

/-- `cancelReadOnlyBorrow?` with the reason for a refusal. -/
def explainBorrow (x : VarId) (n : Nat) : Code → Except Reason Code
  | c@(.rcDec src m kRest) =>
    if src == x then
      if m == n then .ok kRest
      else if n < m then .ok (.rcDec x (m - n) kRest)
      else .error (.releaseSmaller n m)
    else .error (stop x c .otherReleaseFirst)
  | .letLit dst ty lit k =>
    if dst == x then .error .noRelease else (explainBorrow x n k).map (.letLit dst ty lit)
  | c@(.letOp dst ty op args k) =>
    if dst == x || op == .isShared then .error (stop x c .sharedTest)
    else (explainBorrow x n k).map (.letOp dst ty op args)
  | c => .error <| stop x c <| match c with
    | .call .. => .callBeforeRelease
    | .reuse _ slot _ _ _ _ => if slot == x then .takenByReuse else .allocationBeforeRelease
    | .alloc .. => .allocationBeforeRelease
    | .rcInc .. => .retainBeforeRelease
    | _ => .branchBeforeRelease

theorem explainBorrow_eq (x : VarId) (n : Nat) :
    ∀ c, (explainBorrow x n c).toOption = cancelReadOnlyBorrow? x n c
  | .letLit _ _ _ k | .letOp _ _ _ _ k => by
    simp only [explainBorrow, cancelReadOnlyBorrow?, ← explainBorrow_eq x n k]
    split
    · rfl
    · cases explainBorrow x n k <;> rfl
  | .rcDec .. => by
    simp only [explainBorrow, cancelReadOnlyBorrow?]
    repeat' split
    all_goals rfl
  | .call .. | .alloc .. | .reuse .. | .rcInc .. | .cases .. | .jp .. | .guard .. | .jmp .. | .ret _
  | .unreachable => by simp [explainBorrow, cancelReadOnlyBorrow?, Except.toOption]

/-- What becomes of `rcInc src n` in front of the finished code `k'`. `none` in the log is a removed,
    merged or cancelled retain. -/
def retain (src : VarId) (n : Nat) (k' : Code) : Code × Log Reason :=
  if n == 0 then (k', [⟨.retain, src, none⟩])
  else
    match k' with
    | .rcInc src2 m k2 =>
      if src == src2 then
        ((explainBorrow src (n + m) k2).toOption.getD (.rcInc src (n + m) k2), [⟨.retain, src, none⟩])
      else
        ((explainBorrow src n k').toOption.getD (.rcInc src n k'), [judged .retain src (explainBorrow src n k')])
    | _ =>
      ((explainBorrow src n k').toOption.getD (.rcInc src n k'), [judged .retain src (explainBorrow src n k')])

/-- What becomes of `rcDec slot n` in front of the finished code `k'`. -/
def release (objVars : List VarId) (slot : VarId) (n : Nat) (k' : Code) : Code × Log Reason :=
  if n == 0 then (k', [⟨.release, slot, none⟩])
  else
    match k' with
    | .alloc dst tag objs scalars kRest =>
      if n == 1 && objVars.contains slot && !objs.contains slot then
        (.reuse dst slot tag objs scalars kRest, [⟨.release, slot, none⟩])
      else
        (.rcDec slot n k', [⟨.release, slot, some (if n != 1 then .releaseCount n
          else if !objVars.contains slot then .slotNotObject else .slotIsField)⟩])
    | _ => (.rcDec slot n k', [⟨.release, slot, some .noAllocationFollows⟩])

theorem retain_fst (objVars : List VarId) (src : VarId) (n : Nat) (k : Code) :
    (retain src n (perceusCode objVars k)).1 = perceusCode objVars (.rcInc src n k) := by
  simp only [retain, perceusCode, explainBorrow_eq]
  generalize perceusCode objVars k = k'
  split
  · rfl
  · cases k' with
    | rcInc =>
      simp only
      split <;> (generalize cancelReadOnlyBorrow? _ _ _ = o; cases o <;> rfl)
    | _ => simp only; generalize cancelReadOnlyBorrow? _ _ _ = o; cases o <;> rfl

theorem release_fst (objVars : List VarId) (slot : VarId) (n : Nat) (k : Code) :
    (release objVars slot n (perceusCode objVars k)).1 = perceusCode objVars (.rcDec slot n k) := by
  simp only [release, perceusCode]
  generalize perceusCode objVars k = k'
  split
  · rfl
  · cases k' <;> try rfl
    simp only
    split <;> rfl

mutual
def traceAlt (objVars : List VarId) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let ov1 := ob.foldl (fun acc v => setVarType acc v .obj) objVars
    let ov2 := sb.foldl (fun acc (v, s) => setVarType acc v (.scalar s)) ov1
    let r := trace ov2 body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt l body => let r := trace objVars body; (.litAlt l r.1, r.2)

def traceAltList (objVars : List VarId) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest =>
    let r := traceAlt objVars a; let s := traceAltList objVars rest
    (r.1 :: s.1, r.2 ++ s.2)

def traceOpt (objVars : List VarId) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some d => let r := trace objVars d; (some r.1, r.2)

def trace (objVars : List VarId) : Code → Code × Log Reason
  | .letLit dst ty lit k =>
    let r := trace (setVarType objVars dst ty) k; (.letLit dst ty lit r.1, r.2)
  | .letOp dst ty op args k =>
    let r := trace (setVarType objVars dst ty) k; (.letOp dst ty op args r.1, r.2)
  | .alloc dst tag objs scalars k =>
    let r := trace (setVarType objVars dst .obj) k; (.alloc dst tag objs scalars r.1, r.2)
  | .reuse dst slot tag objs scalars k =>
    let r := trace (setVarType objVars dst .obj) k; (.reuse dst slot tag objs scalars r.1, r.2)
  | .rcInc src n k =>
    let r := trace objVars k; let v := retain src n r.1
    (v.1, v.2 ++ r.2)
  | .rcDec slot n k =>
    let r := trace objVars k; let v := release objVars slot n r.1
    (v.1, v.2 ++ r.2)
  | .call dst ty fn args k =>
    let r := trace (setVarType objVars dst ty) k; (.call dst ty fn args r.1, r.2)
  | .cases scrut alts default? =>
    let a := traceAltList objVars alts; let b := traceOpt objVars default?
    (.cases scrut a.1 b.1, a.2 ++ b.2)
  | .jp id params body k =>
    let ovBody := params.foldl (fun acc p => setVarType acc p.id p.ty) objVars
    let a := trace ovBody body; let r := trace objVars k
    (.jp id params a.1 r.1, a.2 ++ r.2)
  | .jmp id args => (.jmp id args, [])
  | .guard cond fast ref =>
    let a := trace objVars fast; let b := trace objVars ref
    (.guard cond a.1 b.1, a.2 ++ b.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem traceAlt_fst (ov : List VarId) : ∀ a, (traceAlt ov a).1 = perceusAlt ov a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, perceusAlt, trace_fst _ b]
theorem traceAltList_fst (ov : List VarId) : ∀ as, (traceAltList ov as).1 = perceusAltList ov as
  | [] => by simp only [traceAltList, perceusAltList]
  | a :: as => by simp only [traceAltList, perceusAltList, traceAlt_fst ov a, traceAltList_fst ov as]
theorem traceOpt_fst (ov : List VarId) : ∀ o, (traceOpt ov o).1 = perceusOpt ov o
  | none => by simp only [traceOpt, perceusOpt]
  | some b => by simp only [traceOpt, perceusOpt, trace_fst ov b]
theorem trace_fst (ov : List VarId) : ∀ c, (trace ov c).1 = perceusCode ov c
  | .rcInc _ _ k => by simp only [trace, trace_fst ov k, retain_fst]
  | .rcDec _ _ k => by simp only [trace, trace_fst ov k, release_fst]
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => by
    simp only [trace, perceusCode, trace_fst _ k]
  | .cases _ as df => by simp only [trace, perceusCode, traceAltList_fst ov as, traceOpt_fst ov df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, perceusCode, trace_fst _ b, trace_fst _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, perceusCode]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace ((d.params.filter (·.ty == .obj)).map (·.id)) d.body
  ({ d with body := r.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.PerceusReuse
