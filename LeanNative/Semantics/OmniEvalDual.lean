import LeanNative.Semantics.OmniEval

/-!
# Dual Source/Target Big-Step Omni-Semantics (`LeanNative.Semantics.OmniEvalDual`)

Synchronized source (`progR`) + already-refined target (`progO`) big-step evaluation relation:
every internal call carries both the untransformed `progR` derivation (for peeling self-tail calls)
and the refined `progO` derivation (for executing external/helper calls in the optimized module).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

inductive OmniEvalDual (progR progO : ProgEnv) :
    VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop where
  | ret {env jps h x v Q} :
      env.lookup? x = some v →
      valWellFormed h v = true →
      Q v h →
      OmniEvalDual progR progO env jps h (.ret x) Q
  | letLit {env jps h dst ty lit k Q} :
      OmniEvalDual progR progO (env.bind dst (evalLit lit)) jps h k Q →
      OmniEvalDual progR progO env jps h (.letLit dst ty lit k) Q
  | letOp {env jps h dst ty op args argVals v k Q} :
      args.mapM env.lookup? = some argVals →
      evalPrimOp op argVals h = some v →
      OmniEvalDual progR progO (env.bind dst v) jps h k Q →
      OmniEvalDual progR progO env jps h (.letOp dst ty op args k) Q
  | alloc {env jps h h' dst tag objs scalars objVals scPairs v k Q} :
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapAlloc h tag objVals (layoutScalars scPairs) = some (v, h') →
      OmniEvalDual progR progO (env.bind dst v) jps h' k Q →
      OmniEvalDual progR progO env jps h (.alloc dst tag objs scalars k) Q
  | reuse {env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q} :
      env.lookup? slot = some slotVal →
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapReuse h slotVal tag objVals (layoutScalars scPairs) = some (v, h') →
      OmniEvalDual progR progO (env.bind dst v) jps h' k Q →
      OmniEvalDual progR progO env jps h (.reuse dst slot tag objs scalars k) Q
  | rcInc {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcInc h v n = some h' →
      OmniEvalDual progR progO env jps h' k Q →
      OmniEvalDual progR progO env jps h (.rcInc src n k) Q
  | rcDec {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcDec h v n = some h' →
      OmniEvalDual progR progO env jps h' k Q →
      OmniEvalDual progR progO env jps h (.rcDec src n k) Q
  | callInternal {env jps h dst ty fn args argVals dR cEnvR dO cEnvO k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      progR.decls.find? (·.name == fn) = some dR →
      bindParamList dR.params argVals [] = some cEnvR →
      OmniEvalDual progR progO cEnvR [] h dR.body Qmid →
      progO.decls.find? (·.name == fn) = some dO →
      bindParamList dO.params argVals [] = some cEnvO →
      OmniEval progO cEnvO [] h dO.body Qmid →
      (∀ v hMid, Qmid v hMid → OmniEvalDual progR progO (env.bind dst v) jps hMid k Q) →
      OmniEvalDual progR progO env jps h (.call dst ty fn args k) Q
  | callExtern {env jps h dst ty fn args argVals k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      progR.decls.find? (·.name == fn) = none →
      progO.decls.find? (·.name == fn) = none →
      progO.extCall fn argVals h Qmid →
      (∀ v hMid, Qmid v hMid → OmniEvalDual progR progO (env.bind dst v) jps hMid k Q) →
      OmniEvalDual progR progO env jps h (.call dst ty fn args k) Q
  | cases {env jps h scrut scrutVal alts default? env' branch Q} :
      env.lookup? scrut = some scrutVal →
      matchCases scrutVal h env alts default? = some (env', branch) →
      OmniEvalDual progR progO env' jps h branch Q →
      OmniEvalDual progR progO env jps h (.cases scrut alts default?) Q
  | jp {env jps h id params body k Q} :
      OmniEvalDual progR progO env
        (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k Q →
      OmniEvalDual progR progO env jps h (.jp id params body k) Q
  | jmp {env jps h id args argVals params capEnv capJps body env' Q} :
      args.mapM env.lookup? = some argVals →
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) →
      bindParamList params argVals capEnv = some env' →
      OmniEvalDual progR progO env'
        (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q →
      OmniEvalDual progR progO env jps h (.jmp id args) Q
  | guardTrue {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some true →
      OmniEvalDual progR progO env jps h fast Q →
      OmniEvalDual progR progO env jps h (.guard cond fast refFallback) Q
  | guardFalse {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some false →
      OmniEvalDual progR progO env jps h refFallback Q →
      OmniEvalDual progR progO env jps h (.guard cond fast refFallback) Q

/-! ## Closed-Jump `JPEnv` Invariance (`noFreeJmp`) & Nested `.jp` Closure Simulation (`JPEnvRel`) -/

mutual

def noFreeJmpAlt (bound : List JoinPointId) : Alt Code → Bool
  | .ctorAlt _ _ _ b | .litAlt _ b => noFreeJmp bound b

def noFreeJmpAlts (bound : List JoinPointId) : List (Alt Code) → Bool
  | [] => true
  | a :: rest => noFreeJmpAlt bound a && noFreeJmpAlts bound rest

def noFreeJmpOpt (bound : List JoinPointId) : Option Code → Bool
  | none => true
  | some c => noFreeJmp bound c

/-- True iff every `.jmp id _` in `c` targets a `JoinPointId` in `bound` or bound by an enclosing `.jp`. -/
def noFreeJmp (bound : List JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => noFreeJmp bound k
  | .cases _ alts def? => noFreeJmpAlts bound alts && noFreeJmpOpt bound def?
  | .guard _ f r => noFreeJmp bound f && noFreeJmp bound r
  | .jp id _ b k => noFreeJmp (id :: bound) b && noFreeJmp (id :: bound) k
  | .jmp id _ => bound.contains id
  | .ret _ | .unreachable => true

end

inductive ClosedLocalEnv : List JoinPointId → JPEnv → JPEnv → Prop where
  | base (j1 j2 : JPEnv) : ClosedLocalEnv [] j1 j2
  | push {bound : List JoinPointId} {j1 j2 : JPEnv}
      (id : JoinPointId) (params : List Param) (capEnv : VarEnv) (body : Code) :
      noFreeJmp (id :: bound) body = true →
      ClosedLocalEnv bound j1 j2 →
      ClosedLocalEnv (id :: bound)
        (.mk id params capEnv j1 body :: j1.filter (·.id != id))
        (.mk id params capEnv j2 body :: j2.filter (·.id != id))

private theorem find_filter_ne_id (xs : JPEnv) {id target : JoinPointId} (hne : id ≠ target) :
    (xs.filter (·.id != id)).find? (·.id == target) = xs.find? (·.id == target) := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    by_cases he : e.id = id
    · have hneB : (e.id != id) = false := bne_eq_false_iff_eq.mpr he
      have htB : (e.id == target) = false := beq_eq_false_iff_ne.mpr (he ▸ hne)
      simp only [List.filter_cons, hneB, Bool.false_eq_true, ↓reduceIte, List.find?_cons, htB]
      exact ih
    · have hneB : (e.id != id) = true := bne_iff_ne.mpr he
      simp only [List.filter_cons, hneB, ↓reduceIte, List.find?_cons]
      cases (e.id == target)
      · exact ih
      · rfl

private theorem jpEntry_mk_id (i : JoinPointId) (p : List Param) (e : VarEnv) (j : JPEnv) (b : Code) :
    (JPEntry.mk i p e j b).id = i := rfl

private theorem closedLocalEnv_find {bound : List JoinPointId} {j1 j2 : JPEnv}
    {target : JoinPointId} {params : List Param} {capEnv : VarEnv} {capJps1 : JPEnv} {body : Code}
    (hEnv : ClosedLocalEnv bound j1 j2)
    (hMem : bound.contains target = true)
    (hf1 : j1.find? (·.id == target) = some (.mk target params capEnv capJps1 body)) :
    ∃ b0 capJps2,
      j2.find? (·.id == target) = some (.mk target params capEnv capJps2 body) ∧
      noFreeJmp (target :: b0) body = true ∧
      ClosedLocalEnv b0 capJps1 capJps2 := by
  induction hEnv with
  | base _ _ => simp at hMem
  | @push b0 ja jb id ps cEnv bd hb hSub ih =>
    by_cases hEq : id = target
    · subst hEq
      simp only [List.find?_cons, jpEntry_mk_id, beq_self_eq_true, Option.some.injEq] at hf1
      injection hf1 with _ h1 h2 h3 h4
      subst h1 h2 h3 h4
      refine ⟨b0, jb, ?_, hb, hSub⟩
      simp [List.find?, jpEntry_mk_id]
    · have hEqB : (id == target) = false := beq_eq_false_iff_ne.mpr hEq
      have hMem0 : b0.contains target = true := by
        simp only [List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hMem ⊢
        rcases hMem with rfl | hm
        · exact absurd rfl hEq
        · exact hm
      simp only [List.find?_cons, jpEntry_mk_id, hEqB, find_filter_ne_id _ hEq] at hf1 ⊢
      exact ih hMem0 hf1

private theorem noFreeJmp_of_matchCases {bound : List JoinPointId} {scrut : Val} {h : Heap}
    {env env' : VarEnv} {alts : List (Alt Code)} {def? : Option Code} {branch : Code}
    (hm : matchCases scrut h env alts def? = some (env', branch))
    (hAlts : noFreeJmpAlts bound alts = true)
    (hDef : noFreeJmpOpt bound def? = true) :
    noFreeJmp bound branch = true := by
  induction alts with
  | nil =>
    cases def? with
    | none => simp [matchCases] at hm
    | some d =>
      dsimp only [matchCases] at hm
      injection hm with hP
      rcases Prod.mk.inj hP with ⟨_, rfl⟩
      exact hDef
  | cons a rest ih =>
    simp only [noFreeJmpAlts, Bool.and_eq_true] at hAlts
    rcases hAlts with ⟨ha, hrest⟩
    cases a with
    | litAlt l b =>
      dsimp only [matchCases, noFreeJmpAlt] at hm ha
      by_cases hEq : (evalLit l.normalized == scrut) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ha
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hm
        exact ih hm hrest
    | ctorAlt tag ob sb b =>
      dsimp only [matchCases, noFreeJmpAlt] at hm ha
      cases scrut with
      | word _ _ | unit => simp at hm
      | imm t =>
        by_cases hTag : (t == tag && ob.isEmpty && sb.isEmpty) = true
        · simp only [hTag, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ha
        · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm
          exact ih hm hrest
      | ptr addr =>
        cases hLk : h.lookup? addr with
        | none => simp [hLk] at hm
        | some o =>
          simp only [hLk] at hm
          by_cases hTag : (o.tag == tag) = true
          · simp only [hTag, ↓reduceIte] at hm
            by_cases hEmpty : (ob.isEmpty && sb.isEmpty) = true
            · simp only [hEmpty, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact ha
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hm
              by_cases hLen : (ob.length == o.objs.length) = true
              · simp only [hLen, ↓reduceIte] at hm
                cases hSc : scalarFields? (sb.map Prod.snd) o.scalars with
                | none => simp [hSc] at hm
                | some _ =>
                  simp only [hSc, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact ha
              · simp [hLen] at hm
          · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm
            exact ih hm hrest

private theorem omniEval_noFreeJmp {prog : ProgEnv}
    {env : VarEnv} {j1 : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env j1 h c Q) :
    ∀ {bound : List JoinPointId} {j2 : JPEnv},
      noFreeJmp bound c = true →
      ClosedLocalEnv bound j1 j2 →
      OmniEval prog env j2 h c Q := by
  induction hEv with
  | ret hx hwf hQ => intro _ _ _ _; exact .ret hx hwf hQ
  | letLit _ ih => intro _ _ hc he; exact .letLit (ih hc he)
  | letOp ha ho _ ih => intro _ _ hc he; exact .letOp ha ho (ih hc he)
  | alloc ho hs ha _ ih => intro _ _ hc he; exact .alloc ho hs ha (ih hc he)
  | reuse hsl ho hs hr _ ih => intro _ _ hc he; exact .reuse hsl ho hs hr (ih hc he)
  | rcInc hs hi _ ih => intro _ _ hc he; exact .rcInc hs hi (ih hc he)
  | rcDec hs hd _ ih => intro _ _ hc he; exact .rcDec hs hd (ih hc he)
  | callInternal ha hf hb hc _ _ ihk =>
    intro _ _ hnf he; exact .callInternal ha hf hb hc (fun v hm hq => ihk v hm hq hnf he)
  | callExtern ha hn hex _ ihk =>
    intro _ _ hnf he; exact .callExtern ha hn hex (fun v hm hq => ihk v hm hq hnf he)
  | cases hsc hmc _ ih =>
    intro _ _ hnf he
    simp only [noFreeJmp, Bool.and_eq_true] at hnf
    exact .cases hsc hmc (ih (noFreeJmp_of_matchCases hmc hnf.1 hnf.2) he)
  | guardTrue hg _ ih =>
    intro _ _ hnf he; simp only [noFreeJmp, Bool.and_eq_true] at hnf
    exact .guardTrue hg (ih hnf.1 he)
  | guardFalse hg _ ih =>
    intro _ _ hnf he; simp only [noFreeJmp, Bool.and_eq_true] at hnf
    exact .guardFalse hg (ih hnf.2 he)
  | @jp env j1 h id params body k Q _ ih =>
    intro bound j2 hnf he
    simp only [noFreeJmp, Bool.and_eq_true] at hnf
    exact .jp (ih hnf.2 (.push id params env body hnf.1 he))
  | @jmp env j1 h id args argVals params capEnv capJps1 body env' Q ha hf1 hb _ ih =>
    intro bound j2 hnf he
    simp only [noFreeJmp] at hnf
    obtain ⟨b0, capJps2, hf2, hb0, hSub0⟩ := closedLocalEnv_find he hnf hf1
    exact .jmp ha hf2 hb (ih hb0 (.push id params capEnv body hb0 hSub0))

/-- Closed-jump `Code` (`noFreeJmp [] c = true`) evaluates identically under any outer `JPEnv`. -/
theorem omniEval_noFreeJmp_swap {prog : ProgEnv} {env : VarEnv} {j1 : JPEnv}
    {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env j1 h c Q) (j2 : JPEnv) (hClosed : noFreeJmp [] c = true) :
    OmniEval prog env j2 h c Q :=
  omniEval_noFreeJmp hEv hClosed (.base j1 j2)

inductive JPEnvRel (tr : VarId → JoinPointId → Code → Code) : JPEnv → JPEnv → Prop where
  | nil : JPEnvRel tr [] []
  | cons (id : JoinPointId) (params : List Param) (capEnv : VarEnv)
      (cap1 cap2 j1 j2 : JPEnv) (body : Code) (nv : VarId) (nj : JoinPointId) :
      JPEnvRel tr cap1 cap2 →
      JPEnvRel tr j1 j2 →
      JPEnvRel tr
        (.mk id params capEnv cap1 body :: j1)
        (.mk id params capEnv cap2 (tr nv nj body) :: j2)

private theorem jpEnvRel_filter {tr : VarId → JoinPointId → Code → Code}
    {j1 j2 : JPEnv} (target : JoinPointId) (hj : JPEnvRel tr j1 j2) :
    JPEnvRel tr (j1.filter (·.id != target)) (j2.filter (·.id != target)) := by
  induction hj with
  | nil => exact .nil
  | cons id params capEnv cap1 cap2 _ _ body nv nj hCap _ _ ihTail =>
    rw [List.filter_cons, List.filter_cons]
    change JPEnvRel tr (if (id != target) = true then _ else _)
      (if (id != target) = true then _ else _)
    split
    · exact .cons id params capEnv cap1 cap2 _ _ body nv nj hCap ihTail
    · exact ihTail

theorem jpEnvRel_push {tr : VarId → JoinPointId → Code → Code}
    {j1 j2 : JPEnv} (hj : JPEnvRel tr j1 j2)
    (id : JoinPointId) (params : List Param) (capEnv : VarEnv)
    (body : Code) (nv : VarId) (nj : JoinPointId) :
    JPEnvRel tr
      (.mk id params capEnv j1 body :: j1.filter (·.id != id))
      (.mk id params capEnv j2 (tr nv nj body) :: j2.filter (·.id != id)) :=
  .cons id params capEnv j1 j2 _ _ body nv nj hj (jpEnvRel_filter id hj)

theorem jpEnvRel_find {tr : VarId → JoinPointId → Code → Code}
    {j1 j2 : JPEnv} {target : JoinPointId} {params : List Param}
    {capEnv : VarEnv} {capJps1 : JPEnv} {body : Code}
    (hj : JPEnvRel tr j1 j2)
    (hf : j1.find? (·.id == target) = some (.mk target params capEnv capJps1 body)) :
    ∃ capJps2 nv nj,
      j2.find? (·.id == target) = some (.mk target params capEnv capJps2 (tr nv nj body)) ∧
      JPEnvRel tr capJps1 capJps2 := by
  induction hj with
  | nil => simp at hf
  | cons id ps cEnv cap1 cap2 _ _ bd nv nj hCap _ _ ihTail =>
    by_cases hEq : id = target
    · subst hEq
      simp only [List.find?_cons, jpEntry_mk_id, beq_self_eq_true, Option.some.injEq] at hf
      injection hf with _ h2 h3 h4 h5
      subst h2 h3 h4 h5
      refine ⟨cap2, nv, nj, ?_, hCap⟩
      simp [List.find?, jpEntry_mk_id]
    · have hEqB : (id == target) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [List.find?_cons, jpEntry_mk_id, hEqB] at hf ⊢
      exact ihTail hf

end LeanNative.Semantics
