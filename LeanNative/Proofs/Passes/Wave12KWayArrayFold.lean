import LeanNative.Semantics.OmniEvalDual
import LeanNative.Transform.KWayLoopReassoc
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Par.ParCheck

/-!
# Wave 12 4-Way Estrin Affine `Array` Fold Soundness Proofs
(`LeanNative.Proofs.Passes.Wave12KWayArrayFold`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`) algebraic ring
reassociation and `OmniEval` refinement proofs for self-tail-recursive `.i64` indexed `[i, stop)`
Estrin affine `Array` folds (`ArrayFoldCert` / `buildKWay4ArrayFold`) in `KWayLoopReassoc`:
1. 4-step Estrin polynomial-evaluation identity over `(BitVec 64, +, *)` (`estrin4_identity`),
   paired with a two-sided `FALSE_GOAL` non-distributive `bxor`/`mul` counterexample
   (`false_goal_nonDistributive_estrin_refuted`).
2. Dual source/target big-step relation `OmniEvalDual` + fuel-free structural self-tail-call
   elimination `replaceSelfTailCall_sim` + 4-step Estrin chunk induction `arrayFold_refine`.
-/

namespace LeanNative.Proofs.Passes.Wave12KWayArrayFold

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.KWayLoopReassoc
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## 1. 4-Way Estrin Semiring / Ring Law & Two-Sided `FALSE_GOAL` Witness -/

/-- **4-Way Estrin Affine Recurrence Identity** (`0 bv_decide`):
four sequential Horner updates `acc ↦ acc * x + t_k` equal one parallel Estrin tree
`acc0 * ((x * x) * (x * x)) + (((t0 * x + t1) * (x * x)) + (t2 * x + t3))` over `(BitVec 64, +, *)`. -/
theorem estrin4_identity (acc0 x t0 t1 t2 t3 : BitVec 64) :
    (((acc0 * x + t0) * x + t1) * x + t2) * x + t3 =
    acc0 * ((x * x) * (x * x)) + (((t0 * x + t1) * (x * x)) + (t2 * x + t3)) := by
  simp only [BitVec.add_mul, BitVec.mul_assoc, BitVec.add_assoc]

/-- **Two-Sided `FALSE_GOAL` Regression**: replacing `+` by `^^^` (`bxor`, over which 64-bit integer
`*` fails to distribute!) falsifies the 4-way Estrin tree on `(acc0, x, t0, t1, t2, t3) = (1, 3, 1, 0, 0, 0)`,
whereas `(+, *)` satisfies `estrin4_identity`. -/
theorem false_goal_nonDistributive_estrin_refuted :
    ((((1#64 * 3#64) ^^^ 1#64) * 3#64 ^^^ 0#64) * 3#64 ^^^ 0#64) * 3#64 ^^^ 0#64 ≠
      (1#64 * ((3#64 * 3#64) * (3#64 * 3#64))) ^^^
        ((((1#64 * 3#64 ^^^ 0#64) * (3#64 * 3#64)) ^^^ (0#64 * 3#64 ^^^ 0#64))) ∧
    (((1#64 * 3#64 + 1#64) * 3#64 + 0#64) * 3#64 + 0#64) * 3#64 + 0#64 =
      1#64 * ((3#64 * 3#64) * (3#64 * 3#64)) +
        (((1#64 * 3#64 + 0#64) * (3#64 * 3#64)) + (0#64 * 3#64 + 0#64)) := by
  exact ⟨by decide, estrin4_identity 1#64 3#64 1#64 0#64 0#64 0#64⟩

/-! ## 2. Dual Source/Target Big-Step Omni-Semantics (`OmniEvalDual`) -/

theorem OmniEvalDual.mono {progR progO : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q1 Q2 : Val → Heap → Prop}
    (hEval : OmniEvalDual progR progO env jps h c Q1)
    (hImp : ∀ v h', Q1 v h' → Q2 v h') :
    OmniEvalDual progR progO env jps h c Q2 := by
  induction hEval generalizing Q2 with
  | ret hx hwf hQ => exact .ret hx hwf (hImp _ _ hQ)
  | letLit _ ih => exact .letLit (ih hImp)
  | letOp ha ho _ ih => exact .letOp ha ho (ih hImp)
  | alloc ho hs ha _ ih => exact .alloc ho hs ha (ih hImp)
  | reuse hsl ho hs hr _ ih => exact .reuse hsl ho hs hr (ih hImp)
  | rcInc hs hi _ ih => exact .rcInc hs hi (ih hImp)
  | rcDec hs hd _ ih => exact .rcDec hs hd (ih hImp)
  | callInternal ha hfR hbR hcR hfO hbO hcO _ _ ihK =>
    exact .callInternal ha hfR hbR hcR hfO hbO hcO (fun v hm hq => ihK v hm hq hImp)
  | callExtern ha hnR hnO hext _ ihK =>
    exact .callExtern ha hnR hnO hext (fun v hm hq => ihK v hm hq hImp)
  | cases hs hm _ ih => exact .cases hs hm (ih hImp)
  | jp _ ih => exact .jp (ih hImp)
  | jmp ha hf hb _ ih => exact .jmp ha hf hb (ih hImp)
  | guardTrue hg _ ih => exact .guardTrue hg (ih hImp)
  | guardFalse hg _ ih => exact .guardFalse hg (ih hImp)

theorem omniEvalDual_to_progO {progR progO : ProgEnv} {env : VarEnv} {jps : JPEnv}
    {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEval : OmniEvalDual progR progO env jps h c Q) :
    OmniEval progO env jps h c Q := by
  induction hEval with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | letLit _ ih => exact .letLit ih
  | letOp ha ho _ ih => exact .letOp ha ho ih
  | alloc ho hs ha _ ih => exact .alloc ho hs ha ih
  | reuse hsl ho hs hr _ ih => exact .reuse hsl ho hs hr ih
  | rcInc hs hi _ ih => exact .rcInc hs hi ih
  | rcDec hs hd _ ih => exact .rcDec hs hd ih
  | callInternal ha _ _ _ hfO hbO hcO _ _ ihK => exact .callInternal ha hfO hbO hcO ihK
  | callExtern ha _ hnO hext _ ihK => exact .callExtern ha hnO hext ihK
  | cases hs hm _ ih => exact .cases hs hm ih
  | jp _ ih => exact .jp ih
  | jmp ha hf hb _ ih => exact .jmp ha hf hb ih
  | guardTrue hg _ ih => exact .guardTrue hg ih
  | guardFalse hg _ ih => exact .guardFalse hg ih

/-! ## 3. Environment Agreement, Primitive Helpers & Fuel-Free Tail-`.jp` Simulation -/

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem clamp_idxTy {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize) (x : BitVec 64) :
    idxTy.clamp x = x := by
  rcases hTy with rfl | rfl <;> exact BitVec.and_allOnes

private theorem eval_mul64_op (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.mul .i64) [.word .i64 a, .word .i64 b] h = some (.word .i64 (a * b)) := by
  dsimp only [evalPrimOp]; simp

private theorem eval_add64_op (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.add .i64) [.word .i64 a, .word .i64 b] h = some (.word .i64 (a + b)) := by
  dsimp only [evalPrimOp]; simp

private theorem word_val_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : Val.word s1 a = Val.word s2 b) : a = b := by
  cases h; rfl

private theorem some_word_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : (some (Val.word s1 a) : Option Val) = some (Val.word s2 b)) : a = b := by
  cases h; rfl

private theorem ite_some_eq_some {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) :
    b = true ∧ x = y := by
  cases b
  · cases h
  · injection h with hEq; exact ⟨rfl, hEq⟩

private theorem ite_none_opt_eq_some {α : Type} {b : Bool} {o : Option α} {y : α}
    (h : (if b = true then none else o) = some y) :
    b = false ∧ o = some y := by
  cases b
  · exact ⟨rfl, h⟩
  · cases h

private theorem eval_addIdx_op {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize)
    (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.add idxTy) [.word idxTy a, .word idxTy b] h = some (.word idxTy (a + b)) := by
  dsimp only [evalPrimOp]; simp [clamp_idxTy hTy]

private theorem eval_subIdx_op {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize)
    (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.sub idxTy) [.word idxTy a, .word idxTy b] h = some (.word idxTy (a - b)) := by
  dsimp only [evalPrimOp]; simp [clamp_idxTy hTy]

private theorem lookup_self (env : VarEnv) (x : VarId) (v : Val) :
    (env.bind x v).lookup? x = some v := by
  rw [lookup_bind]; simp

private theorem lookup_ne {env : VarEnv} {x y : VarId} {v : Val}
    (h : (y : Nat) ≠ (x : Nat) := by dsimp only [VarId]; omega) :
    (env.bind x v).lookup? y = env.lookup? y := by
  rw [lookup_bind]; simp [h]

local macro "peel_lk" : tactic =>
  `(tactic| (repeat rw [lookup_ne (by dsimp only [VarId]; omega)]))

private theorem mapM1 {env : VarEnv} {x : VarId} {v : Val} (h1 : env.lookup? x = some v) :
    [x].mapM env.lookup? = some [v] := by
  simp [List.mapM_cons, List.mapM_nil, h1]

private theorem mapM2 {env : VarEnv} {x1 x2 : VarId} {v1 v2 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2) :
    [x1, x2].mapM env.lookup? = some [v1, v2] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2]

private theorem mapM3 {env : VarEnv} {x1 x2 x3 : VarId} {v1 v2 v3 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2)
    (h3 : env.lookup? x3 = some v3) :
    [x1, x2, x3].mapM env.lookup? = some [v1, v2, v3] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2, h3]

private theorem inv_mapM1 {env : VarEnv} {x : VarId} {vs : List Val}
    (hm : [x].mapM env.lookup? = some vs) :
    ∃ v, env.lookup? x = some v ∧ vs = [v] := by
  obtain ⟨v, vs', hx, hnil, rfl⟩ := mapM_cons_some hm
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hnil
  subst hnil; exact ⟨v, hx, rfl⟩

private theorem inv_mapM2 {env : VarEnv} {x1 x2 : VarId} {vs : List Val}
    (hm : [x1, x2].mapM env.lookup? = some vs) :
    ∃ v1 v2, env.lookup? x1 = some v1 ∧ env.lookup? x2 = some v2 ∧ vs = [v1, v2] := by
  obtain ⟨v1, vs1, h1, hm1, rfl⟩ := mapM_cons_some hm
  obtain ⟨v2, h2, rfl⟩ := inv_mapM1 hm1
  exact ⟨v1, v2, h1, h2, rfl⟩

private theorem mapM_cons_some_gen {α β : Type} {f : α → Option β}
    {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', f x = some y ∧ xs.mapM f = some ys' ∧ ys = y :: ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  cases hfx : f x with
  | none => simp [hfx] at h
  | some y =>
    simp only [hfx, Option.bind_some] at h
    cases hxs : xs.mapM f with
    | none => simp [hxs] at h
    | some ys' =>
      simp only [hxs, Option.bind_some, Option.some.injEq] at h
      exact ⟨y, ys', rfl, rfl, h.symm⟩

private theorem bool_true_of_not_false {b : Bool} (h : ¬ (b = false)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem unpack_if_not_false {b r : Bool} (h : (if !b then false else r) = true) :
    b = true ∧ r = true := by
  cases b <;> cases r <;> cases h; exact ⟨rfl, rfl⟩

private theorem unpack_if_false {b r : Bool} (h : (if b then false else r) = true) :
    b = false ∧ r = true := by
  cases b <;> cases r <;> cases h; exact ⟨rfl, rfl⟩

private theorem lt_of_getElem?_some {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : xs[k]? = some x) : k < xs.length := by
  by_cases hlt : k < xs.length
  · exact hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

private theorem getElem?_some_of_lt {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    ∃ x, xs[k]? = some x :=
  ⟨xs[k], List.getElem?_eq_getElem hk⟩

private theorem getElem?_mem {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : xs[k]? = some x) : x ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      exact List.Mem.head _
    | succ k' =>
      simp only [List.getElem?_cons_succ] at h
      exact List.Mem.tail _ (ih h)

private theorem foldl_max_le (xs : List VarId) (init : Nat) :
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, (x : Nat) ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    dsimp only [List.foldl]
    obtain ⟨hInit, hMem⟩ := ih (max init hd)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hInit, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) hInit
    · exact hMem x htl

private theorem foldl_param_max_le (ps : List Param) (init : Nat) :
    init ≤ ps.foldl (fun acc p => max acc p.id) init ∧
    ∀ p ∈ ps, (p.id : Nat) ≤ ps.foldl (fun acc p => max acc p.id) init := by
  induction ps generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    dsimp only [List.foldl]
    obtain ⟨hInit, hMem⟩ := ih (max init hd.id)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hInit, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) hInit
    · exact hMem p htl

private def bindParamsTotal : List Param → List Val → VarEnv → VarEnv
  | [], [], env => env
  | p :: ps, v :: vs, env => bindParamsTotal ps vs (env.bind p.id v)
  | _, _, env => env

private theorem bindParamList_eq_some {params : List Param} {vals : List Val}
    (hlen : vals.length = params.length) (env : VarEnv) :
    bindParamList params vals env = some (bindParamsTotal params vals env) := by
  induction params generalizing vals env with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs => exact ih (Nat.succ.inj hlen) (env.bind p.id v)

private theorem bindParamList_inv {params : List Param} {vals : List Val} {env env' : VarEnv}
    (hb : bindParamList params vals env = some env') :
    vals.length = params.length ∧ env' = bindParamsTotal params vals env := by
  induction params generalizing vals env with
  | nil =>
    cases vals with
    | nil =>
      simp only [bindParamList, Option.some.injEq] at hb
      exact ⟨rfl, hb.symm⟩
    | cons _ _ => simp [bindParamList] at hb
  | cons p ps ih =>
    cases vals with
    | nil => simp [bindParamList] at hb
    | cons v vs =>
      obtain ⟨hl, he⟩ := ih hb
      exact ⟨congrArg Nat.succ hl, he⟩

private theorem bindParamsTotal_lookup_not_mem {params : List Param} {vals : List Val}
    {env : VarEnv} {x : VarId}
    (hx : (params.map (·.id)).contains x = false) :
    (bindParamsTotal params vals env).lookup? x = env.lookup? x := by
  induction params generalizing vals env with
  | nil => cases vals <;> rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
      dsimp only [bindParamsTotal]
      rw [ih hx.2, lookup_ne hx.1]

private theorem bindParamsTotal_lookup_slot {params : List Param} {vals : List Val}
    {env : VarEnv} {k : Nat} {p : Param} {vk : Val}
    (hnd : noDupVars (params.map (·.id)) = true)
    (hlen : vals.length = params.length)
    (hp : params[k]? = some p) (hv : vals[k]? = some vk) :
    (bindParamsTotal params vals env).lookup? p.id = some vk := by
  induction params generalizing vals env k with
  | nil => simp at hp
  | cons p0 ps ih =>
    cases vals with
    | nil => simp at hlen
    | cons v0 vs =>
      simp only [List.map_cons, noDupVars, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
        subst hp hv
        dsimp only [bindParamsTotal]
        rw [bindParamsTotal_lookup_not_mem hnd.1]
        exact lookup_self ..
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hp hv
        exact ih hnd.2 (Nat.succ.inj hlen) hp hv

private def EnvAgreeBelow (nv0 : Nat) (srcEnv dstEnv : VarEnv) : Prop :=
  ∀ (x : VarId) (v : Val), (x : Nat) < nv0 → srcEnv.lookup? x = some v → dstEnv.lookup? x = some v

private theorem envAgreeBelow_refl (nv0 : Nat) (env : VarEnv) : EnvAgreeBelow nv0 env env :=
  fun _ _ _ h => h

private theorem envAgreeBelow_nil (nv0 : Nat) (dstEnv : VarEnv) : EnvAgreeBelow nv0 [] dstEnv :=
  fun _ _ _ h => by simp [VarEnv.lookup?] at h

private theorem envAgreeBelow_bind {nv0 : Nat} {srcEnv dstEnv : VarEnv}
    (hA : EnvAgreeBelow nv0 srcEnv dstEnv) (dst : VarId) (v : Val) :
    EnvAgreeBelow nv0 (srcEnv.bind dst v) (dstEnv.bind dst v) := by
  intro x vx hx hSrc
  by_cases hEq : x = dst
  · subst hEq; rw [lookup_self] at hSrc ⊢; exact hSrc
  · rw [lookup_ne hEq] at hSrc ⊢; exact hA x vx hx hSrc

private theorem envAgreeBelow_bindParams {nv0 : Nat} (ps : List Param) (vs : List Val)
    {base1 base2 : VarEnv} (hA : EnvAgreeBelow nv0 base1 base2) :
    EnvAgreeBelow nv0 (bindParamsTotal ps vs base1) (bindParamsTotal ps vs base2) := by
  induction ps generalizing vs base1 base2 with
  | nil => cases vs <;> exact hA
  | cons p rest ih =>
    cases vs with
    | nil => exact hA
    | cons v vsRest => exact ih vsRest (envAgreeBelow_bind hA p.id v)

private theorem envAgreeBelow_right_bind_ge {nv0 : Nat} {srcEnv dstEnv : VarEnv}
    {y : VarId} (hy : nv0 ≤ (y : Nat)) (v : Val)
    (hA : EnvAgreeBelow nv0 srcEnv dstEnv) :
    EnvAgreeBelow nv0 srcEnv (dstEnv.bind y v) := by
  intro x vx hx hSrc
  rw [lookup_ne (by dsimp [VarId] at *; omega)]
  exact hA x vx hx hSrc

private theorem mapM_envAgreeBelow {nv0 : Nat} {srcEnv dstEnv : VarEnv}
    (hA : EnvAgreeBelow nv0 srcEnv dstEnv) :
    ∀ {args : List VarId} {vals : List Val},
      (∀ a ∈ args, (a : Nat) < nv0) →
      args.mapM srcEnv.lookup? = some vals →
      args.mapM dstEnv.lookup? = some vals
  | [], vals, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; rfl
  | a :: rest, vals, hB, hm => by
    obtain ⟨v0, vs, hv0, hvs, rfl⟩ := mapM_cons_some hm
    have hv0' := hA a v0 (hB a (List.Mem.head _)) hv0
    have hvs' := mapM_envAgreeBelow hA (fun x hx => hB x (List.Mem.tail _ hx)) hvs
    simp [List.mapM_cons, hv0', hvs']

private def isRetOf (dst : VarId) : Code → Bool
  | .ret r => r == dst
  | _ => false

mutual

private def replaceSelfTailCallAlt (fnName : String) (tailJp : JoinPointId) : Alt Code → Alt Code
  | .litAlt l b => .litAlt l (replaceSelfTailCall fnName tailJp b)
  | .ctorAlt t ob sb b => .ctorAlt t ob sb (replaceSelfTailCall fnName tailJp b)

private def replaceSelfTailCallAlts (fnName : String) (tailJp : JoinPointId) :
    List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => replaceSelfTailCallAlt fnName tailJp a :: replaceSelfTailCallAlts fnName tailJp rest

/-- Syntactic AST rewrite turning a self-tail-recursive call `fnName args (ret dst)` into
`.jmp tailJp args`, leaving all other instructions and non-`fnName` calls intact. -/
private def replaceSelfTailCall (fnName : String) (tailJp : JoinPointId) : Code → Code
  | .letLit dst ty l k => .letLit dst ty l (replaceSelfTailCall fnName tailJp k)
  | .letOp dst ty op args k => .letOp dst ty op args (replaceSelfTailCall fnName tailJp k)
  | .call dst ty fn args k =>
    if fn == fnName && isRetOf dst k then .jmp tailJp args
    else .call dst ty fn args (replaceSelfTailCall fnName tailJp k)
  | .cases scrut alts none =>
    .cases scrut (replaceSelfTailCallAlts fnName tailJp alts) none
  | c => c

end

mutual

private def isArrayFoldSubAlt : Alt Code → Bool
  | .litAlt _ b => isArrayFoldSubCode b
  | .ctorAlt .. => false

private def isArrayFoldSubAlts : List (Alt Code) → Bool
  | [] => true
  | a :: rest => isArrayFoldSubAlt a && isArrayFoldSubAlts rest

/-- True on the ANF subset generated by `rebuildArrayFoldBody` (`.letLit`, `.letOp`, `.call`,
`.cases _ [.litAlt ..] none`, `.ret`). -/
private def isArrayFoldSubCode : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .call _ _ _ _ k => isArrayFoldSubCode k
  | .cases _ alts none => isArrayFoldSubAlts alts
  | .ret _ => true
  | _ => false

end

private theorem replaceSelfTailCall_wrapAnyLits (fnName : String) (tailJp : JoinPointId)
    (pre : List (VarId × LNIRType × Lit)) (k : Code) :
    replaceSelfTailCall fnName tailJp (wrapAnyLits pre k) =
      wrapAnyLits pre (replaceSelfTailCall fnName tailJp k) := by
  induction pre with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨dst, ty, l⟩
    simp only [wrapAnyLits, replaceSelfTailCall, ih]

private theorem replaceSelfTailCall_rebuildBinds (fnName : String) (tailJp : JoinPointId)
    (cert : ArrayFoldCert) (arrId idxId accId mulId : VarId)
    (hReadNe : cert.readFn ≠ fnName) (binds : List ArrayFoldBind) (k : Code) :
    replaceSelfTailCall fnName tailJp
        (rebuildArrayFoldBinds cert arrId idxId accId mulId binds k) =
      rebuildArrayFoldBinds cert arrId idxId accId mulId binds
        (replaceSelfTailCall fnName tailJp k) := by
  induction binds with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall,
        beq_eq_false_iff_ne.mpr hReadNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]
    · simp only [rebuildArrayFoldBinds, replaceSelfTailCall, ih]

private theorem replaceSelfTailCall_rebuildBody (fnName : String) (tailJp : JoinPointId)
    (params : List Param) (cert : ArrayFoldCert) (hReadNe : cert.readFn ≠ fnName) :
    replaceSelfTailCall fnName tailJp (rebuildArrayFoldBody fnName params cert) =
      rebuildArrayFoldTailJpBody tailJp params cert := by
  unfold rebuildArrayFoldBody rebuildArrayFoldTailJpBody rebuildArrayFoldCore
  dsimp only
  rw [replaceSelfTailCall_wrapAnyLits]
  congr 1
  simp only [replaceSelfTailCall]
  congr 1; congr 1
  cases cert.stepFirst <;> (
    simp only [↓reduceIte, Bool.false_eq_true, replaceSelfTailCallAlts, replaceSelfTailCallAlt]
    rw [replaceSelfTailCall_rebuildBinds fnName tailJp cert _ _ _ _ hReadNe]
    simp only [replaceSelfTailCall, isRetOf, beq_self_eq_true, Bool.and_self, ↓reduceIte])

private theorem isArrayFoldSubCode_wrapAnyLits (pre : List (VarId × LNIRType × Lit)) (k : Code) :
    isArrayFoldSubCode k = true → isArrayFoldSubCode (wrapAnyLits pre k) = true := by
  induction pre with
  | nil => exact id
  | cons hd tl ih =>
    rcases hd with ⟨dst, ty, l⟩
    intro hk; exact ih hk

private theorem isArrayFoldSubCode_rebuildBinds (cert : ArrayFoldCert)
    (arrId idxId accId mulId : VarId) (binds : List ArrayFoldBind) (k : Code) :
    isArrayFoldSubCode k = true →
    isArrayFoldSubCode (rebuildArrayFoldBinds cert arrId idxId accId mulId binds k) = true := by
  induction binds with
  | nil => exact id
  | cons b rest ih =>
    intro hk
    have hNext := ih hk
    cases b <;> exact hNext

private theorem isArrayFoldSubCode_rebuildBody (fnName : String) (params : List Param)
    (cert : ArrayFoldCert) :
    isArrayFoldSubCode (rebuildArrayFoldBody fnName params cert) = true := by
  unfold rebuildArrayFoldBody rebuildArrayFoldCore
  apply isArrayFoldSubCode_wrapAnyLits
  simp only [isArrayFoldSubCode]
  cases cert.stepFirst
  · simp only [Bool.false_eq_true, ↓reduceIte, isArrayFoldSubAlts, isArrayFoldSubAlt, Bool.and_true]
    simp only [isArrayFoldSubCode, Bool.true_and]
    exact isArrayFoldSubCode_rebuildBinds _ _ _ _ _ _ _ (by simp [isArrayFoldSubCode])
  · simp only [↓reduceIte, isArrayFoldSubAlts, isArrayFoldSubAlt, Bool.and_true]
    rw [Bool.and_eq_true_iff]
    exact ⟨isArrayFoldSubCode_rebuildBinds _ _ _ _ _ _ _ (by simp [isArrayFoldSubCode]),
           by simp [isArrayFoldSubCode]⟩

private theorem matchCases_replaceSelfTailCall {nv0 : VarId} {scrut : Val} {h : Heap}
    {srcEnv dstEnv env' : VarEnv} {fnName : String} {tailJp : JoinPointId}
    {alts : List (Alt Code)} {branch : Code}
    (hSub : isArrayFoldSubAlts alts = true)
    (hMax : Code.maxVarAltList alts < nv0)
    (hmc : matchCases scrut h srcEnv alts none = some (env', branch)) :
    env' = srcEnv ∧
    isArrayFoldSubCode branch = true ∧
    branch.maxVar < nv0 ∧
    matchCases scrut h dstEnv (replaceSelfTailCallAlts fnName tailJp alts) none =
      some (dstEnv, replaceSelfTailCall fnName tailJp branch) := by
  induction alts with
  | nil => simp [matchCases] at hmc
  | cons a rest ih =>
    cases a with
    | ctorAlt _ _ _ _ => simp [isArrayFoldSubAlts, isArrayFoldSubAlt] at hSub
    | litAlt l body =>
      simp only [isArrayFoldSubAlts, isArrayFoldSubAlt, Bool.and_eq_true] at hSub
      dsimp only [Code.maxVarAltList, Code.maxVarAlt] at hMax
      have hBodyMax : body.maxVar < nv0 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hMax
      have hRestMax : Code.maxVarAltList rest < nv0 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hMax
      simp only [replaceSelfTailCallAlts, replaceSelfTailCallAlt, matchCases] at hmc ⊢
      by_cases hEq : (evalLit l.normalized == scrut) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmc ⊢
        rcases hmc with ⟨rfl, rfl⟩
        exact ⟨rfl, hSub.1, hBodyMax, ⟨trivial, rfl⟩⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hmc ⊢
        exact ih hSub.2 hRestMax hmc

/-- **Fuel-Free Self-Tail-Call-to-Join-Point Simulation (`replaceSelfTailCall_sim`)**:
every terminating `OmniEvalDual` execution of `d.body` transfers by structural induction on the
evaluation derivation to `tailBody = rebuildArrayFoldTailJpBody tailJp d.params cert` (handling
both `< 4`-trip remainders and `stop ≤ idx` wrap-around traces with zero fuel arithmetic!). -/
private theorem replaceSelfTailCall_sim {progR progO : ProgEnv} {d : Decl}
    {nv0 : VarId} {tailJp : JoinPointId} {capTail : VarEnv} {jps0 : JPEnv}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hBodyMax : d.body.maxVar < nv0)
    (hBodySub : isArrayFoldSubCode d.body = true)
    {srcEnv : VarEnv} {srcJps : JPEnv} {h : Heap} {srcCode : Code} {Q : Val → Heap → Prop}
    (hDual : OmniEvalDual progR progO srcEnv srcJps h srcCode Q) :
    let tailBody := replaceSelfTailCall d.name tailJp d.body
    let jpsTail := JPEntry.mk tailJp d.params capTail jps0 tailBody ::
      jps0.filter (·.id != tailJp)
    srcJps = [] →
    isArrayFoldSubCode srcCode = true →
    srcCode.maxVar < nv0 →
    ∀ dstEnv : VarEnv,
      EnvAgreeBelow nv0 srcEnv dstEnv →
      OmniEval progO dstEnv jpsTail h (replaceSelfTailCall d.name tailJp srcCode) Q := by
  intro tailBody jpsTail
  induction hDual with
  | @ret srcEnv _ h x v Q hx hwf hQ =>
    intro _ _ hMax dstEnv hA
    dsimp only [Code.maxVar] at hMax
    exact .ret (hA x v hMax hx) hwf hQ
  | letLit _ ih =>
    intro hJps hSub hMax dstEnv hA
    dsimp only [isArrayFoldSubCode] at hSub
    dsimp only [Code.maxVar] at hMax
    exact .letLit (ih hJps hSub (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hMax)
      _ (envAgreeBelow_bind hA _ _))
  | @letOp srcEnv _ h dst ty op args argVals v k Q hm hop _ ih =>
    intro hJps hSub hMax dstEnv hA
    dsimp only [isArrayFoldSubCode] at hSub
    dsimp only [Code.maxVar] at hMax
    have hArgsLt : ∀ a ∈ args, (a : Nat) < nv0 := by
      intro a ha
      have h1 := (foldl_max_le args 0).2 a ha
      have h2 : args.foldl max 0 ≤ max dst (max (args.foldl max 0) k.maxVar) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hMax
    have hkLt : k.maxVar < nv0 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hMax
    exact .letOp (mapM_envAgreeBelow hA hArgsLt hm) hop
      (ih hJps hSub hkLt _ (envAgreeBelow_bind hA dst v))
  | alloc _ _ _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | reuse _ _ _ _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | rcInc _ _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | rcDec _ _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | jp _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | jmp _ _ _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | guardTrue _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | guardFalse _ _ _ => intro _ hSub; simp [isArrayFoldSubCode] at hSub
  | @cases srcEnv _ h scrut scrutVal alts def? env' branch Q hsc hmc _ ih =>
    intro hJps hSub hMax dstEnv hA
    cases def? with
    | some _ => simp [isArrayFoldSubCode] at hSub
    | none =>
      dsimp only [isArrayFoldSubCode] at hSub
      dsimp only [Code.maxVar] at hMax
      have hScLt : (scrut : Nat) < nv0 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hMax
      have hAltsLt : Code.maxVarAltList alts < nv0 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hMax
      obtain ⟨rfl, hBrSub, hBrMax, hmc'⟩ :=
        matchCases_replaceSelfTailCall (dstEnv := dstEnv) (fnName := d.name) (tailJp := tailJp)
          hSub hAltsLt hmc
      exact .cases (hA scrut scrutVal hScLt hsc) hmc' (ih hJps hBrSub hBrMax dstEnv hA)
  | @callExtern srcEnv _ h dst ty fn args argVals k Q Qmid hm hnoR hnoO hext _ ihK =>
    intro hJps hSub hMax dstEnv hA
    dsimp only [isArrayFoldSubCode] at hSub
    dsimp only [Code.maxVar] at hMax
    have hFnNe : (fn == d.name) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hEq; subst hEq; rw [hfindD] at hnoR; cases hnoR
    have hArgsLt : ∀ a ∈ args, (a : Nat) < nv0 := by
      intro a ha
      have h1 := (foldl_max_le args 0).2 a ha
      have h2 : args.foldl max 0 ≤ max dst (max (args.foldl max 0) k.maxVar) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hMax
    have hkLt : k.maxVar < nv0 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hMax
    simp only [replaceSelfTailCall, hFnNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact .callExtern (mapM_envAgreeBelow hA hArgsLt hm) hnoO hext
      (fun v hMid hQm => ihK v hMid hQm hJps hSub hkLt _ (envAgreeBelow_bind hA dst v))
  | @callInternal srcEnv _ h dst ty fn args argVals dR cEnvR dO cEnvO k Q Qmid
      hm hfR hbR hcR hfO hbO hcO hK ihCallee ihK =>
    intro hJps hSub hMax dstEnv hA
    dsimp only [isArrayFoldSubCode] at hSub
    dsimp only [Code.maxVar] at hMax
    have hArgsLt : ∀ a ∈ args, (a : Nat) < nv0 := by
      intro a ha
      have h1 := (foldl_max_le args 0).2 a ha
      have h2 : args.foldl max 0 ≤ max dst (max (args.foldl max 0) k.maxVar) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hMax
    have hkLt : k.maxVar < nv0 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hMax
    have hmDst := mapM_envAgreeBelow hA hArgsLt hm
    simp only [replaceSelfTailCall]
    by_cases hTail : (fn == d.name && isRetOf dst k) = true
    · simp only [hTail, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hTail with ⟨hFnB, hRetB⟩
      have hFnEq : fn = d.name := beq_iff_eq.mp hFnB
      subst hFnEq
      rw [hfindD] at hfR; injection hfR with hdEq; subst hdEq
      have hkEq : k = .ret dst := by
        cases k <;> simp [isRetOf] at hRetB
        exact congrArg Code.ret hRetB
      obtain ⟨hAVLen, hCEq⟩ := bindParamList_inv hbR; subst hCEq
      have hjfTail : jpsTail.find? (·.id == tailJp) =
          some (.mk tailJp d.params capTail jps0 tailBody) := by
        simp only [jpsTail, List.find?_cons, JPEntry.id, beq_self_eq_true]
      have hbTail := bindParamList_eq_some hAVLen capTail
      have hCalleeTail := ihCallee rfl hBodySub hBodyMax
        (bindParamsTotal d.params argVals capTail)
        (envAgreeBelow_bindParams d.params argVals (envAgreeBelow_nil nv0 capTail))
      refine .jmp hmDst hjfTail hbTail (OmniEval.mono hCalleeTail ?_)
      intro v hMid hQm
      have hRetK := hK v hMid hQm
      rw [hkEq] at hRetK
      cases hRetK with
      | ret hx _ hQOut =>
        rw [lookup_self] at hx; injection hx with hvEq; subst hvEq
        exact hQOut
    · simp only [hTail, Bool.false_eq_true, ↓reduceIte]
      exact .callInternal hmDst hfO hbO hcO
        (fun v hMid hQm => ihK v hMid hQm hJps hSub hkLt _ (envAgreeBelow_bind hA dst v))

/-! ## 4. Single-Iteration Peeling & 4-Way Estrin `fastBody` Induction -/

private theorem inv_eq_idxTy {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize)
    {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.eq idxTy) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word idxTy a ∧ v2 = .word idxTy b ∧
      out = .word .i1 (if a == b then 1#64 else 0#64) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      simp only [clamp_idxTy hTy]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_add_idxTy {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize)
    {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.add idxTy) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word idxTy a ∧ v2 = .word idxTy b ∧
      out = .word idxTy (a + b) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      simp only [clamp_idxTy hTy]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_mul64 {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.mul .i64) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word .i64 a ∧ v2 = .word .i64 b ∧ out = .word .i64 (a * b) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      simp only [clamp64]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_add64 {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.add .i64) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word .i64 a ∧ v2 = .word .i64 b ∧ out = .word .i64 (a + b) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      simp only [clamp64]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_projScalar64 {off : Nat} {v1 out : Val} {h : Heap}
    (hop : evalPrimOp (.projScalar off .i64) [v1] h = some out) :
    ∃ bv : BitVec 64, out = .word .i64 bv := by
  cases v1 with
  | word _ _ | imm _ | unit => simp [evalPrimOp] at hop
  | ptr a =>
    dsimp only [evalPrimOp, Option.bind_eq_bind] at hop
    cases hLk : h.lookup? a with
    | none => simp [hLk] at hop
    | some o =>
      simp only [hLk, Option.bind_some] at hop
      split at hop
      · cases hop
      · cases hSc : lookupScalarAtByte? (off - o.objs.length * 8) .i64 o.scalars with
        | none => simp [hSc] at hop
        | some bv =>
          simp only [hSc, Option.bind_some, Option.some.injEq] at hop
          exact ⟨bv, hop.symm⟩

private theorem inv_unbox_sc {s : ScalarTy} {v1 out : Val} {h : Heap}
    (hop : evalPrimOp (.unbox s) [v1] h = some out) :
    ∃ bv : BitVec 64, out = .word s bv := by
  cases v1 with
  | word _ _ | ptr _ | unit => simp [evalPrimOp] at hop
  | imm n =>
    dsimp only [evalPrimOp] at hop
    split at hop <;> cases hop
    exact ⟨_, rfl⟩

private theorem inv_zext_to64 {s : ScalarTy} {v1 out : Val} {h : Heap}
    (hop : evalPrimOp (.zext s .i64) [v1] h = some out) :
    ∃ bv : BitVec 64, out = .word .i64 bv := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word sa a =>
    dsimp only [evalPrimOp] at hop
    split at hop <;> cases hop
    exact ⟨_, rfl⟩

private theorem inv_zext_i1_i8 {v1 out : Val} {h : Heap}
    (hop : evalPrimOp (.zext .i1 .i8) [v1] h = some out) :
    ∃ a : BitVec 64, v1 = .word .i1 a ∧ out = .word .i8 (ScalarTy.i1.clamp a) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    dsimp only [evalPrimOp] at hop
    split at hop <;> cases hop
    rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, _⟩
    have hcl : ScalarTy.i8.clamp (ScalarTy.i1.clamp a) = ScalarTy.i1.clamp a := by
      unfold ScalarTy.clamp ScalarTy.mask64
      simp only [BitVec.and_assoc]; rfl
    rw [hcl]; exact ⟨a, rfl, rfl⟩

/-- Target `progO` call witness for `cert.readFn` (internal or external). -/
private def CallReadProgO (progO : ProgEnv) (fn : String) (argVals : List Val)
    (h : Heap) (Qmid : Val → Heap → Prop) : Prop :=
  (∃ dO cEnvO,
    progO.decls.find? (·.name == fn) = some dO ∧
    bindParamList dO.params argVals [] = some cEnvO ∧
    OmniEval progO cEnvO [] h dO.body Qmid) ∨
  (progO.decls.find? (·.name == fn) = none ∧
   progO.extCall fn argVals h Qmid)

private theorem emit_callReadProgO {progO : ProgEnv} {env : VarEnv} {jps : JPEnv}
    {h : Heap} {dst : VarId} {fn : String} {args : List VarId} {argVals : List Val}
    {k : Code} {Q Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals)
    (hCall : CallReadProgO progO fn argVals h Qmid)
    (hK : ∀ v hMid, Qmid v hMid → OmniEval progO (env.bind dst v) jps hMid k Q) :
    OmniEval progO env jps h (.call dst .obj fn args k) Q := by
  rcases hCall with ⟨dO, cEnvO, hfO, hbO, hcO⟩ | ⟨hnO, hext⟩
  · exact .callInternal hm hfO hbO hcO hK
  · exact .callExtern hm hnO hext hK

/-- Pure projection witness matching `emitArrayElemRead`. -/
private def ElemProjWitness (ep : ElemProj) (vElem : Val) (h : Heap) (tBv : BitVec 64) : Prop :=
  match ep with
  | .projScalar64 off =>
    evalPrimOp (.projScalar off .i64) [vElem] h = some (.word .i64 tBv)
  | .unbox64 =>
    evalPrimOp (.unbox .i64) [vElem] h = some (.word .i64 tBv)
  | .unboxZext64 s =>
    ∃ vU, evalPrimOp (.unbox s) [vElem] h = some vU ∧
          evalPrimOp (.zext s .i64) [vU] h = some (.word .i64 tBv)

private theorem elemProjWitness_det {ep : ElemProj} {vElem : Val} {h : Heap} {t1 t2 : BitVec 64}
    (h1 : ElemProjWitness ep vElem h t1) (h2 : ElemProjWitness ep vElem h t2) :
    t1 = t2 := by
  cases ep with
  | projScalar64 off =>
    dsimp [ElemProjWitness] at h1 h2
    rw [h1] at h2; injection h2 with e; injection e
  | unbox64 =>
    dsimp [ElemProjWitness] at h1 h2
    rw [h1] at h2; injection h2 with e; injection e
  | unboxZext64 s =>
    dsimp [ElemProjWitness] at h1 h2
    rcases h1 with ⟨vU1, hu1, hz1⟩
    rcases h2 with ⟨vU2, hu2, hz2⟩
    rw [hu1] at hu2; injection hu2 with eu; subst eu
    rw [hz1] at hz2; injection hz2 with ez; injection ez

private def mkIdxAccVals (baseVals : List Val) (idxSlot accSlot : Nat)
    (idxTy : ScalarTy) (idxBv accBv : BitVec 64) : List Val :=
  (List.range baseVals.length).map fun k =>
    if k == idxSlot then .word idxTy idxBv
    else if k == accSlot then .word .i64 accBv
    else baseVals[k]?.getD .unit

private theorem mkIdxAccVals_length (baseVals : List Val) (idxSlot accSlot : Nat)
    (idxTy : ScalarTy) (idxBv accBv : BitVec 64) :
    (mkIdxAccVals baseVals idxSlot accSlot idxTy idxBv accBv).length = baseVals.length := by
  simp [mkIdxAccVals]

private theorem mkIdxAccVals_getElem? (baseVals : List Val) (idxSlot accSlot : Nat)
    (idxTy : ScalarTy) (idxBv accBv : BitVec 64) {k : Nat} (hk : k < baseVals.length) :
    (mkIdxAccVals baseVals idxSlot accSlot idxTy idxBv accBv)[k]? =
      some (if k == idxSlot then .word idxTy idxBv
            else if k == accSlot then .word .i64 accBv
            else baseVals[k]?.getD .unit) := by
  unfold mkIdxAccVals
  rw [List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem applyArrayPreLits_inv {progR progO : ProgEnv} {paramIds : List VarId}
    {idxTy : ScalarTy} (hTy : idxTy = .i64 ∨ idxTy = .usize) :
    ∀ (ones : List VarId) (pre : List (VarId × LNIRType × Lit)) (onesOut : List VarId)
      {env : VarEnv} {jps : JPEnv} {h : Heap} {k : Code} {Q : Val → Heap → Prop},
      applyArrayPreLits paramIds idxTy ones pre = some onesOut →
      (∀ v ∈ ones, env.lookup? v = some (.word idxTy 1#64)) →
      OmniEvalDual progR progO env jps h (wrapAnyLits pre k) Q →
      ∃ envPre,
        (∀ x, paramIds.contains x = true → envPre.lookup? x = env.lookup? x) ∧
        (∀ v ∈ onesOut, envPre.lookup? v = some (.word idxTy 1#64)) ∧
        OmniEvalDual progR progO envPre jps h k Q
  | ones, [], onesOut, env, _, _, _, _, hApp, hOnes, hEv => by
    simp only [applyArrayPreLits, Option.some.injEq] at hApp; subst hApp
    exact ⟨env, fun _ _ => rfl, hOnes, hEv⟩
  | ones, (dst, ty, l) :: rest, onesOut, env, _, _, _, _, hApp, hOnes, hEv => by
    unfold applyArrayPreLits at hApp
    by_cases hC : paramIds.contains dst = true
    · rw [hC] at hApp; simp at hApp
    · have hCF : paramIds.contains dst = false := Bool.eq_false_of_ne_true hC
      rw [hCF] at hApp; simp only [Bool.false_eq_true, ↓reduceIte] at hApp
      cases hEv with
      | letLit hk =>
        let env1 := env.bind dst (evalLit l)
        let ones0 := ones.filter (· != dst)
        let ones1 :=
          match ty, l with
          | .scalar s, .word s' bv =>
            if s == idxTy && s' == idxTy && idxTy.clamp bv == 1#64 then dst :: ones0 else ones0
          | _, _ => ones0
        have hOnes0 : ∀ v ∈ ones0, env1.lookup? v = some (.word idxTy 1#64) := by
          intro v hv
          simp only [ones0, List.mem_filter, bne_iff_ne] at hv
          dsimp [env1]; rw [lookup_ne hv.2]; exact hOnes v hv.1
        have hOnes1 : ∀ v ∈ ones1, env1.lookup? v = some (.word idxTy 1#64) := by
          dsimp only [ones1]
          cases ty with
          | obj | unit => exact hOnes0
          | scalar s =>
            cases l with
            | imm _ | unit => exact hOnes0
            | word s' bv =>
              dsimp only
              by_cases hOk : (s == idxTy && s' == idxTy && idxTy.clamp bv == 1#64) = true
              · simp only [hOk, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                rcases hOk with ⟨⟨rfl, rfl⟩, hCl1⟩
                intro v hv
                rcases List.mem_cons.mp hv with rfl | htl
                · dsimp [env1]; rw [lookup_self]; simp [evalLit, hCl1]
                · exact hOnes0 v htl
              · simp only [hOk, Bool.false_eq_true, ↓reduceIte]; exact hOnes0
        obtain ⟨envPre, hPP, hOnesOut, hkOut⟩ := applyArrayPreLits_inv hTy ones1 rest onesOut hApp hOnes1 hk
        refine ⟨envPre, ?_, hOnesOut, hkOut⟩
        intro x hx
        have hne : x ≠ dst := by intro hEq; subst hEq; rw [hx] at hCF; cases hCF
        rw [hPP x hx]; dsimp [env1]; exact lookup_ne hne

private theorem arrayFold_entry_idx_stop {progR progO : ProgEnv} {d : Decl} {nv0 : VarId}
    {cert : ArrayFoldCert} {env : VarEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hValid : validArrayFoldCert d nv0 cert = true)
    (hTy : cert.idxTy = .i64 ∨ cert.idxTy = .usize)
    (hDual : OmniEvalDual progR progO env [] h (rebuildArrayFoldBody d.name d.params cert) Q) :
    let (_, idxId, stopId, _, _) := arrayFoldParamIds d.params cert
    ∃ idx0 stop0 : BitVec 64,
      env.lookup? idxId = some (.word cert.idxTy idx0) ∧
      env.lookup? stopId = some (.word cert.idxTy stop0) := by
  unfold validArrayFoldCert at hValid; dsimp only at hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  obtain ⟨_, hValid⟩ := unpack_if_not_false hValid
  cases hpArr : d.params[cert.arrSlot]? with
  | none => simp [hpArr] at hValid
  | some pArr =>
    cases hpIdx : d.params[cert.idxSlot]? with
    | none => simp [hpArr, hpIdx] at hValid
    | some pIdx =>
      cases hpStop : d.params[cert.stopSlot]? with
      | none => simp [hpArr, hpIdx, hpStop] at hValid
      | some pStop =>
        cases hpAcc : d.params[cert.accSlot]? with
        | none => simp [hpArr, hpIdx, hpStop, hpAcc] at hValid
        | some pAcc =>
          cases hpMul : d.params[cert.mulSlot]? with
          | none => simp [hpArr, hpIdx, hpStop, hpAcc, hpMul] at hValid
          | some pMul =>
            simp only [hpArr, hpIdx, hpStop, hpAcc, hpMul] at hValid
            split at hValid; · cases hValid
            split at hValid; · cases hValid
            cases hApp : applyArrayPreLits (d.params.map (·.id)) cert.idxTy [] cert.preLits with
            | none => simp [hApp] at hValid
            | some onesPre =>
              unfold rebuildArrayFoldBody rebuildArrayFoldCore at hDual
              obtain ⟨envPre, hPP, _, hAfter⟩ :=
                applyArrayPreLits_inv hTy [] cert.preLits onesPre hApp (fun _ h => nomatch h) hDual
              have hIdxMem : (d.params.map (·.id)).contains pIdx.id = true :=
                List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpIdx))
              have hStopMem : (d.params.map (·.id)).contains pStop.id = true :=
                List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpStop))
              have hIdEq : (arrayFoldParamIds d.params cert).2.1 = pIdx.id ∧
                  (arrayFoldParamIds d.params cert).2.2.1 = pStop.id := by
                simp [arrayFoldParamIds, hpIdx, hpStop]
              dsimp only
              rw [hIdEq.1, hIdEq.2]
              cases hAfter with
              | letOp hm hop _ =>
                cases hl : cert.idxLeft
                · rw [hl] at hm
                  simp only [hpIdx, hpStop, Bool.false_eq_true, ↓reduceIte,
                    Option.map_some, Option.getD_some] at hm
                  obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
                  obtain ⟨a, b, rfl, rfl, _⟩ := inv_eq_idxTy hTy hop
                  rw [hPP pStop.id hStopMem] at hv1
                  rw [hPP pIdx.id hIdxMem] at hv2
                  exact ⟨b, a, hv2, hv1⟩
                · rw [hl] at hm
                  simp only [hpIdx, hpStop, ↓reduceIte,
                    Option.map_some, Option.getD_some] at hm
                  obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
                  obtain ⟨a, b, rfl, rfl, _⟩ := inv_eq_idxTy hTy hop
                  rw [hPP pIdx.id hIdxMem] at hv1
                  rw [hPP pStop.id hStopMem] at hv2
                  exact ⟨a, b, hv1, hv2⟩

private structure PostReadInv (cert : ArrayFoldCert) (paramIds : List VarId)
    (idxId accId mulId : VarId) (curIdx : BitVec 64) (vElem : Val) (h1 : Heap)
    (srcEnv : VarEnv) (st : ArrayFoldSymState) (env : VarEnv) : Prop where
  hpPres  : ∀ x, paramIds.contains x = true → env.lookup? x = srcEnv.lookup? x
  hRC1    : st.readCount = 1
  hOnes   : ∀ v ∈ st.idxOnes, env.lookup? v = some (.word cert.idxTy 1#64)
  hElems  : ∀ v ∈ st.elemVars, env.lookup? v = some vElem
  hUnbox  : ∀ v ∈ st.unboxVars, ∃ s vU,
              cert.elemProj = .unboxZext64 s ∧
              evalPrimOp (.unbox s) [vElem] h1 = some vU ∧
              env.lookup? v = some vU
  hTerms  : ∀ v ∈ st.termVars, ∃ tBv,
              ElemProjWitness cert.elemProj vElem h1 tBv ∧
              env.lookup? v = some (.word .i64 tBv)
  hAxs    : ∀ v ∈ st.axVars, ∃ accBv xBv,
              srcEnv.lookup? accId = some (.word .i64 accBv) ∧
              srcEnv.lookup? mulId = some (.word .i64 xBv) ∧
              env.lookup? v = some (.word .i64 (accBv * xBv))
  hAccNs  : ∀ v ∈ st.accNexts, ∃ accBv xBv tBv,
              ElemProjWitness cert.elemProj vElem h1 tBv ∧
              srcEnv.lookup? accId = some (.word .i64 accBv) ∧
              srcEnv.lookup? mulId = some (.word .i64 xBv) ∧
              env.lookup? v = some (.word .i64 (accBv * xBv + tBv))
  hIdxNs  : ∀ v ∈ st.idxNexts, env.lookup? v = some (.word cert.idxTy (curIdx + 1#64))

private theorem postReadInv_erase_bind {cert : ArrayFoldCert} {paramIds : List VarId}
    {idxId accId mulId dst : VarId} {curIdx : BitVec 64} {vElem vNew : Val} {h1 : Heap}
    {srcEnv env : VarEnv} {st : ArrayFoldSymState}
    (hNC : paramIds.contains dst = false)
    (hInv : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st env) :
    PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv
      (eraseArrayFoldVar st dst) (env.bind dst vNew) := by
  refine {
    hpPres := fun x hx => by
      have hne : x ≠ dst := by intro hEq; subst hEq; rw [hx] at hNC; cases hNC
      rw [lookup_ne hne]; exact hInv.hpPres x hx
    hRC1 := hInv.hRC1
    hOnes := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hOnes v hv.1
    hElems := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hElems v hv.1
    hUnbox := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hUnbox v hv.1
    hTerms := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hTerms v hv.1
    hAxs := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hAxs v hv.1
    hAccNs := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hAccNs v hv.1
    hIdxNs := fun v hv => by
      simp only [eraseArrayFoldVar, List.mem_filter, bne_iff_ne] at hv
      rw [lookup_ne hv.2]; exact hInv.hIdxNs v hv.1
  }

private theorem validatePostRead_inv {progR progO : ProgEnv} {cert : ArrayFoldCert}
    {paramIds : List VarId} {arrId idxId accId mulId : VarId} {curIdx : BitVec 64}
    {vElem : Val} {h1 : Heap} {srcEnv : VarEnv} {endStep : Code} {Q : Val → Heap → Prop}
    (hTy : cert.idxTy = .i64 ∨ cert.idxTy = .usize)
    (hIdxMem : paramIds.contains idxId = true)
    (hAccMem : paramIds.contains accId = true)
    (hMulMem : paramIds.contains mulId = true)
    (hSrcIdx : srcEnv.lookup? idxId = some (.word cert.idxTy curIdx)) :
    ∀ (binds : List ArrayFoldBind) (st stEnd : ArrayFoldSymState) (env : VarEnv),
      validateArrayFoldBinds paramIds cert st binds = some stEnd →
      PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st env →
      OmniEvalDual progR progO env [] h1
        (rebuildArrayFoldBinds cert arrId idxId accId mulId binds endStep) Q →
      ∃ envEnd,
        PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv stEnd envEnd ∧
        OmniEvalDual progR progO envEnd [] h1 endStep Q
  | [], st, stEnd, env, hVal, hInv, hEv => by
    simp only [validateArrayFoldBinds, Option.some.injEq] at hVal; subst hVal
    exact ⟨env, hInv, hEv⟩
  | b :: rest, st, stEnd, env, hVal, hInv, hEv => by
    simp only [validateArrayFoldBinds, Option.bind_eq_bind] at hVal
    cases hSt : stepArrayFoldSym paramIds cert st b with
    | none => simp [hSt] at hVal
    | some st1 =>
      rw [hSt] at hVal; dsimp only [Option.bind_some] at hVal
      unfold stepArrayFoldSym at hSt
      unfold rebuildArrayFoldBinds at hEv
      cases b with
      | readElem dst =>
        rw [hInv.hRC1] at hSt; simp at hSt
      | lit dst ty l =>
        obtain ⟨hCF, hSt⟩ := ite_none_opt_eq_some hSt
        injection hSt with hSt
        cases hEv with
        | letLit hk =>
          have hBase := postReadInv_erase_bind (vNew := evalLit l) hCF hInv
          have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
              (env.bind dst (evalLit l)) := by
            rw [← hSt]
            refine { hBase with hOnes := ?_ }
            dsimp only
            cases ty with
            | obj | unit => exact hBase.hOnes
            | scalar s =>
              cases l with
              | imm _ | unit => exact hBase.hOnes
              | word s' bv =>
                dsimp only
                by_cases hOk : (s == cert.idxTy && s' == cert.idxTy && cert.idxTy.clamp bv == 1#64) = true
                · simp only [hOk, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                  rcases hOk with ⟨⟨rfl, rfl⟩, hCl1⟩
                  intro v hv
                  rcases List.mem_cons.mp hv with rfl | htl
                  · rw [lookup_self]; simp [evalLit, hCl1]
                  · exact hBase.hOnes v htl
                · simp only [hOk, Bool.false_eq_true, ↓reduceIte]; exact hBase.hOnes
          exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | proj64 dst elemV off =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        rcases Bool.or_eq_false_iff.mp hBadF with ⟨hBad12, hElemNB⟩
        have hCF := (Bool.or_eq_false_iff.mp hBad12).1
        have hElemMem : elemV ∈ st.elemVars :=
          List.contains_iff_mem.mp (bool_true_of_not_false (fun hf => by rw [hf] at hElemNB; cases hElemNB))
        cases hEp : cert.elemProj with
        | unbox64 | unboxZext64 _ => rw [hEp] at hSt; simp at hSt
        | projScalar64 off' =>
          rw [hEp] at hSt; dsimp only at hSt
          obtain ⟨hOff, hStEq⟩ := ite_some_eq_some hSt
          clear hSt
          have hOffEq : off = off' := beq_iff_eq.mp hOff; subst hOffEq
          cases hEv with
          | letOp hm hop hk =>
            obtain ⟨ve, hve, rfl⟩ := inv_mapM1 hm
            rw [hInv.hElems elemV hElemMem] at hve; injection hve with e; subst e
            obtain ⟨tBv, rfl⟩ := inv_projScalar64 hop
            have hBase := postReadInv_erase_bind (vNew := .word .i64 tBv) hCF hInv
            have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
                (env.bind dst (.word .i64 tBv)) := by
              rw [← hStEq]
              refine { hBase with hTerms := ?_ }
              intro v hv
              rcases List.mem_cons.mp hv with rfl | htl
              · exact ⟨tBv, by simpa [ElemProjWitness, hEp] using hop, lookup_self ..⟩
              · exact hBase.hTerms v htl
            exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | unboxSc dst elemV s =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        rcases Bool.or_eq_false_iff.mp hBadF with ⟨hBad12, hElemNB⟩
        have hCF := (Bool.or_eq_false_iff.mp hBad12).1
        have hElemMem : elemV ∈ st.elemVars :=
          List.contains_iff_mem.mp (bool_true_of_not_false (fun hf => by rw [hf] at hElemNB; cases hElemNB))
        cases hEp : cert.elemProj with
        | projScalar64 _ => rw [hEp] at hSt; simp at hSt
        | unbox64 =>
          rw [hEp] at hSt; dsimp only at hSt
          obtain ⟨hs64, hStEq⟩ := ite_some_eq_some hSt
          clear hSt
          have hsEq : s = .i64 := beq_iff_eq.mp hs64; subst hsEq
          cases hEv with
          | letOp hm hop hk =>
            obtain ⟨ve, hve, rfl⟩ := inv_mapM1 hm
            rw [hInv.hElems elemV hElemMem] at hve; injection hve with e; subst e
            obtain ⟨tBv, rfl⟩ := inv_unbox_sc hop
            have hBase := postReadInv_erase_bind (vNew := .word .i64 tBv) hCF hInv
            have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
                (env.bind dst (.word .i64 tBv)) := by
              rw [← hStEq]
              refine { hBase with hTerms := ?_ }
              intro v hv
              rcases List.mem_cons.mp hv with rfl | htl
              · exact ⟨tBv, by simpa [ElemProjWitness, hEp] using hop, lookup_self ..⟩
              · exact hBase.hTerms v htl
            exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
        | unboxZext64 s' =>
          rw [hEp] at hSt; dsimp only at hSt
          obtain ⟨hsOk, hStEq⟩ := ite_some_eq_some hSt
          clear hSt
          simp only [Bool.and_eq_true, beq_iff_eq] at hsOk
          have hsEq := hsOk.1; subst hsEq
          cases hEv with
          | @letOp _ _ _ _ _ _ _ _ vU _ _ hm hop hk =>
            obtain ⟨ve, hve, rfl⟩ := inv_mapM1 hm
            rw [hInv.hElems elemV hElemMem] at hve; injection hve with e; subst e
            have hBase := postReadInv_erase_bind (vNew := vU) hCF hInv
            have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
                (env.bind dst vU) := by
              rw [← hStEq]
              refine { hBase with hUnbox := ?_ }
              intro v hv
              rcases List.mem_cons.mp hv with rfl | htl
              · exact ⟨s, vU, hEp, hop, lookup_self ..⟩
              · exact hBase.hUnbox v htl
            exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | zext64 dst srcV s =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        rcases Bool.or_eq_false_iff.mp hBadF with ⟨hBad12, hUnboxNB⟩
        have hCF := (Bool.or_eq_false_iff.mp hBad12).1
        have hUnboxMem : srcV ∈ st.unboxVars :=
          List.contains_iff_mem.mp (bool_true_of_not_false (fun hf => by rw [hf] at hUnboxNB; cases hUnboxNB))
        cases hEp : cert.elemProj with
        | projScalar64 _ | unbox64 => rw [hEp] at hSt; simp at hSt
        | unboxZext64 s' =>
          rw [hEp] at hSt; dsimp only at hSt
          obtain ⟨hsOk, hStEq⟩ := ite_some_eq_some hSt
          clear hSt
          have hsEq : s = s' := beq_iff_eq.mp hsOk; subst hsEq
          cases hEv with
          | letOp hm hop hk =>
            obtain ⟨vu, hvu, rfl⟩ := inv_mapM1 hm
            obtain ⟨s0, vU0, hEp0, hopU, hLkU⟩ := hInv.hUnbox srcV hUnboxMem
            rw [hEp] at hEp0; injection hEp0 with es; subst es
            rw [hLkU] at hvu; injection hvu with eu; subst eu
            obtain ⟨tBv, rfl⟩ := inv_zext_to64 hop
            have hBase := postReadInv_erase_bind (vNew := .word .i64 tBv) hCF hInv
            have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
                (env.bind dst (.word .i64 tBv)) := by
              rw [← hStEq]
              refine { hBase with hTerms := ?_ }
              intro v hv
              rcases List.mem_cons.mp hv with rfl | htl
              · exact ⟨tBv, by simp [ElemProjWitness, hEp]; exact ⟨vU0, hopU, hop⟩, lookup_self ..⟩
              · exact hBase.hTerms v htl
            exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | mulAccX dst accLeft =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        injection hSt with hSt
        have hCF := (Bool.or_eq_false_iff.mp hBadF).1
        cases hEv with
        | @letOp _ _ _ _ _ _ _ _ vAx _ _ hm hop hk =>
          obtain ⟨accBv, xBv, hSrcAcc, hSrcMul, hvAxEq⟩ :
              ∃ accBv xBv : BitVec 64,
                srcEnv.lookup? accId = some (.word .i64 accBv) ∧
                srcEnv.lookup? mulId = some (.word .i64 xBv) ∧
                vAx = .word .i64 (accBv * xBv) := by
            cases accLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_mul64 hop
              rw [hInv.hpPres mulId hMulMem] at hv1
              rw [hInv.hpPres accId hAccMem] at hv2
              exact ⟨b, a, hv2, hv1, congrArg (Val.word .i64) (BitVec.mul_comm a b)⟩
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_mul64 hop
              rw [hInv.hpPres accId hAccMem] at hv1
              rw [hInv.hpPres mulId hMulMem] at hv2
              exact ⟨a, b, hv1, hv2, rfl⟩
          subst hvAxEq
          have hBase := postReadInv_erase_bind (vNew := .word .i64 (accBv * xBv)) hCF hInv
          have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
              (env.bind dst (.word .i64 (accBv * xBv))) := by
            rw [← hSt]
            refine { hBase with hAxs := ?_ }
            intro v hv
            rcases List.mem_cons.mp hv with rfl | htl
            · exact ⟨accBv, xBv, hSrcAcc, hSrcMul, lookup_self ..⟩
            · exact hBase.hAxs v htl
          exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | addAxTerm dst lhs rhs =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        have hCF := (Bool.or_eq_false_iff.mp hBadF).1
        obtain ⟨hOrder, hSt⟩ := ite_some_eq_some hSt
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hOrder
        cases hEv with
        | @letOp _ _ _ _ _ _ _ _ vAdd _ _ hm hop hk =>
          obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
          obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_add64 hop
          obtain ⟨accBv, xBv, tBv, hWitness, hSrcAcc, hSrcMul, hSumEq⟩ :
              ∃ accBv xBv tBv : BitVec 64,
                ElemProjWitness cert.elemProj vElem h1 tBv ∧
                srcEnv.lookup? accId = some (.word .i64 accBv) ∧
                srcEnv.lookup? mulId = some (.word .i64 xBv) ∧
                a + b = accBv * xBv + tBv := by
            rcases hOrder with ⟨hAxL, hTmR⟩ | ⟨hAxR, hTmL⟩
            · obtain ⟨accBv, xBv, hSA, hSM, hLkAx⟩ := hInv.hAxs lhs hAxL
              obtain ⟨tBv, hW, hLkTm⟩ := hInv.hTerms rhs hTmR
              rw [hLkAx] at hv1; rw [hLkTm] at hv2
              have ea := some_word_inj hv1; have eb := some_word_inj hv2
              subst ea eb
              exact ⟨accBv, xBv, tBv, hW, hSA, hSM, rfl⟩
            · obtain ⟨accBv, xBv, hSA, hSM, hLkAx⟩ := hInv.hAxs rhs hAxR
              obtain ⟨tBv, hW, hLkTm⟩ := hInv.hTerms lhs hTmL
              rw [hLkTm] at hv1; rw [hLkAx] at hv2
              have ea := some_word_inj hv1; have eb := some_word_inj hv2
              subst ea eb
              exact ⟨accBv, xBv, tBv, hW, hSA, hSM, BitVec.add_comm tBv (accBv * xBv)⟩
          rw [hSumEq] at hk
          have hBase := postReadInv_erase_bind (vNew := .word .i64 (accBv * xBv + tBv)) hCF hInv
          have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
              (env.bind dst (.word .i64 (accBv * xBv + tBv))) := by
            rw [← hSt]
            refine { hBase with hAccNs := ?_ }
            intro v hv
            rcases List.mem_cons.mp hv with rfl | htl
            · exact ⟨accBv, xBv, tBv, hWitness, hSrcAcc, hSrcMul, lookup_self ..⟩
            · exact hBase.hAccNs v htl
          exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk
      | incIdx dst oneV idxLeft =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        injection hSt with hSt
        rcases Bool.or_eq_false_iff.mp hBadF with ⟨hBad12, hOneNB⟩
        have hCF := (Bool.or_eq_false_iff.mp hBad12).1
        have hOneMem : oneV ∈ st.idxOnes :=
          List.contains_iff_mem.mp (bool_true_of_not_false (fun hf => by rw [hf] at hOneNB; cases hOneNB))
        cases hEv with
        | @letOp _ _ _ _ _ _ _ _ vInc _ _ hm hop hk =>
          have hEnvIdx : env.lookup? idxId = some (.word cert.idxTy curIdx) :=
            (hInv.hpPres idxId hIdxMem).trans hSrcIdx
          have hEnvOne : env.lookup? oneV = some (.word cert.idxTy 1#64) := hInv.hOnes oneV hOneMem
          have hvIncEq : vInc = .word cert.idxTy (curIdx + 1#64) := by
            cases idxLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_add_idxTy hTy hop
              rw [hEnvOne] at hv1; rw [hEnvIdx] at hv2
              have ea := some_word_inj hv1; have eb := some_word_inj hv2
              subst ea eb
              exact congrArg (Val.word cert.idxTy) (BitVec.add_comm 1#64 curIdx)
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_add_idxTy hTy hop
              rw [hEnvIdx] at hv1; rw [hEnvOne] at hv2
              have ea := some_word_inj hv1; have eb := some_word_inj hv2
              subst ea eb; rfl
          subst hvIncEq
          have hBase := postReadInv_erase_bind (vNew := .word cert.idxTy (curIdx + 1#64)) hCF hInv
          have hInv1 : PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv st1
              (env.bind dst (.word cert.idxTy (curIdx + 1#64))) := by
            rw [← hSt]
            refine { hBase with hIdxNs := ?_ }
            intro v hv
            rcases List.mem_cons.mp hv with rfl | htl
            · exact lookup_self ..
            · exact hBase.hIdxNs v htl
          exact validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx rest st1 stEnd _ hVal hInv1 hk

/-- Walk `cert.stepBinds` from `readCount = 0` up to the unique `.readElem` call, preserving `h`! -/
private theorem splitAtReadElem_inv {progR progO : ProgEnv} {cert : ArrayFoldCert}
    {paramIds : List VarId} {arrId idxId accId mulId : VarId} {curIdx : BitVec 64}
    {h : Heap} {srcEnv : VarEnv} {endStep : Code} {Q : Val → Heap → Prop}
    (hArrMem : paramIds.contains arrId = true)
    (hIdxMem : paramIds.contains idxId = true)
    (hSrcIdx : srcEnv.lookup? idxId = some (.word cert.idxTy curIdx)) :
    ∀ (binds : List ArrayFoldBind) (ones : List VarId) (stEnd : ArrayFoldSymState) (env : VarEnv),
      validateArrayFoldBinds paramIds cert ⟨ones, 0, [], [], [], [], [], []⟩ binds = some stEnd →
      stEnd.readCount = 1 →
      (∀ x, paramIds.contains x = true → env.lookup? x = srcEnv.lookup? x) →
      (∀ v ∈ ones, env.lookup? v = some (.word cert.idxTy 1#64)) →
      OmniEvalDual progR progO env [] h
        (rebuildArrayFoldBinds cert arrId idxId accId mulId binds endStep) Q →
      ∃ (vArr : Val) (Qmid : Val → Heap → Prop) (readDst : VarId)
        (onesAfter : List VarId) (postBinds : List ArrayFoldBind) (envBefore : VarEnv),
        srcEnv.lookup? arrId = some vArr ∧
        CallReadProgO progO cert.readFn [vArr, .word cert.idxTy curIdx] h Qmid ∧
        validateArrayFoldBinds paramIds cert
          ⟨onesAfter, 1, [readDst], [], [], [], [], []⟩ postBinds = some stEnd ∧
        (∀ vElem h1, Qmid vElem h1 →
          PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv
            ⟨onesAfter, 1, [readDst], [], [], [], [], []⟩ (envBefore.bind readDst vElem) ∧
          OmniEvalDual progR progO (envBefore.bind readDst vElem) [] h1
            (rebuildArrayFoldBinds cert arrId idxId accId mulId postBinds endStep) Q)
  | [], _, stEnd, _, hVal, hRC1, _, _, _ => by
    simp only [validateArrayFoldBinds, Option.some.injEq] at hVal
    rw [← hVal] at hRC1; simp at hRC1
  | b :: rest, ones, stEnd, env, hVal, hRC1, hPP, hOnes, hEv => by
    simp only [validateArrayFoldBinds, Option.bind_eq_bind] at hVal
    cases hSt : stepArrayFoldSym paramIds cert ⟨ones, 0, [], [], [], [], [], []⟩ b with
    | none => simp [hSt] at hVal
    | some st1 =>
      rw [hSt] at hVal; dsimp only [Option.bind_some] at hVal
      unfold stepArrayFoldSym at hSt
      unfold rebuildArrayFoldBinds at hEv
      cases b with
      | proj64 _ _ _ => simp at hSt
      | unboxSc _ _ _ => simp at hSt
      | zext64 _ _ _ => simp at hSt
      | mulAccX _ _ => simp at hSt
      | addAxTerm _ _ _ => simp at hSt
      | incIdx _ _ _ => simp at hSt
      | lit dst ty l =>
        obtain ⟨hCF, hSt⟩ := ite_none_opt_eq_some hSt
        injection hSt with hSt
        cases hEv with
        | letLit hk =>
          let env1 := env.bind dst (evalLit l)
          let ones0 := ones.filter (· != dst)
          let isOne :=
            match ty, l with
            | .scalar s, .word s' bv => s == cert.idxTy && s' == cert.idxTy && cert.idxTy.clamp bv == 1#64
            | _, _ => false
          let ones1 := if isOne then dst :: ones0 else ones0
          have hSt1Eq : st1 = ⟨ones1, 0, [], [], [], [], [], []⟩ := by
            rw [← hSt]; rfl
          rw [hSt1Eq] at hVal
          have hPP1 : ∀ x, paramIds.contains x = true → env1.lookup? x = srcEnv.lookup? x := by
            intro x hx
            have hne : x ≠ dst := by intro hEq; subst hEq; rw [hx] at hCF; cases hCF
            dsimp [env1]; rw [lookup_ne hne]; exact hPP x hx
          have hOnes0 : ∀ v ∈ ones0, env1.lookup? v = some (.word cert.idxTy 1#64) := by
            intro v hv
            simp only [ones0, List.mem_filter, bne_iff_ne] at hv
            dsimp [env1]; rw [lookup_ne hv.2]; exact hOnes v hv.1
          have hOnes1 : ∀ v ∈ ones1, env1.lookup? v = some (.word cert.idxTy 1#64) := by
            dsimp only [ones1, isOne]
            cases ty with
            | obj | unit => exact hOnes0
            | scalar s =>
              cases l with
              | imm _ | unit => exact hOnes0
              | word s' bv =>
                dsimp only
                by_cases hOk : (s == cert.idxTy && s' == cert.idxTy && cert.idxTy.clamp bv == 1#64) = true
                · simp only [hOk, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                  rcases hOk with ⟨⟨rfl, rfl⟩, hCl1⟩
                  intro v hv
                  rcases List.mem_cons.mp hv with rfl | htl
                  · dsimp [env1]; rw [lookup_self]; simp [evalLit, hCl1]
                  · exact hOnes0 v htl
                · simp only [hOk, Bool.false_eq_true, ↓reduceIte]; exact hOnes0
          exact splitAtReadElem_inv hArrMem hIdxMem hSrcIdx rest ones1 stEnd env1 hVal hRC1 hPP1 hOnes1 hk
      | readElem dst =>
        obtain ⟨hBadF, hSt⟩ := ite_none_opt_eq_some hSt
        injection hSt with hSt
        have hCF := (Bool.or_eq_false_iff.mp hBadF).1
        let onesAfter := ones.filter (· != dst)
        have hSt1Eq : st1 = ⟨onesAfter, 1, [dst], [], [], [], [], []⟩ := by
          rw [← hSt]; rfl
        rw [hSt1Eq] at hVal
        have hEnvIdx : env.lookup? idxId = some (.word cert.idxTy curIdx) :=
          (hPP idxId hIdxMem).trans hSrcIdx
        have hMkPost : ∀ vElem h1,
            PostReadInv cert paramIds idxId accId mulId curIdx vElem h1 srcEnv
              ⟨onesAfter, 1, [dst], [], [], [], [], []⟩ (env.bind dst vElem) := by
          intro vElem h1
          refine {
            hpPres := fun x hx => by
              have hne : x ≠ dst := by intro hEq; subst hEq; rw [hx] at hCF; cases hCF
              rw [lookup_ne hne]; exact hPP x hx
            hRC1 := rfl
            hOnes := fun v hv => by
              simp only [onesAfter, List.mem_filter, bne_iff_ne] at hv
              rw [lookup_ne hv.2]; exact hOnes v hv.1
            hElems := fun v hv => by
              simp only [List.mem_singleton] at hv; subst hv; exact lookup_self ..
            hUnbox := fun _ hv => nomatch hv
            hTerms := fun _ hv => nomatch hv
            hAxs := fun _ hv => nomatch hv
            hAccNs := fun _ hv => nomatch hv
            hIdxNs := fun _ hv => nomatch hv
          }
        cases hEv with
        | @callInternal _ _ _ _ _ _ _ _ dR cEnvR dO cEnvO _ _ Qmid hm _ _ _ hfO hbO hcO hK =>
          obtain ⟨vArr, vIdx, hvArr, hvIdx, rfl⟩ := inv_mapM2 hm
          rw [hEnvIdx] at hvIdx; injection hvIdx with eIdx; subst eIdx
          rw [hPP arrId hArrMem] at hvArr
          exact ⟨vArr, Qmid, dst, onesAfter, rest, env, hvArr,
            Or.inl ⟨dO, cEnvO, hfO, hbO, hcO⟩, hVal,
            fun vElem h1 hQm => ⟨hMkPost vElem h1, hK vElem h1 hQm⟩⟩
        | @callExtern _ _ _ _ _ _ _ _ _ _ Qmid hm _ hnO hext hK =>
          obtain ⟨vArr, vIdx, hvArr, hvIdx, rfl⟩ := inv_mapM2 hm
          rw [hEnvIdx] at hvIdx; injection hvIdx with eIdx; subst eIdx
          rw [hPP arrId hArrMem] at hvArr
          exact ⟨vArr, Qmid, dst, onesAfter, rest, env, hvArr,
            Or.inr ⟨hnO, hext⟩, hVal,
            fun vElem h1 hQm => ⟨hMkPost vElem h1, hK vElem h1 hQm⟩⟩

private theorem arrayFold_one_step_peel {progR progO : ProgEnv} {d : Decl} {nv0 : VarId}
    {cert : ArrayFoldCert} {srcEnv : VarEnv} {h : Heap} {Q : Val → Heap → Prop}
    {curIdx stopBv : BitVec 64}
    (hValid : validArrayFoldCert d nv0 cert = true)
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hBody : d.body = rebuildArrayFoldBody d.name d.params cert)
    (hTy : cert.idxTy = .i64 ∨ cert.idxTy = .usize)
    (hIdxNe : curIdx ≠ stopBv)
    (hSrcIdx : srcEnv.lookup? (arrayFoldParamIds d.params cert).2.1 = some (.word cert.idxTy curIdx))
    (hSrcStop : srcEnv.lookup? (arrayFoldParamIds d.params cert).2.2.1 = some (.word cert.idxTy stopBv))
    (hDual : OmniEvalDual progR progO srcEnv [] h (rebuildArrayFoldBody d.name d.params cert) Q) :
    let (arrId, _, _, accId, mulId) := arrayFoldParamIds d.params cert
    ∃ (vArr : Val) (Qmid : Val → Heap → Prop),
      srcEnv.lookup? arrId = some vArr ∧
      CallReadProgO progO cert.readFn [vArr, .word cert.idxTy curIdx] h Qmid ∧
      ∀ vElem h1, Qmid vElem h1 →
        ∃ (tBv accBv xBv : BitVec 64) (paramVals : List Val),
          ElemProjWitness cert.elemProj vElem h1 tBv ∧
          srcEnv.lookup? accId = some (.word .i64 accBv) ∧
          srcEnv.lookup? mulId = some (.word .i64 xBv) ∧
          paramVals.length = d.params.length ∧
          (∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
            srcEnv.lookup? p.id = paramVals[k]?) ∧
          OmniEvalDual progR progO
            (bindParamsTotal d.params
              (mkIdxAccVals paramVals cert.idxSlot cert.accSlot cert.idxTy
                (curIdx + 1#64) (accBv * xBv + tBv)) [])
            [] h1 (rebuildArrayFoldBody d.name d.params cert) Q := by
  let paramIds := d.params.map (·.id)
  unfold validArrayFoldCert at hValid; dsimp only at hValid
  obtain ⟨_, hValid⟩ := unpack_if_false hValid
  obtain ⟨_, hValid⟩ := unpack_if_not_false hValid
  obtain ⟨hNPInfo, hValid⟩ := unpack_if_not_false hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNPInfo
  have hNDParams := hNPInfo.2
  obtain ⟨_, hValid⟩ := unpack_if_not_false hValid
  obtain ⟨_, hValid⟩ := unpack_if_not_false hValid
  cases hpArr : d.params[cert.arrSlot]? with
  | none => simp [hpArr] at hValid
  | some pArr =>
    cases hpIdx : d.params[cert.idxSlot]? with
    | none => simp [hpArr, hpIdx] at hValid
    | some pIdx =>
      cases hpStop : d.params[cert.stopSlot]? with
      | none => simp [hpArr, hpIdx, hpStop] at hValid
      | some pStop =>
        cases hpAcc : d.params[cert.accSlot]? with
        | none => simp [hpArr, hpIdx, hpStop, hpAcc] at hValid
        | some pAcc =>
          cases hpMul : d.params[cert.mulSlot]? with
          | none => simp [hpArr, hpIdx, hpStop, hpAcc, hpMul] at hValid
          | some pMul =>
            simp only [hpArr, hpIdx, hpStop, hpAcc, hpMul] at hValid
            obtain ⟨_, hValid⟩ := unpack_if_false hValid
            obtain ⟨hCmpFlgB, hValid⟩ := unpack_if_false hValid
            rcases Bool.or_eq_false_iff.mp hCmpFlgB with ⟨hCF12, _⟩
            rcases Bool.or_eq_false_iff.mp hCF12 with ⟨hCmpNC, hFlgNC⟩
            cases hApp : applyArrayPreLits (d.params.map (·.id)) cert.idxTy [] cert.preLits with
            | none => rw [hApp] at hValid; cases hValid
            | some onesPre =>
              rw [hApp] at hValid; dsimp only at hValid
              let onesHdr := (onesPre.filter (· != cert.cmpVar)).filter (· != cert.flagVar)
              cases hVB : validateArrayFoldBinds (d.params.map (·.id)) cert
                  ⟨(onesPre.filter (· != cert.cmpVar)).filter (· != cert.flagVar), 0, [], [], [], [], [], []⟩
                  cert.stepBinds with
              | none => rw [hVB] at hValid; cases hValid
              | some stEnd =>
                rw [hVB] at hValid; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hValid
                rcases hValid with ⟨⟨⟨hRC1, hIdxNMem⟩, hAccNMem⟩, hCB⟩
                have hPIds : arrayFoldParamIds d.params cert =
                    (pArr.id, pIdx.id, pStop.id, pAcc.id, pMul.id) := by
                  simp [arrayFoldParamIds, hpArr, hpIdx, hpStop, hpAcc, hpMul]
                rw [hPIds] at hSrcIdx hSrcStop ⊢; dsimp only at hSrcIdx hSrcStop ⊢
                have hArrMem : paramIds.contains pArr.id = true :=
                  List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpArr))
                have hIdxMem : paramIds.contains pIdx.id = true :=
                  List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpIdx))
                have hStopMem : paramIds.contains pStop.id = true :=
                  List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpStop))
                have hAccMem : paramIds.contains pAcc.id = true :=
                  List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpAcc))
                have hMulMem : paramIds.contains pMul.id = true :=
                  List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpMul))
                -- Step past `preLits`, `.eq`, `.zext`, `.cases`
                unfold rebuildArrayFoldBody rebuildArrayFoldCore at hDual
                rw [hPIds] at hDual; dsimp only at hDual
                obtain ⟨envPre, hPPPre, hOnesPre, hAfterPre⟩ :=
                  applyArrayPreLits_inv hTy [] cert.preLits onesPre hApp (fun _ h => nomatch h) hDual
                cases hAfterPre with
                | @letOp _ _ _ _ _ _ _ _ vCmp _ _ hm1 hop1 hk1 =>
                  have hvCmp : vCmp = .word .i1 0#64 := by
                    cases hl : cert.idxLeft
                    · rw [hl] at hm1; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                      obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                      obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_idxTy hTy hop1
                      rw [hPPPre pStop.id hStopMem, hSrcStop] at hv1
                      rw [hPPPre pIdx.id hIdxMem, hSrcIdx] at hv2
                      have ea := some_word_inj hv1; have eb := some_word_inj hv2
                      subst ea eb
                      simp [beq_eq_false_iff_ne.mpr (Ne.symm hIdxNe)]
                    · rw [hl] at hm1; simp only [↓reduceIte] at hm1
                      obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                      obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_idxTy hTy hop1
                      rw [hPPPre pIdx.id hIdxMem, hSrcIdx] at hv1
                      rw [hPPPre pStop.id hStopMem, hSrcStop] at hv2
                      have ea := some_word_inj hv1; have eb := some_word_inj hv2
                      subst ea eb
                      simp [beq_eq_false_iff_ne.mpr hIdxNe]
                  rw [hvCmp] at hk1
                  cases hk1 with
                  | letOp hm2 hop2 hk2 =>
                    obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm2
                    rw [lookup_self] at hvc; injection hvc with ec; subst ec
                    obtain ⟨a, ha1, rfl⟩ := inv_zext_i1_i8 hop2
                    have ea := word_val_inj ha1; subst ea
                    have hcl0 : ScalarTy.i1.clamp 0#64 = 0#64 := by decide
                    rw [hcl0] at hk2
                    cases hk2 with
                    | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                      rw [lookup_self] at hsc; injection hsc with esc; subst esc
                      let envHdr := (envPre.bind cert.cmpVar (.word .i1 0#64)).bind cert.flagVar (.word .i8 0#64)
                      let endCall : Code :=
                        .call cert.callDst (.scalar .i64) d.name cert.callArgs (.ret cert.callDst)
                      let stepCode := rebuildArrayFoldBinds cert pArr.id pIdx.id pAcc.id pMul.id cert.stepBinds endCall
                      have hmcEq : env' = envHdr ∧ branch = stepCode := by
                        have hcl8_0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                        have hcl8_1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                        have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
                        have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
                        cases hsf : cert.stepFirst <;>
                          simp [hsf, matchCases, Lit.normalized, evalLit, hcl8_0, hcl8_1, he00, he10] at hmc <;>
                          exact ⟨hmc.1.symm, hmc.2.symm⟩
                      rcases hmcEq with ⟨rfl, rfl⟩
                      have hPPHdr : ∀ x, paramIds.contains x = true → envHdr.lookup? x = srcEnv.lookup? x := by
                        intro x hx
                        have hneF : x ≠ cert.flagVar := by intro hEq; subst hEq; rw [hx] at hFlgNC; cases hFlgNC
                        have hneC : x ≠ cert.cmpVar := by intro hEq; subst hEq; rw [hx] at hCmpNC; cases hCmpNC
                        dsimp [envHdr]; rw [lookup_ne hneF, lookup_ne hneC]; exact hPPPre x hx
                      have hOnesHdr : ∀ v ∈ onesHdr, envHdr.lookup? v = some (.word cert.idxTy 1#64) := by
                        intro v hv
                        simp only [onesHdr, List.mem_filter, bne_iff_ne] at hv
                        rcases hv with ⟨⟨hv0, hneC⟩, hneF⟩
                        dsimp [envHdr]; rw [lookup_ne hneF, lookup_ne hneC]; exact hOnesPre v hv0
                      obtain ⟨vArr, Qmid, readDst, onesAfter, postBinds, envBefore,
                              hSrcArr, hCallRead, hValPost, hPostK⟩ :=
                        splitAtReadElem_inv hArrMem hIdxMem hSrcIdx cert.stepBinds onesHdr stEnd envHdr
                          hVB hRC1 hPPHdr hOnesHdr hbr
                      refine ⟨vArr, Qmid, hSrcArr, hCallRead, ?_⟩
                      intro vElem h1 hQm
                      obtain ⟨hPostInv0, hPostEv⟩ := hPostK vElem h1 hQm
                      obtain ⟨envEnd, hInvEnd, hCallSelf⟩ :=
                        validatePostRead_inv hTy hIdxMem hAccMem hMulMem hSrcIdx
                          postBinds _ stEnd _ hValPost hPostInv0 hPostEv
                      obtain ⟨accBv, xBv, tBv, hProjW, hSrcAcc, hSrcMul, hEndAccNext⟩ :=
                        hInvEnd.hAccNs cert.accNext hAccNMem
                      have hEndIdxNext := hInvEnd.hIdxNs cert.idxNext hIdxNMem
                      dsimp only [endCall] at hCallSelf
                      cases hCallSelf with
                      | callExtern _ hnoR _ _ _ => rw [hfindD] at hnoR; cases hnoR
                      | @callInternal _ _ _ _ _ _ _ paramVals dR cEnvR _ _ _ _ QmidSelf
                          hmSelf hfR hbR hcR _ _ _ hKSelf =>
                        rw [hfindD] at hfR; injection hfR with hdEq; subst hdEq
                        obtain ⟨hPVLen, hCEq⟩ := bindParamList_inv hbR; subst hCEq
                        unfold checkBackArgs at hCB
                        rcases Bool.and_eq_true_iff.mp hCB with ⟨hCALenB, hCBAllB⟩
                        have hCALen : cert.callArgs.length = d.params.length := beq_iff_eq.mp hCALenB
                        have hCBAll := List.all_eq_true.mp hCBAllB
                        have hMapGet : ∀ {xs : List VarId} {ys : List Val} {i : Nat} {x : VarId},
                            xs.mapM envEnd.lookup? = some ys → xs[i]? = some x →
                            envEnd.lookup? x = ys[i]? := by
                          intro xs; induction xs with
                          | nil => intro _ _ _ _ hx; simp at hx
                          | cons a as ihM =>
                            intro ys i x hmM hx
                            obtain ⟨y0, ys', hy0, hAs, rfl⟩ := mapM_cons_some hmM
                            cases i with
                            | zero =>
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                              subst hx; exact hy0
                            | succ i' =>
                              simp only [List.getElem?_cons_succ] at hx ⊢
                              exact ihM hAs hx
                        have hPVEq : paramVals = mkIdxAccVals paramVals cert.idxSlot cert.accSlot
                            cert.idxTy (curIdx + 1#64) (accBv * xBv + tBv) := by
                          apply List.ext_getElem (mkIdxAccVals_length ..).symm
                          intro k hk1 hk2
                          have hSlot := hCBAll k (List.mem_range.mpr (by omega))
                          obtain ⟨pk, hpk⟩ := getElem?_some_of_lt d.params (k := k) (by omega)
                          obtain ⟨bk, hbk⟩ := getElem?_some_of_lt cert.callArgs (k := k) (by omega)
                          rw [hpk, hbk] at hSlot
                          have hBkVal : envEnd.lookup? bk = some paramVals[k] := by
                            rw [← List.getElem?_eq_getElem hk1]
                            exact hMapGet hmSelf hbk
                          have hMk := mkIdxAccVals_getElem? paramVals cert.idxSlot cert.accSlot
                            cert.idxTy (curIdx + 1#64) (accBv * xBv + tBv) hk1
                          rw [List.getElem?_eq_getElem hk2] at hMk
                          injection hMk with hMkEq; rw [hMkEq]
                          by_cases h1s : k = cert.idxSlot
                          · subst h1s; simp only [beq_self_eq_true, ↓reduceIte] at hSlot ⊢
                            rw [beq_iff_eq.mp hSlot] at hBkVal
                            rw [hEndIdxNext] at hBkVal
                            exact (Option.some.inj hBkVal).symm
                          · have hf1 : (k == cert.idxSlot) = false := beq_eq_false_iff_ne.mpr h1s
                            by_cases h2s : k = cert.accSlot
                            · subst h2s; simp only [hf1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hSlot ⊢
                              rw [beq_iff_eq.mp hSlot] at hBkVal
                              rw [hEndAccNext] at hBkVal
                              exact (Option.some.inj hBkVal).symm
                            · have hf2 : (k == cert.accSlot) = false := beq_eq_false_iff_ne.mpr h2s
                              simp [hf1, hf2, List.getElem?_eq_getElem hk1]
                        have hInvSlots : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot →
                            d.params[k]? = some p → srcEnv.lookup? p.id = paramVals[k]? := by
                          intro k p hk1 hk2 hpk
                          have hkLt : k < d.params.length := lt_of_getElem?_some hpk
                          have hkPV : k < paramVals.length := by omega
                          have hSlot := hCBAll k (List.mem_range.mpr hkLt)
                          obtain ⟨bk, hbk⟩ := getElem?_some_of_lt cert.callArgs (k := k) (by omega)
                          rw [hpk, hbk] at hSlot
                          simp only [beq_eq_false_iff_ne.mpr hk1, beq_eq_false_iff_ne.mpr hk2,
                            Bool.false_eq_true, ↓reduceIte] at hSlot
                          have hBkEq := beq_iff_eq.mp hSlot
                          subst hBkEq
                          have hEndP := hMapGet hmSelf hbk
                          have hPMem : paramIds.contains p.id = true :=
                            List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpk))
                          rw [← hInvEnd.hpPres p.id hPMem]; exact hEndP
                        refine ⟨tBv, accBv, xBv, paramVals, hProjW, hSrcAcc, hSrcMul, hPVLen, hInvSlots, ?_⟩
                        rw [← hPVEq, ← hBody]
                        refine OmniEvalDual.mono hcR ?_
                        intro v hEnd hQmS
                        have hRetS := hKSelf v hEnd hQmS
                        cases hRetS with
                        | ret hx _ hQOut =>
                          rw [lookup_self] at hx; injection hx with ev; subst ev
                          exact hQOut

private theorem emitElemProj_replay {progO : ProgEnv} {cert : ArrayFoldCert}
    {slotBase : VarId} {vElem : Val} {tBv : BitVec 64}
    {env2 : VarEnv} {jps : JPEnv} {h1 : Heap} {Q : Val → Heap → Prop} {kCode : Code}
    (hProj : ElemProjWitness cert.elemProj vElem h1 tBv)
    (hElemLk : env2.lookup? slotBase = some vElem)
    (hK2 : ∀ env3 : VarEnv,
      (∀ x : VarId, (x : Nat) < slotBase + 1 ∨ slotBase + 3 ≤ (x : Nat) →
        env3.lookup? x = env2.lookup? x) →
      env3.lookup? (slotBase + 2) = some (.word .i64 tBv) →
      OmniEval progO env3 jps h1 kCode Q) :
    OmniEval progO env2 jps h1
      (match cert.elemProj with
       | .projScalar64 off =>
         .letOp (slotBase + 2) (.scalar .i64) (.projScalar off .i64) [slotBase] kCode
       | .unbox64 =>
         .letOp (slotBase + 2) (.scalar .i64) (.unbox .i64) [slotBase] kCode
       | .unboxZext64 s =>
         .letOp (slotBase + 1) (.scalar s) (.unbox s) [slotBase]
           (.letOp (slotBase + 2) (.scalar .i64) (.zext s .i64) [slotBase + 1] kCode)) Q := by
  cases hEp : cert.elemProj with
  | projScalar64 off =>
    rw [hEp] at hProj; dsimp only [ElemProjWitness] at hProj
    refine .letOp (mapM1 hElemLk) hProj ?_
    apply hK2 (env2.bind (slotBase + 2) (.word .i64 tBv))
    · intro x hx; rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    · exact lookup_self ..
  | unbox64 =>
    rw [hEp] at hProj; dsimp only [ElemProjWitness] at hProj
    refine .letOp (mapM1 hElemLk) hProj ?_
    apply hK2 (env2.bind (slotBase + 2) (.word .i64 tBv))
    · intro x hx; rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    · exact lookup_self ..
  | unboxZext64 s =>
    rw [hEp] at hProj; dsimp only [ElemProjWitness] at hProj
    rcases hProj with ⟨vU, hopU, hopZ⟩
    refine .letOp (mapM1 hElemLk) hopU ?_
    refine .letOp (mapM1 (lookup_self ..)) hopZ ?_
    apply hK2 ((env2.bind (slotBase + 1) vU).bind (slotBase + 2) (.word .i64 tBv))
    · intro x hx
      rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega)),
          lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    · exact lookup_self ..

private theorem arrayFoldTailArgs_mapM {d : Decl} {cert : ArrayFoldCert} {nv0 : VarId}
    {capEnv envExit : VarEnv} {paramVals : List Val} {idxVar accVar : VarId}
    {idxBv accBv : BitVec 64}
    (hPVLen : paramVals.length = d.params.length)
    (hParamBnd : ∀ p ∈ d.params, (p.id : Nat) < nv0)
    (hCapPres : ∀ x : VarId, (x : Nat) < nv0 → envExit.lookup? x = capEnv.lookup? x)
    (hCapSlots : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
      capEnv.lookup? p.id = paramVals[k]?)
    (hIdxLk : envExit.lookup? idxVar = some (.word cert.idxTy idxBv))
    (hAccLk : envExit.lookup? accVar = some (.word .i64 accBv)) :
    (arrayFoldTailArgs d.params cert idxVar accVar).mapM envExit.lookup? =
      some (mkIdxAccVals paramVals cert.idxSlot cert.accSlot cert.idxTy idxBv accBv) := by
  have hMapEq : ∀ (n : Nat), n ≤ d.params.length →
      ((List.range n).map fun k =>
        if k == cert.idxSlot then idxVar
        else if k == cert.accSlot then accVar
        else (d.params[k]?).map (·.id) |>.getD 0).mapM envExit.lookup? =
      some ((List.range n).map fun k =>
        if k == cert.idxSlot then .word cert.idxTy idxBv
        else if k == cert.accSlot then .word .i64 accBv
        else paramVals[k]?.getD .unit) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmLe
      rw [List.range_succ, List.map_append, List.map_append]
      have hPrev := ih (by omega)
      have hLast : envExit.lookup?
          (if m == cert.idxSlot then idxVar
           else if m == cert.accSlot then accVar
           else (d.params[m]?).map (·.id) |>.getD 0) =
          some (if m == cert.idxSlot then .word cert.idxTy idxBv
                else if m == cert.accSlot then .word .i64 accBv
                else paramVals[m]?.getD .unit) := by
        by_cases h1 : m = cert.idxSlot
        · subst h1; simp [hIdxLk]
        · have hf1 : (m == cert.idxSlot) = false := beq_eq_false_iff_ne.mpr h1
          by_cases h2 : m = cert.accSlot
          · subst h2; simp [hf1, hAccLk]
          · have hf2 : (m == cert.accSlot) = false := beq_eq_false_iff_ne.mpr h2
            simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨pm, hpm⟩ := getElem?_some_of_lt d.params (k := m) (by omega)
            obtain ⟨vm, hvm⟩ := getElem?_some_of_lt paramVals (k := m) (by omega)
            rw [hpm, hvm]; dsimp only [Option.map, Option.getD]
            rw [hCapPres pm.id (hParamBnd pm (getElem?_mem hpm)),
                hCapSlots m pm h1 h2 hpm, hvm]
      -- Combine `mapM` over `xs ++ [x]`
      have hAppMap : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {x : α} {y : β},
          xs.mapM f = some ys → f x = some y → (xs ++ [x]).mapM f = some (ys ++ [y]) := by
        intro α β f xs; induction xs with
        | nil =>
          intro ys x y h1 h2
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1; subst h1
          simp [List.mapM_cons, List.mapM_nil, h2]
        | cons a as ihA =>
          intro ys x y h1 h2
          obtain ⟨b0, bs, hb0, hbs, rfl⟩ := mapM_cons_some_gen h1
          have hT := ihA hbs h2
          simp [List.mapM_cons, hb0, hT]
      exact hAppMap hPrev hLast
  unfold arrayFoldTailArgs mkIdxAccVals
  rw [hPVLen]
  exact hMapEq d.params.length (Nat.le_refl _)

private theorem arrayFold_fastBody_loop {progR progO : ProgEnv} {d : Decl}
    {nv0 : VarId} {nj0 : JoinPointId} {cert : ArrayFoldCert}
    {capEnv : VarEnv} {jps0 : JPEnv} {stopBv : BitVec 64} {Q : Val → Heap → Prop}
    (hValid : validArrayFoldCert d nv0 cert = true)
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hBody : d.body = rebuildArrayFoldBody d.name d.params cert)
    (hTy : cert.idxTy = .i64 ∨ cert.idxTy = .usize)
    (hBodyMax : d.body.maxVar < nv0)
    (hParamBnd : ∀ p ∈ d.params, (p.id : Nat) < nv0)
    (hCapStop : capEnv.lookup? (arrayFoldParamIds d.params cert).2.2.1 = some (.word cert.idxTy stopBv)) :
    let tailJp := nj0
    let fastJp := nj0 + 1
    let idxTy := cert.idxTy
    let pIds := arrayFoldParamIds d.params cert
    let arrId := pIds.1
    let stopId := pIds.2.2.1
    let accId := pIds.2.2.2.1
    let mulId := pIds.2.2.2.2
    let tailBody := rebuildArrayFoldTailJpBody tailJp d.params cert
    let jpsTail := JPEntry.mk tailJp d.params capEnv jps0 tailBody ::
      jps0.filter (·.id != tailJp)
    -- Parameterize over any `capF` extending `capEnv` at `≥ nv0` with `nv0 ↦ 4` and `nv0 + 3 ↦ 0#8`
    ∀ (capF : VarEnv),
      (∀ x : VarId, (x : Nat) < nv0 → capF.lookup? x = capEnv.lookup? x) →
      capF.lookup? nv0 = some (.word idxTy 4#64) →
      capF.lookup? (nv0 + 3) = some (.word .i8 0#64) →
      let fastParams : List Param :=
        [ ⟨nv0 + 5, "i", .scalar idxTy, false⟩
        , ⟨nv0 + 6, "first", .scalar .i8, false⟩
        , ⟨nv0 + 7, "acc", .scalar .i64, false⟩ ]
      let checkMulAfterCall0 (k : Code) : Code :=
        .letOp (nv0 + 8) (.scalar .i64) (.select .i64) [nv0 + 6, accId, nv0 + 7] <|
        .letOp (nv0 + 29) (.scalar .i64) (.mul .i64) [mulId, mulId] <|
        .letOp (nv0 + 30) (.scalar .i64) (.mul .i64) [nv0 + 29, nv0 + 29] <|
        .letOp (nv0 + 31) (.scalar .i64) (.mul .i64) [nv0 + 8, nv0 + 30] <|
        k
      let fastBody : Code :=
        .letLit (nv0 + 9) (.scalar idxTy) (.word idxTy 1#64) <|
        .letLit (nv0 + 10) (.scalar idxTy) (.word idxTy 2#64) <|
        .letLit (nv0 + 11) (.scalar idxTy) (.word idxTy 3#64) <|
        emitArrayElemRead cert arrId (nv0 + 5) (nv0 + 17) checkMulAfterCall0 fun t0 =>
        .letOp (nv0 + 12) (.scalar idxTy) (.add idxTy) [nv0 + 5, nv0 + 9] <|
        emitArrayElemRead cert arrId (nv0 + 12) (nv0 + 20) id fun t1 =>
        .letOp (nv0 + 13) (.scalar idxTy) (.add idxTy) [nv0 + 5, nv0 + 10] <|
        emitArrayElemRead cert arrId (nv0 + 13) (nv0 + 23) id fun t2 =>
        .letOp (nv0 + 14) (.scalar idxTy) (.add idxTy) [nv0 + 5, nv0 + 11] <|
        emitArrayElemRead cert arrId (nv0 + 14) (nv0 + 26) id fun t3 =>
        .letOp (nv0 + 32) (.scalar .i64) (.mul .i64) [t0, mulId] <|
        .letOp (nv0 + 33) (.scalar .i64) (.add .i64) [nv0 + 32, t1] <|
        .letOp (nv0 + 36) (.scalar .i64) (.mul .i64) [nv0 + 33, nv0 + 29] <|
        .letOp (nv0 + 34) (.scalar .i64) (.mul .i64) [t2, mulId] <|
        .letOp (nv0 + 37) (.scalar .i64) (.add .i64) [nv0 + 34, t3] <|
        .letOp (nv0 + 35) (.scalar .i64) (.add .i64) [nv0 + 36, nv0 + 37] <|
        .letOp (nv0 + 38) (.scalar .i64) (.add .i64) [nv0 + 31, nv0 + 35] <|
        .letOp (nv0 + 15) (.scalar idxTy) (.add idxTy) [nv0 + 5, nv0] <|
        .letOp (nv0 + 16) (.scalar idxTy) (.sub idxTy) [stopId, nv0 + 15] <|
        .guard (.wordUlt idxTy (nv0 + 16) nv0)
          (.jmp tailJp (arrayFoldTailArgs d.params cert (nv0 + 15) (nv0 + 38)))
          (.jmp fastJp [nv0 + 15, nv0 + 3, nv0 + 38])
      let jpsFast := JPEntry.mk fastJp fastParams capF jpsTail fastBody ::
        jpsTail.filter (·.id != fastJp)
      ∀ (fuel : Nat) (curIdx firstFlag a0Bv : BitVec 64) (srcEnv : VarEnv) (h : Heap),
        (stopBv - curIdx).toNat / 4 ≤ fuel →
        curIdx.toNat ≤ stopBv.toNat →
        4 ≤ (stopBv - curIdx).toNat →
        srcEnv.lookup? (arrayFoldParamIds d.params cert).2.1 = some (.word idxTy curIdx) →
        srcEnv.lookup? (arrayFoldParamIds d.params cert).2.2.1 = some (.word idxTy stopBv) →
        (∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
          srcEnv.lookup? p.id = capEnv.lookup? p.id) →
        ((firstFlag = 1#64 ∧ srcEnv = capEnv) ∨
         (firstFlag = 0#64 ∧ srcEnv.lookup? accId = some (.word .i64 a0Bv) ∧
          ∃ initAccBv, capEnv.lookup? accId = some (.word .i64 initAccBv))) →
        OmniEvalDual progR progO srcEnv [] h (rebuildArrayFoldBody d.name d.params cert) Q →
        OmniEval progO
          (((capF.bind (nv0 + 5) (.word idxTy curIdx)).bind (nv0 + 6) (.word .i8 firstFlag)).bind
            (nv0 + 7) (.word .i64 a0Bv))
          jpsFast h fastBody Q := by
  intro tailJp fastJp idxTy pIds arrId stopId accId mulId tailBody jpsTail
  intro capF hCapFPres hCapFFour hCapFZero8 fastParams checkMulAfterCall0 fastBody jpsFast
  -- Extract parameter bounds & `noDupVars` from `validArrayFoldCert`
  have hSlotFacts :
      noDupVars (d.params.map (·.id)) = true ∧
      (arrId : Nat) < nv0 ∧ (stopId : Nat) < nv0 ∧ (accId : Nat) < nv0 ∧ (mulId : Nat) < nv0 ∧
      d.params[cert.arrSlot]?.map (·.id) = some arrId ∧
      d.params[cert.idxSlot]?.map (·.id) = some (arrayFoldParamIds d.params cert).2.1 ∧
      d.params[cert.stopSlot]?.map (·.id) = some stopId ∧
      d.params[cert.accSlot]?.map (·.id) = some accId ∧
      d.params[cert.mulSlot]?.map (·.id) = some mulId ∧
      cert.arrSlot ≠ cert.idxSlot ∧ cert.arrSlot ≠ cert.accSlot ∧
      cert.stopSlot ≠ cert.idxSlot ∧ cert.stopSlot ≠ cert.accSlot ∧
      cert.mulSlot ≠ cert.idxSlot ∧ cert.mulSlot ≠ cert.accSlot ∧
      cert.idxSlot ≠ cert.accSlot ∧
      cert.readFn ≠ d.name := by
    have hV := hValid
    unfold validArrayFoldCert at hV; dsimp only at hV
    obtain ⟨hTopB, hV⟩ := unpack_if_false hV
    have hReadNe : cert.readFn ≠ d.name :=
      beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hTopB).2
    obtain ⟨_, hV⟩ := unpack_if_not_false hV
    obtain ⟨hNP, hV⟩ := unpack_if_not_false hV
    simp only [Bool.and_eq_true] at hNP
    obtain ⟨hSl, _⟩ := unpack_if_not_false hV
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      noDupVars, List.contains_cons, List.contains_nil, Bool.or_eq_false_iff,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hSl
    rcases hSl with ⟨⟨⟨⟨⟨hAS, hIS⟩, hSS⟩, hAcS⟩, hMS⟩,
      ⟨hAI, hASp, hAAc, hAM, _⟩, ⟨hISp, hIAc, hIM, _⟩, ⟨hSAc, hSM, _⟩, ⟨hAcM, _⟩, _⟩
    obtain ⟨pArr, hpArr⟩ := getElem?_some_of_lt d.params hAS
    obtain ⟨pIdx, hpIdx⟩ := getElem?_some_of_lt d.params hIS
    obtain ⟨pStop, hpStop⟩ := getElem?_some_of_lt d.params hSS
    obtain ⟨pAcc, hpAcc⟩ := getElem?_some_of_lt d.params hAcS
    obtain ⟨pMul, hpMul⟩ := getElem?_some_of_lt d.params hMS
    have hEqIds : arrId = pArr.id ∧ stopId = pStop.id ∧ accId = pAcc.id ∧ mulId = pMul.id := by
      dsimp [arrId, stopId, accId, mulId, pIds, arrayFoldParamIds]
      simp [hpArr, hpStop, hpAcc, hpMul]
    refine ⟨hNP.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            hAI, hAAc, Ne.symm hISp, hSAc, Ne.symm hIM, Ne.symm hAcM, hIAc, hReadNe⟩
    · rw [hEqIds.1]; exact hParamBnd pArr (getElem?_mem hpArr)
    · rw [hEqIds.2.1]; exact hParamBnd pStop (getElem?_mem hpStop)
    · rw [hEqIds.2.2.1]; exact hParamBnd pAcc (getElem?_mem hpAcc)
    · rw [hEqIds.2.2.2]; exact hParamBnd pMul (getElem?_mem hpMul)
    · simp [hpArr, hEqIds.1]
    · simp [arrayFoldParamIds, hpIdx]
    · simp [hpStop, hEqIds.2.1]
    · simp [hpAcc, hEqIds.2.2.1]
    · simp [hpMul, hEqIds.2.2.2]
  rcases hSlotFacts with ⟨hNDParams, hArrLt, hStopLt, hAccLt, hMulLt,
    hpArrId, hpIdxId, hpStopId, hpAccId, hpMulId,
    hArrNeIdx, hArrNeAcc, hStopNeIdx, hStopNeAcc, hMulNeIdx, hMulNeAcc, hIdxNeAcc, hReadNe⟩
  obtain ⟨pArr, hpArr⟩ : ∃ p, d.params[cert.arrSlot]? = some p ∧ p.id = arrId := by
    cases h : d.params[cert.arrSlot]? with | none => simp [h] at hpArrId | some p => simp [h] at hpArrId; exact ⟨p, rfl, hpArrId⟩
  obtain ⟨pIdx, hpIdx⟩ : ∃ p, d.params[cert.idxSlot]? = some p ∧ p.id = (arrayFoldParamIds d.params cert).2.1 := by
    cases h : d.params[cert.idxSlot]? with | none => simp [h] at hpIdxId | some p => simp [h] at hpIdxId; exact ⟨p, rfl, hpIdxId⟩
  obtain ⟨pStop, hpStop⟩ : ∃ p, d.params[cert.stopSlot]? = some p ∧ p.id = stopId := by
    cases h : d.params[cert.stopSlot]? with | none => simp [h] at hpStopId | some p => simp [h] at hpStopId; exact ⟨p, rfl, hpStopId⟩
  obtain ⟨pAcc, hpAcc⟩ : ∃ p, d.params[cert.accSlot]? = some p ∧ p.id = accId := by
    cases h : d.params[cert.accSlot]? with | none => simp [h] at hpAccId | some p => simp [h] at hpAccId; exact ⟨p, rfl, hpAccId⟩
  obtain ⟨pMul, hpMul⟩ : ∃ p, d.params[cert.mulSlot]? = some p ∧ p.id = mulId := by
    cases h : d.params[cert.mulSlot]? with | none => simp [h] at hpMulId | some p => simp [h] at hpMulId; exact ⟨p, rfl, hpMulId⟩
  intro fuel
  induction fuel with
  | zero =>
    intro curIdx _ _ _ _ hle _ h4
    omega
  | succ fuel' ih =>
    intro curIdx firstFlag a0Bv srcEnv h hle hCurLe h4 hSrcIdx hSrcStop hInvCap hFirstRel hDual0
    have hStopSz : stopBv.toNat < 18446744073709551616 := stopBv.isLt
    have hSubNat : (stopBv - curIdx).toNat = stopBv.toNat - curIdx.toNat :=
      BitVec.toNat_sub_of_le hCurLe
    have hCurAdd4Le : curIdx.toNat + 4 ≤ stopBv.toNat := by omega
    have hAdd1Nat : (curIdx + 1#64).toNat = curIdx.toNat + 1 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change curIdx.toNat + 1 < 18446744073709551616; omega)]; rfl
    have hAdd2Nat : (curIdx + 2#64).toNat = curIdx.toNat + 2 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change curIdx.toNat + 2 < 18446744073709551616; omega)]; rfl
    have hAdd3Nat : (curIdx + 3#64).toNat = curIdx.toNat + 3 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change curIdx.toNat + 3 < 18446744073709551616; omega)]; rfl
    have hAdd4Nat : (curIdx + 4#64).toNat = curIdx.toNat + 4 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change curIdx.toNat + 4 < 18446744073709551616; omega)]; rfl
    have hStep1Eq : (curIdx + 1#64) + 1#64 = curIdx + 2#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hAdd1Nat, hAdd2Nat]
      change (curIdx.toNat + 1 + 1) % 18446744073709551616 = curIdx.toNat + 2; omega
    have hStep2Eq : (curIdx + 2#64) + 1#64 = curIdx + 3#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hAdd2Nat, hAdd3Nat]
      change (curIdx.toNat + 2 + 1) % 18446744073709551616 = curIdx.toNat + 3; omega
    have hStep3Eq : (curIdx + 3#64) + 1#64 = curIdx + 4#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hAdd3Nat, hAdd4Nat]
      change (curIdx.toNat + 3 + 1) % 18446744073709551616 = curIdx.toNat + 4; omega
    have hNe0 : curIdx ≠ stopBv := by intro he; subst he; omega
    have hNe1 : curIdx + 1#64 ≠ stopBv := by
      intro he; have := congrArg BitVec.toNat he; omega
    have hNe2 : curIdx + 2#64 ≠ stopBv := by
      intro he; have := congrArg BitVec.toNat he; omega
    have hNe3 : curIdx + 3#64 ≠ stopBv := by
      intro he; have := congrArg BitVec.toNat he; omega
    -- Helper describing the `bindParamsTotal` environment at intermediate peeled step `k`
    have hMkStepEnv : ∀ (pvs : List Val) (iBv acBv : BitVec 64),
        pvs.length = d.params.length →
        (∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
          capEnv.lookup? p.id = pvs[k]?) →
        let eS := bindParamsTotal d.params
          (mkIdxAccVals pvs cert.idxSlot cert.accSlot idxTy iBv acBv) []
        eS.lookup? (arrayFoldParamIds d.params cert).2.1 = some (.word idxTy iBv) ∧
        eS.lookup? stopId = some (.word idxTy stopBv) ∧
        eS.lookup? accId = some (.word .i64 acBv) ∧
        (∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
          eS.lookup? p.id = capEnv.lookup? p.id) := by
      intro pvs iBv acBv hPL hCapS eS
      have hML : (mkIdxAccVals pvs cert.idxSlot cert.accSlot idxTy iBv acBv).length = d.params.length := by
        rw [mkIdxAccVals_length, hPL]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hpIdx.2]
        apply bindParamsTotal_lookup_slot hNDParams hML hpIdx.1
        rw [mkIdxAccVals_getElem? pvs _ _ _ _ _ (by have := lt_of_getElem?_some hpIdx.1; omega)]
        simp
      · rw [← hpStop.2]
        have hkLt : cert.stopSlot < pvs.length := by have := lt_of_getElem?_some hpStop.1; omega
        have hCapSp := hCapS cert.stopSlot pStop hStopNeIdx hStopNeAcc hpStop.1
        rw [hpStop.2, hCapStop] at hCapSp
        apply bindParamsTotal_lookup_slot hNDParams hML hpStop.1
        rw [mkIdxAccVals_getElem? pvs _ _ _ _ _ hkLt, ← hCapSp]
        simp [idxTy, beq_eq_false_iff_ne.mpr hStopNeIdx, beq_eq_false_iff_ne.mpr hStopNeAcc]
      · rw [← hpAcc.2]
        apply bindParamsTotal_lookup_slot hNDParams hML hpAcc.1
        rw [mkIdxAccVals_getElem? pvs _ _ _ _ _ (by have := lt_of_getElem?_some hpAcc.1; omega)]
        simp [beq_eq_false_iff_ne.mpr (Ne.symm hIdxNeAcc)]
      · intro k p hk1 hk2 hpk
        have hkLt : k < pvs.length := by have := lt_of_getElem?_some hpk; omega
        obtain ⟨vk, hvk⟩ := getElem?_some_of_lt pvs hkLt
        rw [hCapS k p hk1 hk2 hpk, hvk]
        apply bindParamsTotal_lookup_slot hNDParams hML hpk
        rw [mkIdxAccVals_getElem? pvs _ _ _ _ _ hkLt, hvk]
        simp [beq_eq_false_iff_ne.mpr hk1, beq_eq_false_iff_ne.mpr hk2]
    -- Peel Step 0
    obtain ⟨vArr, Qmid0, hSrcArr0, hCall0, hCont0⟩ :=
      arrayFold_one_step_peel hValid hfindD hBody hTy hNe0 hSrcIdx hSrcStop hDual0
    have hCapArr : capEnv.lookup? arrId = some vArr := by
      rw [← hpArr.2, ← hInvCap cert.arrSlot pArr hArrNeIdx hArrNeAcc hpArr.1, hpArr.2]
      exact hSrcArr0
    -- Execute `fastBody` literals + Call 0
    let eEntry := (((capF.bind (nv0 + 5) (.word idxTy curIdx)).bind
      (nv0 + 6) (.word .i8 firstFlag)).bind (nv0 + 7) (.word .i64 a0Bv))
    change OmniEval progO eEntry jpsFast h fastBody Q
    unfold fastBody
    refine .letLit (.letLit (.letLit ?_))
    have hL1 : evalLit (.word idxTy 1#64) = .word idxTy 1#64 := by simp [evalLit, idxTy, clamp_idxTy hTy]
    have hL2 : evalLit (.word idxTy 2#64) = .word idxTy 2#64 := by simp [evalLit, idxTy, clamp_idxTy hTy]
    have hL3 : evalLit (.word idxTy 3#64) = .word idxTy 3#64 := by simp [evalLit, idxTy, clamp_idxTy hTy]
    rw [hL1, hL2, hL3]
    let eL := ((eEntry.bind (nv0 + 9) (.word idxTy 1#64)).bind
      (nv0 + 10) (.word idxTy 2#64)).bind (nv0 + 11) (.word idxTy 3#64)
    have heLCap : ∀ x : VarId, (x : Nat) < nv0 → eL.lookup? x = capEnv.lookup? x := by
      intro x hx; dsimp [eL, eEntry]
      repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hCapFPres x hx
    unfold emitArrayElemRead
    refine emit_callReadProgO
      (mapM2 (by rw [heLCap arrId hArrLt]; exact hCapArr)
        (by dsimp [eL, eEntry]; peel_lk; exact lookup_self ..))
      hCall0 ?_
    intro vElem0 h1 hQm0
    obtain ⟨t0, acc0, xBv, paramVals0, hProj0, hSrcAcc0, hSrcMul0, hPVLen0, hInvSlots0, hDual1⟩ :=
      hCont0 vElem0 h1 hQm0
    have hCapSlots0 : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
        capEnv.lookup? p.id = paramVals0[k]? :=
      fun k p hk1 hk2 hpk => (hInvCap k p hk1 hk2 hpk).symm.trans (hInvSlots0 k p hk1 hk2 hpk)
    have hCapMul : capEnv.lookup? mulId = some (.word .i64 xBv) := by
      rw [← hpMul.2, ← hInvCap cert.mulSlot pMul hMulNeIdx hMulNeAcc hpMul.1, hpMul.2]
      exact hSrcMul0
    -- Execute `checkMulAfterCall0` (`select` + `x2` + `x4` + `pAcc`)
    let eC0 := eL.bind (nv0 + 17) vElem0
    obtain ⟨initAccBv, hCapInitAcc, hSelOut⟩ :
        ∃ initAccBv : BitVec 64,
          capEnv.lookup? accId = some (.word .i64 initAccBv) ∧
          evalPrimOp (.select .i64) [.word .i8 firstFlag, .word .i64 initAccBv, .word .i64 a0Bv] h1 =
            some (.word .i64 acc0) := by
      rcases hFirstRel with ⟨rfl, rfl⟩ | ⟨rfl, hA0Eq, initBv, hCapInit⟩
      · have hc1 : (ScalarTy.i8.clamp 1#64 != 0#64) = true := by decide
        exact ⟨acc0, by dsimp only [accId, pIds, arrayFoldParamIds]; exact hSrcAcc0,
          by dsimp only [evalPrimOp]; simp [hc1]⟩
      · dsimp only [accId, pIds, arrayFoldParamIds] at hA0Eq
        rw [hSrcAcc0] at hA0Eq; have e2 := some_word_inj hA0Eq; subst e2
        have hc0 : (ScalarTy.i8.clamp 0#64 != 0#64) = false := by decide
        exact ⟨initBv, hCapInit, by dsimp only [evalPrimOp]; simp [hc0]⟩
    unfold checkMulAfterCall0
    change OmniEval progO eC0 jpsFast h1 _ Q
    refine .letOp
      (mapM3 (by dsimp [eC0, eL, eEntry]; peel_lk; exact lookup_self ..)
             (by dsimp [eC0]; rw [lookup_ne (by dsimp [VarId] at *; omega), heLCap accId hAccLt]; exact hCapInitAcc)
             (by dsimp [eC0, eL, eEntry]; peel_lk; exact lookup_self ..))
      hSelOut ?_
    refine .letOp
      (mapM2 (by rw [lookup_ne (by dsimp [VarId] at *; omega)]; dsimp [eC0]; rw [lookup_ne (by dsimp [VarId] at *; omega), heLCap mulId hMulLt]; exact hCapMul)
             (by rw [lookup_ne (by dsimp [VarId] at *; omega)]; dsimp [eC0]; rw [lookup_ne (by dsimp [VarId] at *; omega), heLCap mulId hMulLt]; exact hCapMul))
      (eval_mul64_op xBv xBv h1) ?_
    refine .letOp
      (mapM2 (lookup_self ..) (lookup_self ..))
      (eval_mul64_op _ _ h1) ?_
    refine .letOp
      (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..))
      (eval_mul64_op _ _ h1) ?_
    let x2Val := xBv * xBv
    let x4Val := x2Val * x2Val
    let pAccVal := acc0 * x4Val
    let eM0 := (((eC0.bind (nv0 + 8) (.word .i64 acc0)).bind (nv0 + 29) (.word .i64 x2Val)).bind
      (nv0 + 30) (.word .i64 x4Val)).bind (nv0 + 31) (.word .i64 pAccVal)
    change OmniEval progO eM0 jpsFast h1 _ Q
    have hM0Elem0 : eM0.lookup? (nv0 + 17) = some vElem0 := by
      dsimp [eM0, eC0]; peel_lk; exact lookup_self ..
    refine emitElemProj_replay hProj0 hM0Elem0 ?_
    intro eP0 hPres0 hT0Lk
    have hP0Low : ∀ x : VarId, (x : Nat) < nv0 + 12 → x ≠ nv0 + 8 → eP0.lookup? x = eL.lookup? x := by
      intro x hx hne8
      rw [hPres0 x (Or.inl (by dsimp [VarId] at *; omega))]
      dsimp [eM0, eC0]
      repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
    have hP0High : ∀ x : VarId, nv0 + 29 ≤ (x : Nat) → eP0.lookup? x = eM0.lookup? x :=
      fun x hx => hPres0 x (Or.inr (by dsimp [VarId] at *; omega))
    -- `i1 := pI + 1`
    refine .letOp
      (mapM2 (by rw [hP0Low (nv0 + 5) (by dsimp [VarId]; omega) (by dsimp [VarId]; omega)]; dsimp [eL, eEntry]; peel_lk; exact lookup_self ..)
             (by rw [hP0Low (nv0 + 9) (by dsimp [VarId]; omega) (by dsimp [VarId]; omega)]; dsimp [eL]; peel_lk; exact lookup_self ..))
      (eval_addIdx_op hTy curIdx 1#64 h1) ?_
    let eI1 := eP0.bind (nv0 + 12) (.word idxTy (curIdx + 1#64))
    change OmniEval progO eI1 jpsFast h1 _ Q
    -- Peel Step 1
    have hEnv1Props := hMkStepEnv paramVals0 (curIdx + 1#64) (acc0 * xBv + t0) hPVLen0 hCapSlots0
    obtain ⟨vArr1, Qmid1, hSrcArr1, hCall1, hCont1⟩ :=
      arrayFold_one_step_peel hValid hfindD hBody hTy hNe1
        hEnv1Props.1 hEnv1Props.2.1 hDual1
    have _ : vArr1 = vArr := by
      have h1A := hEnv1Props.2.2.2 cert.arrSlot pArr hArrNeIdx hArrNeAcc hpArr.1
      rw [hpArr.2] at h1A
      exact Option.some.inj (hSrcArr1.symm.trans (h1A.trans hCapArr))
    subst vArr1
    dsimp only [id]
    refine emit_callReadProgO
      (mapM2 (by dsimp [eI1]; rw [lookup_ne (by dsimp [VarId] at *; omega), hP0Low arrId (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; exact (heLCap arrId hArrLt).trans hCapArr)
             (lookup_self ..))
      hCall1 ?_
    intro vElem1 h2 hQm1
    obtain ⟨t1, acc1, xBv1, paramVals1, hProj1, hSrcAcc1, hSrcMul1, hPVLen1, hInvSlots1, hDual2⟩ :=
      hCont1 vElem1 h2 hQm1
    have _ := some_word_inj (hEnv1Props.2.2.1.symm.trans hSrcAcc1); subst acc1
    have _ : xBv1 = xBv := by
      have h1M := hEnv1Props.2.2.2 cert.mulSlot pMul hMulNeIdx hMulNeAcc hpMul.1
      rw [hpMul.2] at h1M
      exact some_word_inj (hSrcMul1.symm.trans (h1M.trans hCapMul))
    subst xBv1
    have hCapSlots1 : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
        capEnv.lookup? p.id = paramVals1[k]? :=
      fun k p hk1 hk2 hpk => (hEnv1Props.2.2.2 k p hk1 hk2 hpk).symm.trans (hInvSlots1 k p hk1 hk2 hpk)
    rw [hStep1Eq] at hDual2
    refine emitElemProj_replay hProj1 (lookup_self ..) ?_
    intro eP1 hPres1 hT1Lk
    have hP1Pres : ∀ x : VarId, (x : Nat) < nv0 + 20 ∨ nv0 + 23 ≤ (x : Nat) → eP1.lookup? x = eI1.lookup? x := by
      intro x hx
      rw [hPres1 x (hx.imp (fun _ => by dsimp [VarId] at *; omega) id)]
      rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    have hP1Low : ∀ x : VarId, (x : Nat) < nv0 + 12 → x ≠ nv0 + 8 → eP1.lookup? x = eL.lookup? x := by
      intro x hx hne8
      rw [hP1Pres x (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI1]
      rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hP0Low x hx hne8
    -- `i2 := pI + 2`
    refine .letOp
      (mapM2 (by rw [hP1Low (nv0 + 5) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; dsimp [eL, eEntry]; peel_lk; exact lookup_self ..)
             (by rw [hP1Low (nv0 + 10) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; dsimp [eL]; peel_lk; exact lookup_self ..))
      (eval_addIdx_op hTy curIdx 2#64 h2) ?_
    let eI2 := eP1.bind (nv0 + 13) (.word idxTy (curIdx + 2#64))
    change OmniEval progO eI2 jpsFast h2 _ Q
    -- Peel Step 2
    have hEnv2Props := hMkStepEnv paramVals1 (curIdx + 2#64) ((acc0 * xBv + t0) * xBv + t1) hPVLen1 hCapSlots1
    obtain ⟨vArr2, Qmid2, hSrcArr2, hCall2, hCont2⟩ :=
      arrayFold_one_step_peel hValid hfindD hBody hTy hNe2
        hEnv2Props.1 hEnv2Props.2.1 hDual2
    have _ : vArr2 = vArr := by
      have h2A := hEnv2Props.2.2.2 cert.arrSlot pArr hArrNeIdx hArrNeAcc hpArr.1
      rw [hpArr.2] at h2A
      exact Option.some.inj (hSrcArr2.symm.trans (h2A.trans hCapArr))
    subst vArr2
    refine emit_callReadProgO
      (mapM2 (by dsimp [eI2]; rw [lookup_ne (by dsimp [VarId] at *; omega), hP1Low arrId (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; exact (heLCap arrId hArrLt).trans hCapArr)
             (lookup_self ..))
      hCall2 ?_
    intro vElem2 h3 hQm2
    obtain ⟨t2, acc2, xBv2, paramVals2, hProj2, hSrcAcc2, hSrcMul2, hPVLen2, hInvSlots2, hDual3⟩ :=
      hCont2 vElem2 h3 hQm2
    have _ := some_word_inj (hEnv2Props.2.2.1.symm.trans hSrcAcc2); subst acc2
    have _ : xBv2 = xBv := by
      have h2M := hEnv2Props.2.2.2 cert.mulSlot pMul hMulNeIdx hMulNeAcc hpMul.1
      rw [hpMul.2] at h2M
      exact some_word_inj (hSrcMul2.symm.trans (h2M.trans hCapMul))
    subst xBv2
    have hCapSlots2 : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
        capEnv.lookup? p.id = paramVals2[k]? :=
      fun k p hk1 hk2 hpk => (hEnv2Props.2.2.2 k p hk1 hk2 hpk).symm.trans (hInvSlots2 k p hk1 hk2 hpk)
    rw [hStep2Eq] at hDual3
    refine emitElemProj_replay hProj2 (lookup_self ..) ?_
    intro eP2 hPres2 hT2Lk
    have hP2Pres : ∀ x : VarId, (x : Nat) < nv0 + 23 ∨ nv0 + 26 ≤ (x : Nat) → eP2.lookup? x = eI2.lookup? x := by
      intro x hx
      rw [hPres2 x (hx.imp (fun _ => by dsimp [VarId] at *; omega) id)]
      rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    have hP2Low : ∀ x : VarId, (x : Nat) < nv0 + 12 → x ≠ nv0 + 8 → eP2.lookup? x = eL.lookup? x := by
      intro x hx hne8
      rw [hP2Pres x (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI2]
      rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hP1Low x hx hne8
    -- `i3 := pI + 3`
    refine .letOp
      (mapM2 (by rw [hP2Low (nv0 + 5) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; dsimp [eL, eEntry]; peel_lk; exact lookup_self ..)
             (by rw [hP2Low (nv0 + 11) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; dsimp [eL]; exact lookup_self ..))
      (eval_addIdx_op hTy curIdx 3#64 h3) ?_
    let eI3 := eP2.bind (nv0 + 14) (.word idxTy (curIdx + 3#64))
    change OmniEval progO eI3 jpsFast h3 _ Q
    -- Peel Step 3
    have hEnv3Props := hMkStepEnv paramVals2 (curIdx + 3#64) (((acc0 * xBv + t0) * xBv + t1) * xBv + t2) hPVLen2 hCapSlots2
    obtain ⟨vArr3, Qmid3, hSrcArr3, hCall3, hCont3⟩ :=
      arrayFold_one_step_peel hValid hfindD hBody hTy hNe3
        hEnv3Props.1 hEnv3Props.2.1 hDual3
    have _ : vArr3 = vArr := by
      have h3A := hEnv3Props.2.2.2 cert.arrSlot pArr hArrNeIdx hArrNeAcc hpArr.1
      rw [hpArr.2] at h3A
      exact Option.some.inj (hSrcArr3.symm.trans (h3A.trans hCapArr))
    subst vArr3
    refine emit_callReadProgO
      (mapM2 (by dsimp [eI3]; rw [lookup_ne (by dsimp [VarId] at *; omega), hP2Low arrId (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]; exact (heLCap arrId hArrLt).trans hCapArr)
             (lookup_self ..))
      hCall3 ?_
    intro vElem3 h4 hQm3
    obtain ⟨t3, acc3, xBv3, paramVals3, hProj3, hSrcAcc3, hSrcMul3, hPVLen3, hInvSlots3, hDual4⟩ :=
      hCont3 vElem3 h4 hQm3
    have _ := some_word_inj (hEnv3Props.2.2.1.symm.trans hSrcAcc3); subst acc3
    have _ : xBv3 = xBv := by
      have h3M := hEnv3Props.2.2.2 cert.mulSlot pMul hMulNeIdx hMulNeAcc hpMul.1
      rw [hpMul.2] at h3M
      exact some_word_inj (hSrcMul3.symm.trans (h3M.trans hCapMul))
    subst xBv3
    have hCapSlots3 : ∀ k p, k ≠ cert.idxSlot → k ≠ cert.accSlot → d.params[k]? = some p →
        capEnv.lookup? p.id = paramVals3[k]? :=
      fun k p hk1 hk2 hpk => (hEnv3Props.2.2.2 k p hk1 hk2 hpk).symm.trans (hInvSlots3 k p hk1 hk2 hpk)
    rw [hStep3Eq] at hDual4
    refine emitElemProj_replay hProj3 (lookup_self ..) ?_
    intro eP3 hPres3 hT3Lk
    have hP3Pres : ∀ x : VarId, (x : Nat) < nv0 + 26 ∨ nv0 + 29 ≤ (x : Nat) → eP3.lookup? x = eI3.lookup? x := by
      intro x hx
      rw [hPres3 x (hx.imp (fun _ => by dsimp [VarId] at *; omega) id)]
      rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
    have hP3Low : ∀ x : VarId, (x : Nat) < nv0 + 12 → x ≠ nv0 + 8 → eP3.lookup? x = eL.lookup? x := by
      intro x hx hne8
      rw [hP3Pres x (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI3]
      rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hP2Low x hx hne8
    have hP3High : ∀ x : VarId, nv0 + 29 ≤ (x : Nat) → eP3.lookup? x = eM0.lookup? x := by
      intro x hx
      rw [hP3Pres x (Or.inr hx)]; dsimp [eI3]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      rw [hP2Pres x (Or.inr (by dsimp [VarId] at *; omega))]; dsimp [eI2]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      rw [hP1Pres x (Or.inr (by dsimp [VarId] at *; omega))]; dsimp [eI1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hP0High x hx
    -- Recover `t0`, `t1`, `t2`, `t3`, `x2`, `pAcc`, `mulId`, `pI`, `nv0`, `stopId` in `eP3`
    have hP3_T0 : eP3.lookup? (nv0 + 19) = some (.word .i64 t0) := by
      rw [hP3Pres (nv0 + 19) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI3]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      rw [hP2Pres (nv0 + 19) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI2]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      rw [hP1Pres (nv0 + 19) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hT0Lk
    have hP3_T1 : eP3.lookup? (nv0 + 22) = some (.word .i64 t1) := by
      rw [hP3Pres (nv0 + 22) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI3]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      rw [hP2Pres (nv0 + 22) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI2]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hT1Lk
    have hP3_T2 : eP3.lookup? (nv0 + 25) = some (.word .i64 t2) := by
      rw [hP3Pres (nv0 + 25) (Or.inl (by dsimp [VarId] at *; omega))]; dsimp [eI3]; rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hT2Lk
    have hP3_X2 : eP3.lookup? (nv0 + 29) = some (.word .i64 x2Val) := by
      rw [hP3High (nv0 + 29) (by dsimp [VarId] at *; omega)]; dsimp [eM0]; peel_lk; exact lookup_self ..
    have hP3_PAcc : eP3.lookup? (nv0 + 31) = some (.word .i64 pAccVal) := by
      rw [hP3High (nv0 + 31) (by dsimp [VarId] at *; omega)]; exact lookup_self ..
    have hP3_Mul : eP3.lookup? mulId = some (.word .i64 xBv) := by
      rw [hP3Low mulId (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega), heLCap mulId hMulLt]; exact hCapMul
    have hP3_Stop : eP3.lookup? stopId = some (.word idxTy stopBv) := by
      rw [hP3Low stopId (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega), heLCap stopId hStopLt]; exact hCapStop
    have hP3_PI : eP3.lookup? (nv0 + 5) = some (.word idxTy curIdx) := by
      rw [hP3Low (nv0 + 5) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]
      dsimp [eL, eEntry]; peel_lk; exact lookup_self ..
    have hP3_Four : eP3.lookup? nv0 = some (.word idxTy 4#64) := by
      rw [hP3Low nv0 (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]
      dsimp [eL, eEntry]; peel_lk; exact hCapFFour
    -- Evaluate Estrin tree + `i4` + `rem4`
    refine .letOp (mapM2 hP3_T0 hP3_Mul) (eval_mul64_op _ _ h4) ?_
    refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hP3_T1)) (eval_add64_op _ _ h4) ?_
    refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hP3_X2)) (eval_mul64_op _ _ h4) ?_
    refine .letOp (mapM2 (by peel_lk; exact hP3_T2)
      (by (repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]); exact hP3_Mul))
      (eval_mul64_op _ _ h4) ?_
    refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hT3Lk)) (eval_add64_op _ _ h4) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..)) (eval_add64_op _ _ h4) ?_
    refine .letOp (mapM2 (by peel_lk; exact hP3_PAcc) (lookup_self ..)) (eval_add64_op _ _ h4) ?_
    refine .letOp (mapM2 (by peel_lk; exact hP3_PI) (by peel_lk; exact hP3_Four))
      (eval_addIdx_op hTy _ _ h4) ?_
    refine .letOp (mapM2
      (by (repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]); exact hP3_Stop)
      (lookup_self ..))
      (eval_subIdx_op hTy _ _ h4) ?_
    let sAllVal := pAccVal + (((t0 * xBv + t1) * x2Val) + (t2 * xBv + t3))
    let i4Val := curIdx + 4#64
    let rem4Val := stopBv - i4Val
    have hEstrinEq : (((acc0 * xBv + t0) * xBv + t1) * xBv + t2) * xBv + t3 = sAllVal :=
      estrin4_identity acc0 xBv t0 t1 t2 t3
    rw [hEstrinEq] at hDual4
    let eEnd := (((((((((eP3.bind (nv0 + 32) (.word .i64 (t0 * xBv))).bind
      (nv0 + 33) (.word .i64 (t0 * xBv + t1))).bind
      (nv0 + 36) (.word .i64 ((t0 * xBv + t1) * x2Val))).bind
      (nv0 + 34) (.word .i64 (t2 * xBv))).bind
      (nv0 + 37) (.word .i64 (t2 * xBv + t3))).bind
      (nv0 + 35) (.word .i64 (((t0 * xBv + t1) * x2Val) + (t2 * xBv + t3)))).bind
      (nv0 + 38) (.word .i64 sAllVal)).bind
      (nv0 + 15) (.word idxTy i4Val)).bind
      (nv0 + 16) (.word idxTy rem4Val))
    change OmniEval progO eEnd jpsFast h4 _ Q
    have hEndCap : ∀ x : VarId, (x : Nat) < nv0 → eEnd.lookup? x = capEnv.lookup? x := by
      intro x hx; dsimp [eEnd]
      repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact (hP3Low x (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)).trans (heLCap x hx)
    have hEndRem4 : eEnd.lookup? (nv0 + 16) = some (.word idxTy rem4Val) := lookup_self ..
    have hEndI4 : eEnd.lookup? (nv0 + 15) = some (.word idxTy i4Val) := by
      dsimp [eEnd]; peel_lk; exact lookup_self ..
    have hEndSAll : eEnd.lookup? (nv0 + 38) = some (.word .i64 sAllVal) := by
      dsimp [eEnd]; peel_lk; exact lookup_self ..
    have hEndFour : eEnd.lookup? nv0 = some (.word idxTy 4#64) := by
      dsimp [eEnd]; peel_lk; exact hP3_Four
    have hEndZero8 : eEnd.lookup? (nv0 + 3) = some (.word .i8 0#64) := by
      dsimp [eEnd]; peel_lk
      rw [hP3Low (nv0 + 3) (by dsimp [VarId] at *; omega) (by dsimp [VarId] at *; omega)]
      dsimp [eL, eEntry]; peel_lk; exact hCapFZero8
    by_cases hUlt : rem4Val.ult 4#64 = true
    · refine .guardTrue (by dsimp only [evalGuard, idxTy] at *; simp [clamp_idxTy hTy, hEndRem4, hEndFour, hUlt]) ?_
      have hTailNeFast : tailJp ≠ fastJp := by dsimp [tailJp, fastJp, JoinPointId]; omega
      have hjfTail : jpsFast.find? (·.id == tailJp) =
          some (.mk tailJp d.params capEnv jps0 tailBody) := by
        have hne1 : (fastJp == tailJp) = false := beq_eq_false_iff_ne.mpr (Ne.symm hTailNeFast)
        have hne2 : (tailJp != fastJp) = true := bne_iff_ne.mpr hTailNeFast
        simp [jpsFast, jpsTail, List.find?, JPEntry.id, List.filter, hne1, hne2]
      have hTailMap := arrayFoldTailArgs_mapM hPVLen3 hParamBnd hEndCap hCapSlots3 hEndI4 hEndSAll
      have hTailBind := bindParamList_eq_some (params := d.params)
        (vals := mkIdxAccVals paramVals3 cert.idxSlot cert.accSlot idxTy i4Val sAllVal)
        (by rw [mkIdxAccVals_length, hPVLen3]) capEnv
      refine .jmp hTailMap hjfTail hTailBind ?_
      have hBodySub : isArrayFoldSubCode d.body = true := by
        rw [hBody]; exact isArrayFoldSubCode_rebuildBody d.name d.params cert
      have hTailEq : replaceSelfTailCall d.name tailJp d.body = tailBody := by
        rw [hBody]; exact replaceSelfTailCall_rebuildBody d.name tailJp d.params cert hReadNe
      rw [← hBody] at hDual4
      have hSim := replaceSelfTailCall_sim (nv0 := nv0) (tailJp := tailJp) (capTail := capEnv) (jps0 := jps0)
        hfindD hBodyMax hBodySub hDual4 rfl hBodySub hBodyMax
        (bindParamsTotal d.params (mkIdxAccVals paramVals3 cert.idxSlot cert.accSlot idxTy i4Val sAllVal) capEnv)
        (envAgreeBelow_bindParams d.params _ (envAgreeBelow_nil nv0 capEnv))
      simpa only [hTailEq] using hSim
    · have hUltF : rem4Val.ult 4#64 = false := Bool.eq_false_of_ne_true hUlt
      have hGe4 : 4 ≤ rem4Val.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hUltF
        change ¬ (rem4Val.toNat < 4) at hUltF; omega
      have hI4Le : i4Val.toNat ≤ stopBv.toNat := by dsimp [i4Val]; omega
      have hRem4Nat : rem4Val.toNat = stopBv.toNat - (curIdx.toNat + 4) := by
        dsimp only [rem4Val]
        rw [BitVec.toNat_sub_of_le hI4Le]
        dsimp only [i4Val]
        rw [hAdd4Nat]
      have hFuel' : rem4Val.toNat / 4 ≤ fuel' := by rw [hRem4Nat]; omega
      refine .guardFalse (by dsimp only [evalGuard, idxTy] at *; simp [clamp_idxTy hTy, hEndRem4, hEndFour, hUltF]) ?_
      have hjfFast : jpsFast.find? (·.id == fastJp) =
          some (.mk fastJp fastParams capF jpsTail fastBody) := by
        simp only [jpsFast, List.find?_cons, JPEntry.id, beq_self_eq_true]
      refine .jmp (mapM3 hEndI4 hEndZero8 hEndSAll) hjfFast rfl ?_
      have hEnv4Props := hMkStepEnv paramVals3 i4Val sAllVal hPVLen3 hCapSlots3
      exact ih i4Val 0#64 sAllVal _ h4 hFuel' hI4Le hGe4
        hEnv4Props.1 hEnv4Props.2.1 hEnv4Props.2.2.2
        (Or.inr ⟨rfl, hEnv4Props.2.2.1, initAccBv, hCapInitAcc⟩) hDual4

/-- **Unconditional `OmniEval` Refinement for `matchArrayFoldDecl?`**:
every certified self-tail-recursive `.i64` indexed `[i, stop)` Estrin `Array` fold declaration `d`
is refined by `buildKWay4ArrayFold (d.maxVar + 1) (d.body.maxJp + 1) d.params cert` (`0` recursive
calls, 4-way Estrin ring tree + fuel-free `< 4`-trip `tailJp` epilogue). -/
theorem arrayFold_refine {progR progO : ProgEnv} {d : Decl} {cert : ArrayFoldCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hm : matchArrayFoldDecl? d = some cert)
    (hJps : jps = [])
    (hDual : OmniEvalDual progR progO env jps h d.body Q) :
    OmniEval progO env jps h (buildKWay4ArrayFold (d.maxVar + 1) (d.body.maxJp + 1) d.params cert) Q := by
  subst hJps
  let nv0 : VarId := d.maxVar + 1
  let nj0 : JoinPointId := d.body.maxJp + 1
  unfold matchArrayFoldDecl? at hm
  cases hex : extractArrayFoldCert? d with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hValid, hEqB⟩
    have hBody : d.body = rebuildArrayFoldBody d.name d.params cert :=
      Code.exactEq_sound _ _ hEqB
    have hVCopy := hValid
    unfold validArrayFoldCert at hVCopy; dsimp only at hVCopy
    obtain ⟨hTopB, hVCopy⟩ := unpack_if_false hVCopy
    have hReadNe : cert.readFn ≠ d.name :=
      beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hTopB).2
    obtain ⟨hTyB, hVCopy⟩ := unpack_if_not_false hVCopy
    have hTy : cert.idxTy = .i64 ∨ cert.idxTy = .usize := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hTyB
      exact hTyB
    obtain ⟨_, hVCopy⟩ := unpack_if_not_false hVCopy
    obtain ⟨hSl, _⟩ := unpack_if_not_false hVCopy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSl
    have hBodyMax : d.body.maxVar < nv0 := by
      dsimp [nv0, Decl.maxVar]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have hParamBnd : ∀ p ∈ d.params, (p.id : Nat) < nv0 := by
      intro p hp
      dsimp [nv0, Decl.maxVar]
      have h1 := (foldl_param_max_le d.params 0).2 p hp
      exact Nat.lt_succ_of_le (Nat.le_trans h1 (Nat.le_max_left _ _))
    have hBodySub : isArrayFoldSubCode d.body = true := by
      rw [hBody]; exact isArrayFoldSubCode_rebuildBody d.name d.params cert
    have hTailEq : replaceSelfTailCall d.name nj0 d.body =
        rebuildArrayFoldTailJpBody nj0 d.params cert := by
      rw [hBody]; exact replaceSelfTailCall_rebuildBody d.name nj0 d.params cert hReadNe
    have hDualBody : OmniEvalDual progR progO env [] h (rebuildArrayFoldBody d.name d.params cert) Q := by
      rw [← hBody]; exact hDual
    obtain ⟨idx0, stop0, hIdx0, hStop0⟩ := arrayFold_entry_idx_stop hValid hTy hDualBody
    have hIdxLt : ((arrayFoldParamIds d.params cert).2.1 : Nat) < nv0 := by
      cases hP : d.params[cert.idxSlot]? with
      | none =>
        exact absurd hSl.1.1.1.1.2 (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hP))
      | some pI =>
        simp only [arrayFoldParamIds, hP, Option.map_some, Option.getD_some]
        exact hParamBnd pI (getElem?_mem hP)
    have hStopLt : ((arrayFoldParamIds d.params cert).2.2.1 : Nat) < nv0 := by
      cases hP : d.params[cert.stopSlot]? with
      | none =>
        exact absurd hSl.1.1.1.2 (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hP))
      | some pS =>
        simp only [arrayFoldParamIds, hP, Option.map_some, Option.getD_some]
        exact hParamBnd pS (getElem?_mem hP)
    change OmniEval progO env [] h (buildKWay4ArrayFold nv0 nj0 d.params cert) Q
    unfold buildKWay4ArrayFold
    refine .jp (.letLit ?_)
    have hL4 : evalLit (.word cert.idxTy 4#64) = .word cert.idxTy 4#64 := by
      simp [evalLit, clamp_idxTy hTy]
    rw [hL4]
    let e4 := env.bind nv0 (.word cert.idxTy 4#64)
    change OmniEval progO e4 _ h _ Q
    have he4Idx : e4.lookup? (arrayFoldParamIds d.params cert).2.1 = some (.word cert.idxTy idx0) := by
      dsimp only [e4]; rw [lookup_ne (Nat.ne_of_lt hIdxLt)]; exact hIdx0
    have he4Stop : e4.lookup? (arrayFoldParamIds d.params cert).2.2.1 = some (.word cert.idxTy stop0) := by
      dsimp only [e4]; rw [lookup_ne (Nat.ne_of_lt hStopLt)]; exact hStop0
    dsimp only [arrayFoldParamIds] at he4Idx he4Stop
    have he4Four : e4.lookup? nv0 = some (.word cert.idxTy 4#64) := lookup_self ..
    by_cases hUlt0 : idx0.ult stop0 = true
    · refine .guardTrue (by dsimp only [evalGuard]; simp [clamp_idxTy hTy, he4Idx, he4Stop, hUlt0]) ?_
      refine .letOp (mapM2 he4Stop he4Idx) (eval_subIdx_op hTy stop0 idx0 h) ?_
      let rem0 := stop0 - idx0
      let eRem := e4.bind (nv0 + 1) (.word cert.idxTy rem0)
      change OmniEval progO eRem _ h _ Q
      have heRem0 : eRem.lookup? (nv0 + 1) = some (.word cert.idxTy rem0) := lookup_self ..
      have heRem4 : eRem.lookup? nv0 = some (.word cert.idxTy 4#64) := by
        dsimp [eRem]; rw [lookup_ne (by dsimp [VarId]; omega)]; exact he4Four
      by_cases hRemUlt : rem0.ult 4#64 = true
      · refine .guardTrue (by dsimp only [evalGuard]; simp [clamp_idxTy hTy, heRem0, heRem4, hRemUlt]) ?_
        have hSim := replaceSelfTailCall_sim (nv0 := nv0) (tailJp := nj0) (capTail := env) (jps0 := [])
          hfindD hBodyMax hBodySub hDual rfl hBodySub hBodyMax eRem
          (envAgreeBelow_right_bind_ge (by dsimp [VarId]; omega) _
            (envAgreeBelow_right_bind_ge (Nat.le_refl _) _ (envAgreeBelow_refl nv0 env)))
        simpa only [hTailEq] using hSim
      · have hRemUltF : rem0.ult 4#64 = false := Bool.eq_false_of_ne_true hRemUlt
        have hGe4 : 4 ≤ rem0.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hRemUltF
          change ¬ (rem0.toNat < 4) at hRemUltF; omega
        have hIdxLeStop : idx0.toNat ≤ stop0.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq] at hUlt0
          exact Nat.le_of_lt hUlt0
        refine .guardFalse (by dsimp only [evalGuard]; simp [clamp_idxTy hTy, heRem0, heRem4, hRemUltF]) ?_
        refine .letLit (.letLit (.letLit ?_))
        have hLO8 : evalLit (.word .i8 1#64) = .word .i8 1#64 := by decide
        have hLZ8 : evalLit (.word .i8 0#64) = .word .i8 0#64 := by decide
        have hLZ64 : evalLit (.word .i64 0#64) = .word .i64 0#64 := by decide
        rw [hLO8, hLZ8, hLZ64]
        let capF := ((eRem.bind (nv0 + 2) (.word .i8 1#64)).bind
          (nv0 + 3) (.word .i8 0#64)).bind (nv0 + 4) (.word .i64 0#64)
        have hCFPres : ∀ x : VarId, (x : Nat) < nv0 → capF.lookup? x = env.lookup? x := by
          intro x hx; dsimp only [capF, eRem, e4]
          repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
        have hCF_Idx : capF.lookup? (arrayFoldParamIds d.params cert).2.1 = some (.word cert.idxTy idx0) :=
          (hCFPres _ hIdxLt).trans hIdx0
        have hCF_O8 : capF.lookup? (nv0 + 2) = some (.word .i8 1#64) := by
          dsimp only [capF]; peel_lk; exact lookup_self ..
        have hCF_Z64 : capF.lookup? (nv0 + 4) = some (.word .i64 0#64) := lookup_self ..
        have hCF_Four : capF.lookup? nv0 = some (.word cert.idxTy 4#64) := by
          dsimp only [capF, eRem, e4]; peel_lk; exact lookup_self ..
        have hCF_Z8 : capF.lookup? (nv0 + 3) = some (.word .i8 0#64) := by
          dsimp only [capF]; peel_lk; exact lookup_self ..
        refine .jp ?_
        refine .jmp (mapM3 hCF_Idx hCF_O8 hCF_Z64)
          (by simp only [List.find?_cons, JPEntry.id, beq_self_eq_true]; rfl) rfl ?_
        exact arrayFold_fastBody_loop hValid hfindD hBody hTy hBodyMax hParamBnd hStop0
          capF hCFPres hCF_Four hCF_Z8
          (rem0.toNat / 4) idx0 1#64 0#64 env h
          (Nat.le_refl _) hIdxLeStop hGe4 hIdx0 hStop0
          (fun _ _ _ _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) hDualBody
    · have hUlt0F : idx0.ult stop0 = false := Bool.eq_false_of_ne_true hUlt0
      refine .guardFalse (by dsimp only [evalGuard]; simp [clamp_idxTy hTy, he4Idx, he4Stop, hUlt0F]) ?_
      have hSim := replaceSelfTailCall_sim (nv0 := nv0) (tailJp := nj0) (capTail := env) (jps0 := [])
        hfindD hBodyMax hBodySub hDual rfl hBodySub hBodyMax e4
        (envAgreeBelow_right_bind_ge (Nat.le_refl _) _ (envAgreeBelow_refl nv0 env))
      simpa only [hTailEq] using hSim

/-- Lift any `OmniEval progR` derivation into `OmniEvalDual progR progO` given a whole-module
declaration refiner `hDeclRefine` over `OmniEvalDual`. -/
theorem omniEval_to_dual {progR progO : ProgEnv}
    (hFindSome : ∀ fn d, progR.decls.find? (·.name == fn) = some d →
      ∃ dO, progO.decls.find? (·.name == fn) = some dO ∧ dO.params = d.params ∧
        (∀ env h Q, OmniEvalDual progR progO env [] h d.body Q →
          OmniEval progO env [] h dO.body Q))
    (hFindNone : ∀ fn, progR.decls.find? (·.name == fn) = none →
      progO.decls.find? (·.name == fn) = none)
    (hExtEq : progO.extCall = progR.extCall)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR env jps h c Q) :
    OmniEvalDual progR progO env jps h c Q := by
  induction hEv with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | letLit _ ih => exact .letLit ih
  | letOp ha ho _ ih => exact .letOp ha ho ih
  | alloc ho hs ha _ ih => exact .alloc ho hs ha ih
  | reuse hsl ho hs hr _ ih => exact .reuse hsl ho hs hr ih
  | rcInc hs hi _ ih => exact .rcInc hs hi ih
  | rcDec hs hd _ ih => exact .rcDec hs hd ih
  | callExtern ha hno hext _ ihK =>
    exact .callExtern ha hno (hFindNone _ hno) (by rw [hExtEq]; exact hext) ihK
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid ha hf hb _ _ ihCallee ihK =>
    obtain ⟨dO, hfO, hpO, hRefO⟩ := hFindSome fn d hf
    exact .callInternal ha hf hb ihCallee hfO (by rw [hpO]; exact hb) (hRefO calleeEnv h Qmid ihCallee) ihK
  | cases hs hm _ ih => exact .cases hs hm ih
  | jp _ ih => exact .jp ih
  | jmp ha hf hb _ ih => exact .jmp ha hf hb ih
  | guardTrue hg _ ih => exact .guardTrue hg ih
  | guardFalse hg _ ih => exact .guardFalse hg ih

end LeanNative.Proofs.Passes.Wave12KWayArrayFold

