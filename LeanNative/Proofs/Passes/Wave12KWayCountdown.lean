import LeanNative.Transform.KWayLoopReassoc
import LeanNative.Semantics.OmniEvalDual
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Par.ParCheck

/-!
# Wave 12 4-Way Superscalar Countdown Monoid Reduction Proofs
(`LeanNative.Proofs.Passes.Wave12KWayCountdown`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`) algebraic laws and
`OmniEval` refinement proofs for general post-`RangeSpec` cyclic-`.jp` `.i64` countdown monoid
reductions (`CountdownRedCert` / `buildKWay4Countdown`) in `KWayLoopReassoc`:
1. Associativity, commutativity, identity, and 4-lane tree reassociation (`RedOp64.reassoc4_lanes`)
   across all 4 word monoids `{.add, .bxor, .bor, .band}`, paired with a two-sided `FALSE_GOAL`
   non-associative subtraction refutation (`false_goal_sub_nonAssoc_refuted`).
2. Unconditional `OmniEval` refinement `countdownRed_refine` (preserving untyped initial
   accumulators on zero-hit traces via the `pHit` guard) + context walker `walkCode_refine`.
-/

namespace LeanNative.Proofs.Passes.Wave12KWayCountdown

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Dataflow
open LeanNative.Transform.KWayLoopReassoc
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## 1. `RedOp64` Commutative-Monoid Algebra & Two-Sided `FALSE_GOAL` Witness -/

theorem RedOp64.eval_assoc (op : RedOp64) (a b c : BitVec 64) :
    op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases op
  · exact BitVec.add_assoc a b c
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem RedOp64.eval_comm (op : RedOp64) (a b : BitVec 64) :
    op.eval a b = op.eval b a := by
  cases op
  · exact BitVec.add_comm a b
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem RedOp64.eval_id_right (op : RedOp64) (a : BitVec 64) :
    op.eval a op.idBits = a := by
  cases op
  · exact BitVec.add_zero a
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, RedOp64.idBits, BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.bne_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [RedOp64.eval, RedOp64.idBits, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [RedOp64.eval, RedOp64.idBits, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
      decide_true, Bool.and_true]

theorem RedOp64.eval_id_left (op : RedOp64) (a : BitVec 64) :
    op.eval op.idBits a = a := by
  rw [RedOp64.eval_comm, RedOp64.eval_id_right]

private theorem RedOp64.eval_left_comm (op : RedOp64) (a b c : BitVec 64) :
    op.eval a (op.eval b c) = op.eval b (op.eval a c) := by
  rw [← RedOp64.eval_assoc, RedOp64.eval_comm op a b, RedOp64.eval_assoc]

/-- **4-Way Superscalar Lane Reassociation Theorem** (`0 bv_decide`):
updating four independent lane accumulators `(a0, a1, a2, a3)` in parallel by `(e0, e1, e2, e3)`
equals four sequential source updates on `init ⊕ ((a0 ⊕ a1) ⊕ (a2 ⊕ a3))`. -/
theorem RedOp64.reassoc4_lanes (op : RedOp64) (init a0 a1 a2 a3 e0 e1 e2 e3 : BitVec 64) :
    op.eval (op.eval (op.eval (op.eval
      (op.eval init (op.eval (op.eval a0 a1) (op.eval a2 a3))) e0) e1) e2) e3 =
    op.eval init (op.eval (op.eval (op.eval a0 e0) (op.eval a1 e1))
                          (op.eval (op.eval a2 e2) (op.eval a3 e3))) := by
  simp only [RedOp64.eval_assoc]
  congr 1; congr 1
  rw [RedOp64.eval_left_comm op a3 e0,
      RedOp64.eval_left_comm op a2 e0,
      RedOp64.eval_left_comm op a1 e0]
  congr 1; congr 1
  rw [RedOp64.eval_left_comm op a3 e1,
      RedOp64.eval_left_comm op a2 e1]
  congr 1; congr 1
  exact RedOp64.eval_left_comm op a3 e2 e3

/-- **Two-Sided `FALSE_GOAL` Regression**: non-associative `.sub .i64` is rejected by
`matchRedOp64?` and violates 4-lane tree reassociation on concrete 64-bit inputs, while `.add .i64`
is accepted and satisfies `RedOp64.reassoc4_lanes`. -/
theorem false_goal_sub_nonAssoc_refuted :
    matchRedOp64? (.sub .i64) = none ∧
    ((((10#64 - 1#64) - 2#64) - 3#64) - 4#64) ≠
      (10#64 - (((0#64 - 1#64) - (0#64 - 2#64)) - ((0#64 - 3#64) - (0#64 - 4#64)))) ∧
    matchRedOp64? (.add .i64) = some .add ∧
    RedOp64.add.eval (RedOp64.add.eval (RedOp64.add.eval (RedOp64.add.eval
      (RedOp64.add.eval 10#64 (RedOp64.add.eval (RedOp64.add.eval 0#64 0#64) (RedOp64.add.eval 0#64 0#64)))
      1#64) 2#64) 3#64) 4#64 =
    RedOp64.add.eval 10#64
      (RedOp64.add.eval (RedOp64.add.eval (RedOp64.add.eval 0#64 1#64) (RedOp64.add.eval 0#64 2#64))
                        (RedOp64.add.eval (RedOp64.add.eval 0#64 3#64) (RedOp64.add.eval 0#64 4#64))) := by
  refine ⟨rfl, by decide, rfl, RedOp64.reassoc4_lanes .add 10#64 0#64 0#64 0#64 0#64 1#64 2#64 3#64 4#64⟩

/-! ## 2. Environment, `bindParamList`, `SymEnv` & `PrimOp` Helpers -/

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem bool_true_of_not_false {b : Bool} (h : ¬ (b = false)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem some_word_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : some (Val.word s1 a) = some (Val.word s2 b)) : a = b := by
  injection h with h1; injection h1

private theorem word_val_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : Val.word s1 a = Val.word s2 b) : a = b := by
  injection h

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

private theorem mapM6 {env : VarEnv} {x1 x2 x3 x4 x5 x6 : VarId} {v1 v2 v3 v4 v5 v6 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2)
    (h3 : env.lookup? x3 = some v3) (h4 : env.lookup? x4 = some v4)
    (h5 : env.lookup? x5 = some v5) (h6 : env.lookup? x6 = some v6) :
    [x1, x2, x3, x4, x5, x6].mapM env.lookup? = some [v1, v2, v3, v4, v5, v6] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2, h3, h4, h5, h6]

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

private theorem mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons x rest ih =>
    obtain ⟨y, ys', _, hrest, rfl⟩ := mapM_cons_some_gen h
    simp [ih hrest]

private theorem mapM_getElem? {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {k : Nat} {x : α} (hx : xs[k]? = some x) :
    ∃ y, ys[k]? = some y ∧ f x = some y := by
  induction xs generalizing ys k with
  | nil => simp at hx
  | cons hd tl ih =>
    obtain ⟨y0, ys', hy0, htl, rfl⟩ := mapM_cons_some_gen h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      exact ⟨y0, rfl, hy0⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact ih htl hx

private theorem mapM_eq_of_getElem? {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (hElem : ∀ (k : Nat) x y, xs[k]? = some x → ys[k]? = some y → f x = some y) :
    xs.mapM f = some ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ysRest =>
      have h0 := hElem 0 x y rfl rfl
      have hRest := ih (Nat.succ.inj hlen) (fun k a b ha hb => hElem (k + 1) a b ha hb)
      simp [List.mapM_cons, h0, hRest]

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

private theorem find_filter_ne_sym (m : SymEnv) {x y : VarId} (hne : y ≠ x) :
    (m.filter (·.1 != x)).find? (·.1 == y) = m.find? (·.1 == y) := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.filter_cons]
    by_cases h1 : hd.1 = x
    · subst h1
      have hfy : (hd.1 == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      rw [List.find?_cons]
      simp [hfy, ih]
    · have hfx : (hd.1 != x) = true := bne_iff_ne.mpr h1
      simp [hfx, List.find?_cons, ih]

private theorem lookupSym_bind (sym : SymEnv) (x y : VarId) (r : DagRef) :
    lookupSym? (bindSym sym x r) y = if y == x then some r else lookupSym? sym y := by
  unfold lookupSym? bindSym
  by_cases h : y = x
  · subst h; simp
  · have hf1 : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    have hf2 : (y == x) = false := beq_eq_false_iff_ne.mpr h
    rw [List.find?_cons]
    simp [hf1, hf2, find_filter_ne_sym sym h]

private theorem lookupSym_erase (sym : SymEnv) (x y : VarId) :
    lookupSym? (eraseSym sym x) y = if y == x then none else lookupSym? sym y := by
  unfold lookupSym? eraseSym
  by_cases h : y = x
  · subst h
    have hnone : ∀ l : SymEnv, (l.filter (·.1 != y)).find? (·.1 == y) = none := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih =>
        rw [List.filter_cons]
        by_cases h1 : hd.1 = y
        · subst h1; simp [ih]
        · have hne : (hd.1 != y) = true := bne_iff_ne.mpr h1
          have hfe : (hd.1 == y) = false := beq_eq_false_iff_ne.mpr h1
          simp [hne, hfe, ih]
    simp [hnone]
  · have hf : (y == x) = false := beq_eq_false_iff_ne.mpr h
    simp [hf, find_filter_ne_sym sym h]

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

private theorem inv_eq_prim64 {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.eq .i64) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word .i64 a ∧ v2 = .word .i64 b ∧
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
      simp only [clamp64]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_sub64 {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.sub .i64) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word .i64 a ∧ v2 = .word .i64 b ∧ out = .word .i64 (a - b) := by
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

private theorem inv_zext_i1_i8 {v1 out : Val} {h : Heap}
    (hop : evalPrimOp (.zext .i1 .i8) [v1] h = some out) :
    ∃ a : BitVec 64, v1 = .word .i1 a ∧ out = .word .i8 (ScalarTy.i1.clamp a) ∧
      (ScalarTy.i1.clamp a = 0#64 ∨ ScalarTy.i1.clamp a = 1#64) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    dsimp only [evalPrimOp] at hop
    split at hop <;> cases hop
    rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, _⟩
    have hcl : ScalarTy.i8.clamp (ScalarTy.i1.clamp a) = ScalarTy.i1.clamp a := by
      unfold ScalarTy.clamp ScalarTy.mask64
      simp only [BitVec.and_assoc]; rfl
    have h01 : ScalarTy.i1.clamp a = 0#64 ∨ ScalarTy.i1.clamp a = 1#64 := by
      unfold ScalarTy.clamp ScalarTy.mask64
      by_cases hb0 : a.getLsbD 0 = true
      · refine Or.inr (BitVec.eq_of_getLsbD_eq fun i _ => ?_)
        by_cases hi0 : i = 0
        · subst hi0; simpa using hb0
        · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
            rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit]
            cases i with | zero => contradiction | succ _ => simp [Nat.shiftRight_succ_inside]
          simp [h1]
      · have hb0F : a.getLsbD 0 = false := Bool.eq_false_of_ne_true hb0
        refine Or.inl (BitVec.eq_of_getLsbD_eq fun i _ => ?_)
        by_cases hi0 : i = 0
        · subst hi0; simpa using hb0F
        · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
            rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit]
            cases i with | zero => contradiction | succ _ => simp [Nat.shiftRight_succ_inside]
          simp [h1]
    rw [hcl]
    exact ⟨a, rfl, rfl, h01⟩

private theorem inv_redOp64 (op : RedOp64) {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp op.prim [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word .i64 a ∧ v2 = .word .i64 b ∧
      out = .word .i64 (op.eval a b) := by
  cases op <;> (
    cases v1 with
    | ptr _ | imm _ | unit => simp [RedOp64.prim, evalPrimOp] at hop
    | word s1 a =>
      cases v2 with
      | ptr _ | imm _ | unit => simp [RedOp64.prim, evalPrimOp] at hop
      | word s2 b =>
        dsimp only [RedOp64.prim, evalPrimOp] at hop
        split at hop <;> cases hop
        rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
        simp only [clamp64]
        exact ⟨a, b, rfl, rfl, rfl⟩)

private theorem eval_redOp64 (op : RedOp64) (a b : BitVec 64) (h : Heap) :
    evalPrimOp op.prim [.word .i64 a, .word .i64 b] h = some (.word .i64 (op.eval a b)) := by
  cases op <;> simp [RedOp64.prim, RedOp64.eval, evalPrimOp]

private theorem eval_sub64_op (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.sub .i64) [.word .i64 a, .word .i64 b] h = some (.word .i64 (a - b)) := by
  dsimp only [evalPrimOp]; simp

private theorem eval_bor8_op {a b : BitVec 64}
    (hClamp : ScalarTy.i8.clamp (a ||| b) = a ||| b) (h : Heap) :
    evalPrimOp (.bor .i8) [.word .i8 a, .word .i8 b] h = some (.word .i8 (a ||| b)) := by
  dsimp only [evalPrimOp]; simp [hClamp]

private instance : ReflBEq DagRef where
  rfl {a} := by
    cases a with
    | curIv => rfl
    | invParam s => exact @beq_self_eq_true Nat _ _ s
    | node i => exact @beq_self_eq_true Nat _ _ i

private instance : LawfulBEq DagRef where
  eq_of_beq {a b} h :=
    match a, b, h with
    | .curIv, .curIv, _ => rfl
    | .invParam _, .invParam _, h => congrArg DagRef.invParam (@beq_iff_eq Nat _ _ _ _ |>.mp h)
    | .node _, .node _, h => congrArg DagRef.node (@beq_iff_eq Nat _ _ _ _ |>.mp h)

private theorem inv_guard_wordEq64 {a b : VarId} {env : VarEnv} {h : Heap} {res : Bool}
    (hg : evalGuard (.wordEq .i64 a b) env h = some res) :
    ∃ va vb : BitVec 64,
      env.lookup? a = some (.word .i64 va) ∧
      env.lookup? b = some (.word .i64 vb) ∧
      res = (va == vb) := by
  simp only [evalGuard, Option.bind_eq_bind] at hg
  cases ha : env.lookup? a with
  | none => simp [ha] at hg
  | some ua =>
    simp only [ha, Option.bind_some] at hg
    cases hb : env.lookup? b with
    | none => simp [hb] at hg
    | some ub =>
      simp only [hb, Option.bind_some] at hg
      cases ua with
      | ptr _ | imm _ | unit => simp at hg
      | word s1 va =>
        cases ub with
        | ptr _ | imm _ | unit => simp at hg
        | word s2 vb =>
          dsimp only at hg
          split at hg <;> cases hg
          rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
          simp only [clamp64]
          exact ⟨va, vb, rfl, rfl, rfl⟩

private theorem inv_guard_nonZero64 {v : VarId} {env : VarEnv} {h : Heap} {res : Bool}
    (hg : evalGuard (.nonZero .i64 v) env h = some res) :
    ∃ va : BitVec 64, env.lookup? v = some (.word .i64 va) ∧ res = (va != 0#64) := by
  simp only [evalGuard, Option.bind_eq_bind] at hg
  cases hv : env.lookup? v with
  | none => simp [hv] at hg
  | some uv =>
    simp only [hv, Option.bind_some] at hg
    cases uv with
    | ptr _ | imm _ | unit => simp at hg
    | word s1 va =>
      dsimp only at hg
      split at hg <;> cases hg
      rename_i hs; simp only [beq_iff_eq] at hs; subst hs
      simp only [clamp64]
      exact ⟨va, rfl, rfl⟩

private theorem primAlwaysOutI64_sound {prim : PrimOp} {argVals : List Val} {h : Heap} {vOut : Val}
    (hI64 : primAlwaysOutI64 prim = true)
    (hop : evalPrimOp prim argVals h = some vOut) :
    ∃ bv : BitVec 64, vOut = .word .i64 bv := by
  unfold primAlwaysOutI64 at hI64
  split at hI64 <;> try (cases hI64; done)
  all_goals (
    rcases argVals with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩ <;>
      try (simp [evalPrimOp] at hop; done)
    all_goals (
      try cases v1 <;> try cases v2 <;> try cases v3
      all_goals (
        dsimp [evalPrimOp] at hop
        (try split at hop) <;> (try split at hop) <;> (try split at hop) <;>
          (cases hop <;> exact ⟨_, rfl⟩))))


/-! ## 3. DAG Replay, Single-Iteration Peeling, 4-Lane `OmniEval` Refinement & Context Walker -/

private theorem ite_some_eq_some {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) :
    b = true ∧ x = y := by
  cases b
  · cases h
  · injection h with hEq; exact ⟨rfl, hEq⟩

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

private theorem matchCases_lit8_01 {h : Heap} {env : VarEnv} {b : BitVec 64} {c0 c1 : Code}
    (hb : b = 0#64 ∨ b = 1#64) (zeroFirst : Bool) :
    matchCases (.word .i8 b) h env
      (if zeroFirst then [.litAlt (.word .i8 0) c0, .litAlt (.word .i8 1) c1]
                    else [.litAlt (.word .i8 1) c1, .litAlt (.word .i8 0) c0]) none =
      some (env, if b == 0#64 then c0 else c1) := by
  have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
  have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
  have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
  have he11 : (Val.word .i8 1#64 == Val.word .i8 1#64) = true := by decide
  have he01 : (Val.word .i8 0#64 == Val.word .i8 1#64) = false := by decide
  have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
  rcases hb with rfl | rfl <;> cases zeroFirst <;>
    simp [matchCases, Lit.normalized, evalLit, hcl0, hcl1, he00, he11, he01, he10]

private theorem clamp8_01 {b : BitVec 64} (hb : b = 0#64 ∨ b = 1#64) :
    ScalarTy.i8.clamp b = b := by
  rcases hb with rfl | rfl <;> decide

private theorem bor8_01 {a b : BitVec 64} (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
    ScalarTy.i8.clamp (a ||| b) = (a ||| b) ∧ ((a ||| b) = 0#64 ∨ (a ||| b) = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private def mkEntryVals (initVals : List Val) (ivSlot accSlot : Nat)
    (iv : BitVec 64) (accVal : Val) : List Val :=
  (List.range initVals.length).map fun k =>
    if k == ivSlot then .word .i64 iv
    else if k == accSlot then accVal
    else initVals[k]?.getD .unit

private theorem mkEntryVals_length (initVals : List Val) (ivSlot accSlot : Nat)
    (iv : BitVec 64) (accVal : Val) :
    (mkEntryVals initVals ivSlot accSlot iv accVal).length = initVals.length := by
  simp [mkEntryVals]

private theorem mkEntryVals_getElem? (initVals : List Val) (ivSlot accSlot : Nat)
    (iv : BitVec 64) (accVal : Val) {k : Nat} (hk : k < initVals.length) :
    (mkEntryVals initVals ivSlot accSlot iv accVal)[k]? =
      some (if k == ivSlot then .word .i64 iv
            else if k == accSlot then accVal
            else initVals[k]?.getD .unit) := by
  unfold mkEntryVals
  rw [List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem mkEntryVals_self {initVals : List Val} {ivSlot accSlot : Nat}
    {iv0 : BitVec 64} {acc0 : Val}
    (hiv : initVals[ivSlot]? = some (.word .i64 iv0))
    (hacc : initVals[accSlot]? = some acc0) :
    mkEntryVals initVals ivSlot accSlot iv0 acc0 = initVals := by
  apply List.ext_getElem (mkEntryVals_length initVals ivSlot accSlot iv0 acc0)
  intro k hk1 hk2
  have hSome := mkEntryVals_getElem? initVals ivSlot accSlot iv0 acc0 hk2
  rw [List.getElem?_eq_getElem hk1] at hSome
  injection hSome with hEq
  rw [hEq]
  by_cases h1 : k = ivSlot
  · subst h1
    rw [List.getElem?_eq_getElem hk2] at hiv
    injection hiv with hiv'
    simp [hiv']
  · have hf1 : (k == ivSlot) = false := beq_eq_false_iff_ne.mpr h1
    by_cases h2 : k = accSlot
    · subst h2
      rw [List.getElem?_eq_getElem hk2] at hacc
      injection hacc with hacc'
      simp [hf1, hacc']
    · have hf2 : (k == accSlot) = false := beq_eq_false_iff_ne.mpr h2
      simp [hf1, hf2, List.getElem?_eq_getElem hk2]

private theorem checkBackArgs_mapM_eq {params : List Param} {initVals : List Val}
    {ivSlot accSlot : Nat} {ivVar accVar : VarId} {backArgs : List VarId}
    {envEnd : VarEnv} {ivVal : BitVec 64} {accVal : Val}
    (hInitLen : initVals.length = params.length)
    (hCB : checkBackArgs params ivSlot accSlot ivVar accVar backArgs = true)
    (hIvLk : envEnd.lookup? ivVar = some (.word .i64 ivVal))
    (hAccLk : envEnd.lookup? accVar = some accVal)
    (hInvLk : ∀ k p, k ≠ ivSlot → k ≠ accSlot → params[k]? = some p →
      envEnd.lookup? p.id = initVals[k]?) :
    backArgs.mapM envEnd.lookup? =
      some (mkEntryVals initVals ivSlot accSlot ivVal accVal) := by
  unfold checkBackArgs at hCB
  rcases Bool.and_eq_true_iff.mp hCB with ⟨hBLenB, hAllB⟩
  have hBLen : backArgs.length = params.length := beq_iff_eq.mp hBLenB
  have hAll := List.all_eq_true.mp hAllB
  apply mapM_eq_of_getElem?
  · rw [mkEntryVals_length, hInitLen, hBLen]
  · intro k b y hb hy
    have hkB : k < backArgs.length := lt_of_getElem?_some hb
    have hkP : k < params.length := by omega
    have hkI : k < initVals.length := by omega
    obtain ⟨pk, hpk⟩ := getElem?_some_of_lt params hkP
    obtain ⟨vk, hvk⟩ := getElem?_some_of_lt initVals hkI
    have hSlot := hAll k (List.mem_range.mpr hkP)
    rw [hpk, hb] at hSlot
    rw [mkEntryVals_getElem? initVals ivSlot accSlot ivVal accVal hkI] at hy
    injection hy with hyEq; subst hyEq
    by_cases h1 : k = ivSlot
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hSlot ⊢
      rw [beq_iff_eq.mp hSlot]; exact hIvLk
    · have hf1 : (k == ivSlot) = false := beq_eq_false_iff_ne.mpr h1
      by_cases h2 : k = accSlot
      · subst h2; simp only [hf1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hSlot ⊢
        rw [beq_iff_eq.mp hSlot]; exact hAccLk
      · have hf2 : (k == accSlot) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢
        rw [beq_iff_eq.mp hSlot, hInvLk k pk h1 h2 hpk, hvk]; rfl

private theorem countdownTailArgs_mapM_eq {cert : CountdownRedCert} {nv0 : VarId}
    {capEnv envExit : VarEnv} {initVals : List Val}
    {ivVar accVar : VarId} {ivVal : BitVec 64} {accVal : Val}
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitBound : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (hCapPres : ∀ x : VarId, (x : Nat) < nv0 → envExit.lookup? x = capEnv.lookup? x)
    (hIvLk : envExit.lookup? ivVar = some (.word .i64 ivVal))
    (hAccLk : envExit.lookup? accVar = some accVal) :
    (countdownTailArgs cert ivVar accVar).mapM envExit.lookup? =
      some (mkEntryVals initVals cert.ivSlot cert.accSlot ivVal accVal) := by
  have hILen : initVals.length = cert.initArgs.length := mapM_length hInitMap
  apply mapM_eq_of_getElem?
  · simp [countdownTailArgs, mkEntryVals, hILen]
  · intro k b y hb hy
    unfold countdownTailArgs at hb
    rw [List.getElem?_map] at hb
    cases hRk : (List.range cert.initArgs.length)[k]? with
    | none => simp [hRk] at hb
    | some k' =>
      have hkLt : k < cert.initArgs.length := by
        have h1 := lt_of_getElem?_some hRk
        simpa [List.length_range] using h1
      rw [List.getElem?_range hkLt] at hRk
      injection hRk with hkEq; subst hkEq
      simp only [List.getElem?_range hkLt, Option.map_some, Option.some.injEq] at hb
      have hkI : k < initVals.length := by omega
      rw [mkEntryVals_getElem? initVals cert.ivSlot cert.accSlot ivVal accVal hkI] at hy
      injection hy with hyEq; subst hyEq
      by_cases h1 : k = cert.ivSlot
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hb ⊢
        subst hb; exact hIvLk
      · have hf1 : (k == cert.ivSlot) = false := beq_eq_false_iff_ne.mpr h1
        by_cases h2 : k = cert.accSlot
        · subst h2; simp only [hf1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hb ⊢
          subst hb; exact hAccLk
        · have hf2 : (k == cert.accSlot) = false := beq_eq_false_iff_ne.mpr h2
          simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          obtain ⟨ak, hak⟩ := getElem?_some_of_lt cert.initArgs hkLt
          obtain ⟨vk, hvk, hCapAk⟩ := mapM_getElem? hInitMap hak
          rw [hak] at hb; dsimp only [Option.getD] at hb; subst hb
          rw [hvk]; dsimp only [Option.getD]
          rw [hCapPres ak (hInitBound ak (getElem?_mem hak))]
          exact hCapAk

private def evalDagRef (initVals : List Val) (curIv : BitVec 64) (nodeVals : List Val) :
    DagRef → Option Val
  | .curIv => some (.word .i64 curIv)
  | .invParam slot => initVals[slot]?
  | .node idx => nodeVals[idx]?

private def DagNodeValidAt (cert : CountdownRedCert) (initVals : List Val)
    (curIv : BitVec 64) (h : Heap) (nodes : List DagNode) (nodeVals : List Val)
    (idx : Nat) : Prop :=
  match nodes[idx]? with
  | none => True
  | some (.lit s bv) => nodeVals[idx]? = some (evalLit (.word s bv))
  | some (.op _ prim refs) =>
    (∀ r ∈ refs, checkDagRefBound initVals.length idx cert.ivSlot cert.accSlot r = true) ∧
    ∃ argVals vOut,
      refs.mapM (evalDagRef initVals curIv nodeVals) = some argVals ∧
      evalPrimOp prim argVals h = some vOut ∧
      nodeVals[idx]? = some vOut

private theorem evalDagRef_append_left {initVals : List Val} {curIv : BitVec 64}
    {curVals extra : List Val} {nP ivS accS : Nat} {r : DagRef}
    (hb : checkDagRefBound nP curVals.length ivS accS r = true) :
    evalDagRef initVals curIv (curVals ++ extra) r = evalDagRef initVals curIv curVals r := by
  cases r with
  | curIv => rfl
  | invParam _ => rfl
  | node j =>
    simp only [checkDagRefBound, decide_eq_true_eq] at hb
    simp only [evalDagRef, List.getElem?_append_left hb]

private theorem mapM_evalDagRef_append_left {initVals : List Val} {curIv : BitVec 64}
    {curVals extra : List Val} {nP ivS accS : Nat} {refs : List DagRef}
    (hb : ∀ r ∈ refs, checkDagRefBound nP curVals.length ivS accS r = true) :
    refs.mapM (evalDagRef initVals curIv (curVals ++ extra)) =
      refs.mapM (evalDagRef initVals curIv curVals) := by
  induction refs with
  | nil => rfl
  | cons r rest ih =>
    have h1 := evalDagRef_append_left (initVals := initVals) (curIv := curIv) (extra := extra)
      (hb r (List.Mem.head _))
    have h2 := ih (fun r' hr' => hb r' (List.Mem.tail _ hr'))
    simp [List.mapM_cons, h1, h2]

private theorem dagNodeAlwaysI64_sound {cert : CountdownRedCert} {initVals : List Val}
    {curIv : BitVec 64} {h : Heap} {nodes : List DagNode} {nodeVals : List Val}
    (hValidNodes : ∀ idx < nodes.length, DagNodeValidAt cert initVals curIv h nodes nodeVals idx) :
    ∀ (fuel : Nat) (r : DagRef),
      dagNodeAlwaysI64 nodes fuel r = true →
      ∃ bv : BitVec 64, evalDagRef initVals curIv nodeVals r = some (.word .i64 bv)
  | _, .curIv, _ => ⟨curIv, rfl⟩
  | _, .invParam _, hD => by simp [dagNodeAlwaysI64] at hD
  | 0, .node _, hD => by simp [dagNodeAlwaysI64] at hD
  | fuel + 1, .node idx, hD => by
    unfold dagNodeAlwaysI64 at hD
    cases hN : nodes[idx]? with
    | none => simp [hN] at hD
    | some nd =>
      have hIdxLt : idx < nodes.length := lt_of_getElem?_some hN
      have hV := hValidNodes idx hIdxLt
      unfold DagNodeValidAt at hV
      rw [hN] at hD hV
      cases nd with
      | lit s bv =>
        cases s <;> try (simp at hD; done)
        exact ⟨ScalarTy.i64.clamp bv, by simp [evalDagRef, hV, evalLit]⟩
      | op sOut prim refs =>
        obtain ⟨_, argVals, vOut, hMap, hOp, hValIdx⟩ := hV
        by_cases hCopy : prim = .copy
        · subst hCopy
          rcases refs with _ | ⟨src, _ | _⟩ <;> try (simp [primAlwaysOutI64] at hD; done)
          dsimp only at hD
          obtain ⟨bv0, hSrc⟩ := dagNodeAlwaysI64_sound hValidNodes fuel src hD
          obtain ⟨v0, vs', hv0, hNil, rfl⟩ := mapM_cons_some_gen hMap
          rw [hSrc] at hv0; injection hv0 with hvEq; subst hvEq
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hNil; subst hNil
          simp only [evalPrimOp, valWellFormed, ↓reduceIte, Option.some.injEq] at hOp
          rw [← hOp] at hValIdx
          exact ⟨bv0, hValIdx⟩
        · have hPrim : primAlwaysOutI64 prim = true := by
            cases prim with
            | copy => exact absurd rfl hCopy
            | _ =>
              revert hD
              cases refs with
              | nil => intro h; exact h
              | cons r0 rs => cases rs <;> (intro h; exact h)
          obtain ⟨bv, rfl⟩ := primAlwaysOutI64_sound hPrim hOp
          exact ⟨bv, hValIdx⟩

private def SymEnvInv (cert : CountdownRedCert) (initVals : List Val)
    (curIv : BitVec 64) (curVals : List Val) (sym : SymEnv) (env : VarEnv) : Prop :=
  ∀ (x : VarId) (r : DagRef),
    lookupSym? sym x = some r →
    checkDagRefBound initVals.length curVals.length cert.ivSlot cert.accSlot r = true ∧
    ∃ v, evalDagRef initVals curIv curVals r = some v ∧ env.lookup? x = some v

private theorem checkDagRefBound_mono {nP i j ivS accS : Nat} {r : DagRef}
    (hij : i ≤ j) (h : checkDagRefBound nP i ivS accS r = true) :
    checkDagRefBound nP j ivS accS r = true := by
  cases r with
  | curIv => rfl
  | invParam _ => exact h
  | node k =>
    simp only [checkDagRefBound, decide_eq_true_eq] at h ⊢
    omega

private theorem lookupSym_initParamSym (fullParams : List Param) (ivSlot accSlot : Nat) :
    ∀ (startIdx : Nat) (rem : List Param) (x : VarId) (r : DagRef),
      lookupSym? (initParamSym fullParams ivSlot accSlot startIdx rem) x = some r →
      ∃ j p, rem[j]? = some p ∧ p.id = x ∧
        ((startIdx + j = ivSlot ∧ r = .curIv) ∨
         (startIdx + j ≠ ivSlot ∧ startIdx + j ≠ accSlot ∧ r = .invParam (startIdx + j)))
  | _, [], _, _, h => by simp [initParamSym, lookupSym?] at h
  | startIdx, p :: rest, x, r, h => by
    dsimp only [initParamSym] at h
    by_cases h1 : startIdx = ivSlot
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h
      rw [lookupSym_bind] at h
      by_cases hx : x = p.id
      · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨0, p, rfl, rfl, Or.inl ⟨ Nat.add_zero _, h.symm⟩⟩
      · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨j, p', hp', hid, hCases⟩ := lookupSym_initParamSym fullParams startIdx accSlot (startIdx + 1) rest x r h
        refine ⟨j + 1, p', hp', hid, ?_⟩
        rw [show startIdx + (j + 1) = (startIdx + 1) + j by omega]
        exact hCases
    · have hf1 : (startIdx == ivSlot) = false := beq_eq_false_iff_ne.mpr h1
      by_cases h2 : startIdx = accSlot
      · subst h2; simp only [hf1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
        rw [lookupSym_erase] at h
        by_cases hx : x = p.id
        · subst hx; simp at h
        · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨j, p', hp', hid, hCases⟩ := lookupSym_initParamSym fullParams ivSlot startIdx (startIdx + 1) rest x r h
          refine ⟨j + 1, p', hp', hid, ?_⟩
          rw [show startIdx + (j + 1) = (startIdx + 1) + j by omega]
          exact hCases
      · have hf2 : (startIdx == accSlot) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h
        rw [lookupSym_bind] at h
        by_cases hx : x = p.id
        · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact ⟨0, p, rfl, rfl, Or.inr ⟨by omega, by omega, h.symm⟩⟩
        · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨j, p', hp', hid, hCases⟩ := lookupSym_initParamSym fullParams ivSlot accSlot (startIdx + 1) rest x r h
          refine ⟨j + 1, p', hp', hid, ?_⟩
          rw [show startIdx + (j + 1) = (startIdx + 1) + j by omega]
          exact hCases

private theorem param_ne_of_not_contains {params : List Param} {dst : VarId}
    (hnc : (params.map (·.id)).contains dst = false) {k : Nat} {p : Param}
    (hp : params[k]? = some p) : p.id ≠ dst := by
  intro hEq; subst hEq
  have hMem : p.id ∈ params.map (·.id) := List.mem_map_of_mem (getElem?_mem hp)
  have hTrue : (params.map (·.id)).contains p.id = true := List.contains_iff_mem.mpr hMem
  rw [hTrue] at hnc; cases hnc

private theorem applyPreLits_preserves_var {prog : ProgEnv} {paramIds : List VarId}
    {x : VarId} (hx : paramIds.contains x = true) :
    ∀ (idx : Nat) (sym : SymEnv) (pre : List (VarId × ScalarTy × BitVec 64)) (symOut : SymEnv)
      {env : VarEnv} {jps : JPEnv} {h : Heap} {k : Code} {Q : Val → Heap → Prop},
      applyPreLitsSym paramIds idx sym pre = some symOut →
      OmniEval prog env jps h (wrapPreLits pre k) Q →
      ∃ envPre, envPre.lookup? x = env.lookup? x ∧ OmniEval prog envPre jps h k Q
  | _, _, [], _, env, _, _, _, _, _, hEv => ⟨env, rfl, hEv⟩
  | idx, sym, (dst, s, bv) :: rest, symOut, env, _, _, _, _, hApp, hEv => by
    unfold applyPreLitsSym at hApp
    by_cases hC : paramIds.contains dst = true
    · rw [hC] at hApp; simp at hApp
    · have hCF : paramIds.contains dst = false := Bool.eq_false_of_ne_true hC
      simp only [hCF, Bool.false_eq_true, ↓reduceIte] at hApp
      cases hEv with
      | letLit hk =>
        have hne : x ≠ dst := by
          intro hEq; subst hEq; rw [hx] at hCF; cases hCF
        obtain ⟨envPre, hLk, hkOut⟩ := applyPreLits_preserves_var hx (idx + 1) _ rest symOut hApp hk
        exact ⟨envPre, hLk.trans (lookup_ne hne), hkOut⟩

private theorem countdown_entry_iv {prog : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {cert : CountdownRedCert} {initVals : List Val} {capEnv : VarEnv} {jps : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop}
    (hValid : validCert nv0 nj0 cert = true)
    (hInitLen : initVals.length = cert.params.length)
    (hEv : OmniEval prog (bindParamsTotal cert.params initVals capEnv) jps h (rebuildLoopBody cert) Q) :
    ∃ iv0 : BitVec 64, initVals[cert.ivSlot]? = some (.word .i64 iv0) := by
  unfold validCert at hValid; dsimp only at hValid
  split at hValid; · cases hValid
  split at hValid
  · cases hValid
  rename_i hPInfo
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hPInfo
  rcases hPInfo with ⟨⟨⟨⟨hND, _⟩, hIvLt⟩, _⟩, _⟩
  cases hpIv : cert.params[cert.ivSlot]? with
  | none => exact absurd hIvLt (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hpIv))
  | some pIv =>
    cases hpAcc : cert.params[cert.accSlot]? with
    | none => simp [hpIv, hpAcc] at hValid
    | some pAcc =>
      simp only [hpIv, hpAcc] at hValid
      split at hValid; · cases hValid
      cases hApp : applyPreLitsSym (cert.params.map (·.id)) 0
          (initParamSym cert.params cert.ivSlot cert.accSlot 0 cert.params) cert.preLits with
      | none => simp [hApp] at hValid
      | some symPre =>
        have hIvMem : (cert.params.map (·.id)).contains pIv.id = true :=
          List.contains_iff_mem.mpr (List.mem_map_of_mem (getElem?_mem hpIv))
        unfold rebuildLoopBody at hEv
        simp only [hpIv, hpAcc, Option.map_some, Option.getD_some] at hEv
        obtain ⟨envPre, hPreIv, hHdrEv⟩ := applyPreLits_preserves_var hIvMem 0 _ cert.preLits symPre hApp hEv
        obtain ⟨vIv0, hvIv0⟩ := getElem?_some_of_lt initVals (k := cert.ivSlot) (by omega)
        have hEntryIv : (bindParamsTotal cert.params initVals capEnv).lookup? pIv.id = some vIv0 :=
          bindParamsTotal_lookup_slot hND hInitLen hpIv hvIv0
        rw [hEntryIv] at hPreIv
        unfold rebuildHeader at hHdrEv
        cases hHdr : cert.header with
        | casesEqZero cmpV flagV zV ivLeft exitFirst =>
          rw [hHdr] at hHdrEv
          cases hHdrEv with
          | letOp hm hop _ =>
            cases ivLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
            · obtain ⟨v1, v2, _, hv2, rfl⟩ := inv_mapM2 hm
              obtain ⟨_, b, _, rfl, _⟩ := inv_eq_prim64 hop
              rw [hPreIv] at hv2; injection hv2 with hEq; rw [hEq] at hvIv0; exact ⟨b, hvIv0⟩
            · obtain ⟨v1, v2, hv1, _, rfl⟩ := inv_mapM2 hm
              obtain ⟨a, _, rfl, _, _⟩ := inv_eq_prim64 hop
              rw [hPreIv] at hv1; injection hv1 with hEq; rw [hEq] at hvIv0; exact ⟨a, hvIv0⟩
        | guardEqZero zV ivLeft =>
          rw [hHdr] at hHdrEv
          cases hHdrEv with
          | guardTrue hg _ | guardFalse hg _ =>
            obtain ⟨va, vb, hva, hvb, _⟩ := inv_guard_wordEq64 hg
            cases ivLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
            · rw [hPreIv] at hvb; injection hvb with hEq; rw [hEq] at hvIv0; exact ⟨vb, hvIv0⟩
            · rw [hPreIv] at hva; injection hva with hEq; rw [hEq] at hvIv0; exact ⟨va, hvIv0⟩
        | guardNonZero =>
          rw [hHdr] at hHdrEv
          cases hHdrEv with
          | guardTrue hg _ | guardFalse hg _ =>
            obtain ⟨va, hva, _⟩ := inv_guard_nonZero64 hg
            rw [hPreIv] at hva; injection hva with hEq; rw [hEq] at hvIv0; exact ⟨va, hvIv0⟩

private theorem applyPreLitsSym_step {prog : ProgEnv} {cert : CountdownRedCert}
    {initVals : List Val} {curIv : BitVec 64} {h : Heap} {k : Code} {Q : Val → Heap → Prop}
    {jps : JPEnv} :
    ∀ (pre : List (VarId × ScalarTy × BitVec 64)) (curVals : List Val) (sym symPre : SymEnv)
      (env : VarEnv) (restNodes : List DagNode),
      applyPreLitsSym (cert.params.map (·.id)) curVals.length sym pre = some symPre →
      SymEnvInv cert initVals curIv curVals sym env →
      (∀ idx < curVals.length,
        DagNodeValidAt cert initVals curIv h
          (curVals.map (fun _ => DagNode.lit .i64 0#64) ++ restNodes) curVals idx → True) →
      (∀ p ∈ cert.params, env.lookup? p.id = (bindParamsTotal cert.params (mkEntryVals initVals cert.ivSlot cert.accSlot curIv (env.lookup? ((cert.params[cert.accSlot]?).map (·.id) |>.getD 0) |>.getD .unit)) env).lookup? p.id ∨ True) →
      OmniEval prog env jps h (wrapPreLits pre k) Q →
      ∃ preVals envPre,
        preVals.length = pre.length ∧
        SymEnvInv cert initVals curIv (curVals ++ preVals) symPre envPre ∧
        (∀ p ∈ cert.params, envPre.lookup? p.id = env.lookup? p.id) ∧
        (∀ j < pre.length,
          match pre[j]? with
          | some (_, s, bv) => preVals[j]? = some (evalLit (.word s bv))
          | none => True) ∧
        OmniEval prog envPre jps h k Q
  | [], curVals, _, symPre, env, _, hApp, hSym, _, _, hEv => by
    simp only [applyPreLitsSym, Option.some.injEq] at hApp; subst hApp
    refine ⟨[], env, rfl, ?_, fun _ _ => rfl, fun _ hj => by simp at hj, hEv⟩
    simpa only [List.append_nil] using hSym
  | (dst, s, bv) :: rest, curVals, sym, symPre, env, restNodes, hApp, hSym, hD, hP, hEv => by
    unfold applyPreLitsSym at hApp
    by_cases hC : (cert.params.map (·.id)).contains dst = true
    · rw [hC] at hApp; simp at hApp
    · have hCF : (cert.params.map (·.id)).contains dst = false := Bool.eq_false_of_ne_true hC
      rw [hCF] at hApp; simp only [Bool.false_eq_true, ↓reduceIte] at hApp
      cases hEv with
      | letLit hk =>
        let vNew := evalLit (.word s bv)
        let curVals1 := curVals ++ [vNew]
        have hLen1 : curVals1.length = curVals.length + 1 := by simp [curVals1]
        rw [← hLen1] at hApp
        have hSym1 : SymEnvInv cert initVals curIv curVals1 (bindSym sym dst (.node curVals.length)) (env.bind dst vNew) := by
          intro x r hLk
          rw [lookupSym_bind] at hLk
          by_cases hx : x = dst
          · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
            refine ⟨by simp [checkDagRefBound, curVals1], vNew, ?_, lookup_self env x vNew⟩
            simp [evalDagRef, curVals1]
          · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hLk
            obtain ⟨hB, v, hEvR, hEnvX⟩ := hSym x r hLk
            refine ⟨checkDagRefBound_mono (by simp [curVals1]) hB, v, ?_, ?_⟩
            · rw [evalDagRef_append_left (extra := [vNew]) hB]; exact hEvR
            · rw [lookup_ne hx]; exact hEnvX
        obtain ⟨restVals, envPre, hRLen, hSymOut, hPPres, hPreJ, hkOut⟩ :=
          applyPreLitsSym_step rest curVals1 _ symPre (env.bind dst vNew) restNodes hApp hSym1
            (fun _ _ _ => trivial) (fun _ _ => Or.inr trivial) hk
        refine ⟨vNew :: restVals, envPre, congrArg Nat.succ hRLen, ?_, ?_, ?_, hkOut⟩
        · simpa [curVals1, List.append_assoc] using hSymOut
        · intro p hp
          have hne : p.id ≠ dst := by
            intro hEq
            have hT : (cert.params.map (·.id)).contains dst = true :=
              List.contains_iff_mem.mpr (hEq ▸ List.mem_map_of_mem hp)
            rw [hT] at hCF; cases hCF
          rw [hPPres p hp, lookup_ne hne]
        · intro j hj
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.length_cons] at hj
            exact hPreJ j' (by omega)

private theorem mapM_lookupSym_eval {cert : CountdownRedCert} {initVals : List Val}
    {curIv : BitVec 64} {curVals : List Val} {sym : SymEnv} {env : VarEnv}
    (hSym : SymEnvInv cert initVals curIv curVals sym env) :
    ∀ {rawArgs : List VarId} {refs : List DagRef} {argVals : List Val},
      rawArgs.mapM (lookupSym? sym) = some refs →
      rawArgs.mapM env.lookup? = some argVals →
      refs.mapM (evalDagRef initVals curIv curVals) = some argVals
  | [], refs, argVals, hR, hV => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hR hV
    subst hR hV; rfl
  | a :: rest, refs, argVals, hR, hV => by
    obtain ⟨r0, rs, hr0, hrs, rfl⟩ := mapM_cons_some_gen hR
    obtain ⟨v0, vs, hv0, hvs, rfl⟩ := mapM_cons_some hV
    obtain ⟨_, v0', hEv0, hEnv0⟩ := hSym a r0 hr0
    rw [hEnv0] at hv0; injection hv0 with hvEq; subst hvEq
    have hTail := mapM_lookupSym_eval hSym hrs hvs
    simp [List.mapM_cons, hEv0, hTail]

private theorem validateCertSteps_step {prog : ProgEnv} {cert : CountdownRedCert}
    {initVals : List Val} {curIv : BitVec 64} {h : Heap} {k : Code} {Q : Val → Heap → Prop}
    {jps : JPEnv} (hInitLen : initVals.length = cert.params.length) :
    ∀ (steps : List CertStep) (curVals : List Val) (sym symEnd : SymEnv) (env : VarEnv),
      validateCertSteps (cert.params.map (·.id)) cert.params.length cert.ivSlot cert.accSlot
        curVals.length sym steps = some symEnd →
      SymEnvInv cert initVals curIv curVals sym env →
      OmniEval prog env jps h (rebuildSteps steps k) Q →
      ∃ stepVals envEnd,
        stepVals.length = steps.length ∧
        SymEnvInv cert initVals curIv (curVals ++ stepVals) symEnd envEnd ∧
        (∀ p ∈ cert.params, envEnd.lookup? p.id = env.lookup? p.id) ∧
        (∀ j < steps.length,
          match steps[j]? with
          | none => True
          | some st =>
            match st.node with
            | .lit s bv => stepVals[j]? = some (evalLit (.word s bv))
            | .op _ prim refs =>
              (∀ r ∈ refs, checkDagRefBound initVals.length (curVals.length + j) cert.ivSlot cert.accSlot r = true) ∧
              ∃ argVals vOut,
                refs.mapM (evalDagRef initVals curIv (curVals ++ stepVals)) = some argVals ∧
                evalPrimOp prim argVals h = some vOut ∧
                stepVals[j]? = some vOut) ∧
        OmniEval prog envEnd jps h k Q
  | [], curVals, _, symEnd, env, hVal, hSym, hEv => by
    simp only [validateCertSteps, Option.some.injEq] at hVal; subst hVal
    refine ⟨[], env, rfl, ?_, fun _ _ => rfl, fun _ hj => by simp at hj, hEv⟩
    simpa only [List.append_nil] using hSym
  | st :: rest, curVals, sym, symEnd, env, hVal, hSym, hEv => by
    unfold validateCertSteps at hVal
    by_cases hC : (cert.params.map (·.id)).contains st.dst = true
    · rw [hC] at hVal; simp at hVal
    · have hCF : (cert.params.map (·.id)).contains st.dst = false := Bool.eq_false_of_ne_true hC
      rw [hCF] at hVal; simp only [Bool.false_eq_true, ↓reduceIte] at hVal
      have hParamNe : ∀ p ∈ cert.params, p.id ≠ st.dst := by
        intro p hp hEq
        have hT : (cert.params.map (·.id)).contains st.dst = true :=
          List.contains_iff_mem.mpr (hEq ▸ List.mem_map_of_mem hp)
        rw [hT] at hCF; cases hCF
      unfold rebuildSteps at hEv
      cases hNd : st.node with
      | lit s bv =>
        rw [hNd] at hVal hEv; dsimp only at hVal hEv
        cases hEmp : st.rawArgs.isEmpty
        · simp [hEmp] at hVal
        simp only [hEmp, ↓reduceIte] at hVal
        cases hEv with
        | letLit hk =>
          let vNew := evalLit (.word s bv)
          let curVals1 := curVals ++ [vNew]
          have hLen1 : curVals1.length = curVals.length + 1 := by simp [curVals1]
          rw [← hLen1] at hVal
          have hSym1 : SymEnvInv cert initVals curIv curVals1
              (bindSym sym st.dst (.node curVals.length)) (env.bind st.dst vNew) := by
            intro x r hLk
            rw [lookupSym_bind] at hLk
            by_cases hx : x = st.dst
            · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
              refine ⟨by simp [checkDagRefBound, curVals1], vNew, ?_, lookup_self ..⟩
              simp [evalDagRef, curVals1]
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hLk
              obtain ⟨hB, v, hEvR, hEnvX⟩ := hSym x r hLk
              refine ⟨checkDagRefBound_mono (by simp [curVals1]) hB, v, ?_, ?_⟩
              · rw [evalDagRef_append_left (extra := [vNew]) hB]; exact hEvR
              · rw [lookup_ne hx]; exact hEnvX
          obtain ⟨restVals, envEnd, hRLen, hSymEnd, hPPres, hStepJ, hkOut⟩ :=
            validateCertSteps_step hInitLen rest curVals1 _ symEnd (env.bind st.dst vNew) hVal hSym1 hk
          refine ⟨vNew :: restVals, envEnd, congrArg Nat.succ hRLen, ?_, ?_, ?_, hkOut⟩
          · simpa [curVals1, List.append_assoc] using hSymEnd
          · intro p hp; rw [hPPres p hp, lookup_ne (hParamNe p hp)]
          · intro j hj
            cases j with
            | zero => simp [hNd, vNew]
            | succ j' =>
              have hJ := hStepJ j' (by simp only [List.length_cons] at hj; omega)
              simpa [curVals1, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 j'] using hJ
      | op sOut prim refs =>
        rw [hNd] at hVal hEv; dsimp only at hVal hEv
        cases hOkB : (isPureScalarPrim prim &&
                      refs.all (checkDagRefBound cert.params.length curVals.length cert.ivSlot cert.accSlot) &&
                      (st.rawArgs.mapM (lookupSym? sym) == some refs))
        · simp [hOkB] at hVal
        rw [hOkB] at hVal; simp only [↓reduceIte] at hVal
        rcases Bool.and_eq_true_iff.mp hOkB with ⟨hOk12, hRawSymB⟩
        rcases Bool.and_eq_true_iff.mp hOk12 with ⟨_, hRefsBB⟩
        have hRefsB := List.all_eq_true.mp hRefsBB
        have hRawSym := beq_iff_eq.mp hRawSymB
        have hRefsB' : ∀ r ∈ refs, checkDagRefBound initVals.length curVals.length cert.ivSlot cert.accSlot r = true := by
          rw [hInitLen]; exact hRefsB
        cases hEv with
        | @letOp _ _ _ _ _ _ _ argVals vOut _ _ hm hop hk =>
          have hRefsEval0 : refs.mapM (evalDagRef initVals curIv curVals) = some argVals :=
            mapM_lookupSym_eval hSym hRawSym hm
          let curVals1 := curVals ++ [vOut]
          have hLen1 : curVals1.length = curVals.length + 1 := by simp [curVals1]
          rw [← hLen1] at hVal
          have hSym1 : SymEnvInv cert initVals curIv curVals1
              (bindSym sym st.dst (.node curVals.length)) (env.bind st.dst vOut) := by
            intro x r hLk
            rw [lookupSym_bind] at hLk
            by_cases hx : x = st.dst
            · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
              refine ⟨by simp [checkDagRefBound, curVals1], vOut, ?_, lookup_self ..⟩
              simp [evalDagRef, curVals1]
            · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at hLk
              obtain ⟨hB, v, hEvR, hEnvX⟩ := hSym x r hLk
              refine ⟨checkDagRefBound_mono (by simp [curVals1]) hB, v, ?_, ?_⟩
              · rw [evalDagRef_append_left (extra := [vOut]) hB]; exact hEvR
              · rw [lookup_ne hx]; exact hEnvX
          obtain ⟨restVals, envEnd, hRLen, hSymEnd, hPPres, hStepJ, hkOut⟩ :=
            validateCertSteps_step hInitLen rest curVals1 _ symEnd (env.bind st.dst vOut) hVal hSym1 hk
          refine ⟨vOut :: restVals, envEnd, congrArg Nat.succ hRLen, ?_, ?_, ?_, hkOut⟩
          · simpa [curVals1, List.append_assoc] using hSymEnd
          · intro p hp; rw [hPPres p hp, lookup_ne (hParamNe p hp)]
          · intro j hj
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, hNd, Nat.add_zero]
              refine ⟨hRefsB', argVals, vOut, ?_, hop, rfl⟩
              rw [mapM_evalDagRef_append_left (extra := vOut :: restVals) hRefsB']
              exact hRefsEval0
            | succ j' =>
              have hJ := hStepJ j' (by simp only [List.length_cons] at hj; omega)
              simpa [curVals1, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 j'] using hJ

private def LaneStepRel (op : RedOp64) (flg eff : BitVec 64) (accIn accOut : Val) : Prop :=
  (flg = 0#64 ∧ eff = op.idBits ∧ accOut = accIn) ∨
  (flg = 1#64 ∧ ∃ prevBv : BitVec 64,
    accIn = .word .i64 prevBv ∧ accOut = .word .i64 (op.eval prevBv eff))

private structure CountdownStepWitness (prog : ProgEnv) (cert : CountdownRedCert)
    (initVals : List Val) (capEnv : VarEnv) (capJps : JPEnv) (h : Heap)
    (Q : Val → Heap → Prop) (curIv : BitVec 64) (accIn : Val) where
  nodeVals : List Val
  effBv    : BitVec 64
  flgBv    : BitVec 64
  accOut   : Val
  hLen     : nodeVals.length = (allDagNodes cert).length
  hNodes   : ∀ idx < (allDagNodes cert).length,
               DagNodeValidAt cert initVals curIv h (allDagNodes cert) nodeVals idx
  hFlg01   : flgBv = 0#64 ∨ flgBv = 1#64
  hTermBnd : checkDagRefBound initVals.length (allDagNodes cert).length cert.ivSlot cert.accSlot cert.termRef = true
  hEff     : match cert.flagIdx? with
             | none =>
               flgBv = 1#64 ∧
               evalDagRef initVals curIv nodeVals cert.termRef = some (.word .i64 effBv)
             | some fIdx =>
               fIdx < (allDagNodes cert).length ∧
               nodeVals[fIdx]? = some (.word .i8 flgBv) ∧
               ∃ rawBv : BitVec 64,
                 evalDagRef initVals curIv nodeVals cert.termRef = some (.word .i64 rawBv) ∧
                 effBv = (if flgBv != 0#64 then rawBv else cert.redOp.idBits)
  hRel     : LaneStepRel cert.redOp flgBv effBv accIn accOut
  hNext    : OmniEval prog
               (bindParamsTotal cert.params
                 (mkEntryVals initVals cert.ivSlot cert.accSlot (curIv - 1#64) accOut) capEnv)
               (JPEntry.mk cert.jId cert.params capEnv capJps (rebuildLoopBody cert) ::
                 capJps.filter (·.id != cert.jId))
               h (rebuildLoopBody cert) Q

private theorem opt_dagNode_beq_lit {o : Option DagNode} {s : ScalarTy} {bv : BitVec 64}
    (h : (o == some (.lit s bv)) = true) : o = some (.lit s bv) := by
  rcases o with _ | ⟨s', bv'⟩ | ⟨_, _, _⟩
  · cases h
  · change (s' == s && bv' == bv) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hs, hbv⟩
    rw [beq_iff_eq.mp hs, beq_iff_eq.mp hbv]
  · cases h

private theorem opt_dagNode_beq_ivSub {o : Option DagNode} {oneIdx : Nat}
    (h : (o == some (.op .i64 (.sub .i64) [.curIv, .node oneIdx])) = true) :
    o = some (.op .i64 (.sub .i64) [.curIv, .node oneIdx]) := by
  rcases o with _ | _ | ⟨s', prim', refs'⟩
  · cases h
  · cases h
  · cases s' <;> try (cases h; done)
    cases prim' <;> try (cases h; done)
    rename_i sp; cases sp <;> try (cases h; done)
    change (refs' == [.curIv, .node oneIdx]) = true at h
    rw [beq_iff_eq.mp h]

private theorem countdown_one_step_peel {prog : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {cert : CountdownRedCert} {initVals : List Val} {capEnv : VarEnv} {capJps : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop} {curIv : BitVec 64} {accIn : Val}
    (hValid : validCert nv0 nj0 cert = true)
    (hInitLen : initVals.length = cert.params.length)
    (hIvNe : curIv ≠ 0#64)
    (hEv : OmniEval prog
      (bindParamsTotal cert.params (mkEntryVals initVals cert.ivSlot cert.accSlot curIv accIn) capEnv)
      (JPEntry.mk cert.jId cert.params capEnv capJps (rebuildLoopBody cert) ::
        capJps.filter (·.id != cert.jId))
      h (rebuildLoopBody cert) Q) :
    Nonempty (CountdownStepWitness prog cert initVals capEnv capJps h Q curIv accIn) := by
  let jps1 := JPEntry.mk cert.jId cert.params capEnv capJps (rebuildLoopBody cert) ::
    capJps.filter (·.id != cert.jId)
  let entryVals := mkEntryVals initVals cert.ivSlot cert.accSlot curIv accIn
  let entryEnv := bindParamsTotal cert.params entryVals capEnv
  have hEVLen : entryVals.length = cert.params.length := by
    dsimp [entryVals]; rw [mkEntryVals_length, hInitLen]
  unfold validCert at hValid; dsimp only at hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  rename_i hPInfo
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hPInfo
  rcases hPInfo with ⟨⟨⟨⟨hND, _⟩, hIvLt⟩, hAccLt⟩, hSlotNe⟩
  cases hpIv : cert.params[cert.ivSlot]? with
  | none => exact absurd hIvLt (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hpIv))
  | some pIv =>
    cases hpAcc : cert.params[cert.accSlot]? with
    | none => exact absurd hAccLt (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hpAcc))
    | some pAcc =>
      simp only [hpIv, hpAcc] at hValid
      split at hValid; · cases hValid
      have hEntryIv : entryEnv.lookup? pIv.id = some (.word .i64 curIv) := by
        apply bindParamsTotal_lookup_slot hND hEVLen hpIv
        rw [mkEntryVals_getElem? initVals cert.ivSlot cert.accSlot curIv accIn (by omega)]
        simp
      have hEntryAcc : entryEnv.lookup? pAcc.id = some accIn := by
        apply bindParamsTotal_lookup_slot hND hEVLen hpAcc
        rw [mkEntryVals_getElem? initVals cert.ivSlot cert.accSlot curIv accIn (by omega)]
        simp [beq_eq_false_iff_ne.mpr (Ne.symm hSlotNe)]
      have hEntryInv : ∀ k p, k ≠ cert.ivSlot → k ≠ cert.accSlot → cert.params[k]? = some p →
          entryEnv.lookup? p.id = initVals[k]? := by
        intro k p hkIv hkAcc hpk
        have hkLt : k < initVals.length := by have := lt_of_getElem?_some hpk; omega
        obtain ⟨vk, hvk⟩ := getElem?_some_of_lt initVals hkLt
        rw [hvk]
        apply bindParamsTotal_lookup_slot hND hEVLen hpk
        rw [mkEntryVals_getElem? initVals cert.ivSlot cert.accSlot curIv accIn hkLt]
        simp [beq_eq_false_iff_ne.mpr hkIv, beq_eq_false_iff_ne.mpr hkAcc, hvk]
      have hSym0 : SymEnvInv cert initVals curIv []
          (initParamSym cert.params cert.ivSlot cert.accSlot 0 cert.params) entryEnv := by
        intro x r hLk
        obtain ⟨j, p, hpj, rfl, hCases⟩ := lookupSym_initParamSym cert.params cert.ivSlot cert.accSlot 0 cert.params x r hLk
        simp only [Nat.zero_add] at hCases
        rcases hCases with ⟨rfl, rfl⟩ | ⟨hneIv, hneAcc, rfl⟩
        · rw [hpIv] at hpj; injection hpj with hEq; subst hEq
          exact ⟨rfl, .word .i64 curIv, rfl, hEntryIv⟩
        · have hjLt : j < initVals.length := by have := lt_of_getElem?_some hpj; omega
          obtain ⟨vj, hvj⟩ := getElem?_some_of_lt initVals hjLt
          refine ⟨?_, vj, hvj, ?_⟩
          · simp [checkDagRefBound, hjLt, bne_iff_ne.mpr hneIv, bne_iff_ne.mpr hneAcc]
          · rw [hEntryInv j p hneIv hneAcc hpj]; exact hvj
      cases hApp : applyPreLitsSym (cert.params.map (·.id)) 0
          (initParamSym cert.params cert.ivSlot cert.accSlot 0 cert.params) cert.preLits with
      | none => simp [hApp] at hValid
      | some symPre =>
        rw [hApp] at hValid; dsimp only at hValid
        change OmniEval prog entryEnv jps1 h (rebuildLoopBody cert) Q at hEv
        unfold rebuildLoopBody at hEv
        simp only [hpIv, hpAcc, Option.map_some, Option.getD_some] at hEv
        obtain ⟨preVals, envPre, hPreLen, hSymPre, hPPresPre, hPreNodes, hHdrEv⟩ :=
          applyPreLitsSym_step cert.preLits [] _ symPre entryEnv [] hApp hSym0
            (fun _ hj => by simp at hj) (fun _ _ => Or.inr trivial) hEv
        simp only [List.nil_append] at hSymPre
        let stepCode := rebuildSteps cert.steps (rebuildTail cert pAcc.id)
        -- Pass through the non-exiting branch of `rebuildHeader`
        have hPreIv : envPre.lookup? pIv.id = some (.word .i64 curIv) := by
          rw [hPPresPre pIv (getElem?_mem hpIv)]; exact hEntryIv
        have hZeroPreLk : ∀ zVar,
            (match lookupSym? symPre zVar with
             | some (.node zIdx) =>
               decide (zIdx < cert.preLits.length) &&
               ((allDagNodes cert)[zIdx]? == some (.lit .i64 0#64))
             | _ => false) = true →
            envPre.lookup? zVar = some (.word .i64 0#64) := by
          intro zVar hZ
          cases hLz : lookupSym? symPre zVar with
          | none => simp [hLz] at hZ
          | some rz =>
            rw [hLz] at hZ
            cases rz with
            | curIv | invParam _ => simp at hZ
            | node zIdx =>
              rcases Bool.and_eq_true_iff.mp hZ with ⟨hzLtB, hzNdB⟩
              have hzLt : zIdx < cert.preLits.length := of_decide_eq_true hzLtB
              have hzNd := opt_dagNode_beq_lit hzNdB
              unfold allDagNodes at hzNd
              rw [List.getElem?_append_left (by simpa using hzLt), List.getElem?_map] at hzNd
              obtain ⟨⟨zd, zs, zbv⟩, hzPre⟩ := getElem?_some_of_lt cert.preLits hzLt
              rw [hzPre] at hzNd; dsimp only [Option.map] at hzNd
              injection hzNd with hzNd'; injection hzNd' with hzs hzbv; subst hzs hzbv
              obtain ⟨_, vZ, hEvZ, hEnvZ⟩ := hSymPre zVar (.node zIdx) hLz
              have hPV := hPreNodes zIdx hzLt
              rw [hzPre] at hPV
              simp only [evalDagRef] at hEvZ
              rw [hPV] at hEvZ; injection hEvZ with hEq; rw [← hEq] at hEnvZ
              simpa [evalLit] using hEnvZ
        split at hValid
        · cases hValid
        rename_i symEnd0 hBindVS
        have hAfterVS := hValid
        simp only [bind] at hBindVS
        obtain ⟨symHdr, hSymHdrEq, hVS0⟩ := Option.bind_eq_some_iff.mp hBindVS
        obtain ⟨envHdr, hSymHdr, hPPresHdr, hStepsEv⟩ :
            ∃ envHdr,
              SymEnvInv cert initVals curIv preVals symHdr envHdr ∧
              (∀ p ∈ cert.params, envHdr.lookup? p.id = entryEnv.lookup? p.id) ∧
              OmniEval prog envHdr jps1 h stepCode Q := by
          have hSH := hSymHdrEq
          unfold rebuildHeader at hHdrEv
          cases hHdr : cert.header with
          | guardNonZero =>
            rw [hHdr] at hHdrEv hSH; dsimp only at hSH
            injection hSH with hEq; subst hEq
            cases hHdrEv with
            | guardFalse hg _ =>
              obtain ⟨va, hva, hRes⟩ := inv_guard_nonZero64 hg
              rw [hPreIv] at hva
              have hBv := some_word_inj hva; subst hBv
              exact absurd (bne_eq_false_iff_eq.mp hRes.symm) hIvNe
            | guardTrue _ hSt =>
              exact ⟨envPre, hSymPre, hPPresPre, hSt⟩
          | guardEqZero zVar ivLeft =>
            rw [hHdr] at hHdrEv hSH; dsimp only at hSH
            obtain ⟨hZOk, hEq⟩ := ite_some_eq_some hSH; subst hEq
            have hzLk := hZeroPreLk zVar hZOk
            cases hHdrEv with
            | guardTrue hg _ =>
              obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
              cases ivLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
              · rw [hzLk] at hva; rw [hPreIv] at hvb
                have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                exact absurd (beq_iff_eq.mp hRes.symm).symm hIvNe
              · rw [hPreIv] at hva; rw [hzLk] at hvb
                have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                exact absurd (beq_iff_eq.mp hRes.symm) hIvNe
            | guardFalse _ hSt =>
              exact ⟨envPre, hSymPre, hPPresPre, hSt⟩
          | casesEqZero cmpVar flagVar zVar ivLeft exitFirst =>
            rw [hHdr] at hHdrEv hSH; dsimp only at hSH
            obtain ⟨hCOk, hEq⟩ := ite_some_eq_some hSH; subst hEq
            rcases Bool.and_eq_true_iff.mp hCOk with ⟨hCOk123, hZOk⟩
            rcases Bool.and_eq_true_iff.mp hCOk123 with ⟨hCOk12, _⟩
            rcases Bool.and_eq_true_iff.mp hCOk12 with ⟨hCmpNCB, hFlgNCB⟩
            have hCmpNC : (cert.params.map (·.id)).contains cmpVar = false :=
              Bool.eq_false_of_ne_true (fun ht => by rw [ht] at hCmpNCB; cases hCmpNCB)
            have hFlgNC : (cert.params.map (·.id)).contains flagVar = false :=
              Bool.eq_false_of_ne_true (fun ht => by rw [ht] at hFlgNCB; cases hFlgNCB)
            have hzLk := hZeroPreLk zVar hZOk
            cases hHdrEv with
            | @letOp _ _ _ _ _ _ _ _ vCmp _ _ hm1 hop1 hk1 =>
              have hvCmp : vCmp = .word .i1 0#64 := by
                cases ivLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                  obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim64 hop1
                  rw [hzLk] at hv1; rw [hPreIv] at hv2
                  have e1 := some_word_inj hv1; have e2 := some_word_inj hv2; subst e1 e2
                  simp [beq_eq_false_iff_ne.mpr (Ne.symm hIvNe)]
                · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                  obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim64 hop1
                  rw [hPreIv] at hv1; rw [hzLk] at hv2
                  have e1 := some_word_inj hv1; have e2 := some_word_inj hv2; subst e1 e2
                  simp [beq_eq_false_iff_ne.mpr hIvNe]
              rw [hvCmp] at hk1
              cases hk1 with
              | letOp hm2 hop2 hk2 =>
                obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm2
                rw [lookup_self] at hvc; injection hvc with hvc'; subst hvc'
                obtain ⟨a, ha1, rfl, _⟩ := inv_zext_i1_i8 hop2
                have ha0 := word_val_inj ha1; subst ha0
                have hcl0 : ScalarTy.i1.clamp 0#64 = 0#64 := by decide
                rw [hcl0] at hk2
                cases hk2 with
                | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                  rw [lookup_self] at hsc; injection hsc with hsc'; subst hsc'
                  let envHdr := (envPre.bind cmpVar (.word .i1 0#64)).bind flagVar (.word .i8 0#64)
                  have hmcEq : env' = envHdr ∧ branch = stepCode := by
                    have hcl8_0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                    have hcl8_1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                    have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
                    have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
                    cases exitFirst <;>
                      simp [matchCases, Lit.normalized, evalLit, hcl8_0, hcl8_1, he00, he10] at hmc <;>
                      exact ⟨hmc.1.symm, hmc.2.symm⟩
                  rcases hmcEq with ⟨rfl, rfl⟩
                  refine ⟨envHdr, ?_, ?_, hbr⟩
                  · intro x r hLk
                    rw [lookupSym_erase, lookupSym_erase] at hLk
                    by_cases hxf : x = flagVar
                    · simp [hxf] at hLk
                    by_cases hxc : x = cmpVar
                    · simp [hxc] at hLk
                    simp only [beq_eq_false_iff_ne.mpr hxf, beq_eq_false_iff_ne.mpr hxc,
                      Bool.false_eq_true, ↓reduceIte] at hLk
                    obtain ⟨hB, v, hEvR, hEnvX⟩ := hSymPre x r hLk
                    refine ⟨hB, v, hEvR, ?_⟩
                    dsimp [envHdr]; rw [lookup_ne hxf, lookup_ne hxc]; exact hEnvX
                  · intro p hp
                    have hneF : p.id ≠ flagVar := by
                      intro hEq
                      have hT : (cert.params.map (·.id)).contains flagVar = true :=
                        List.contains_iff_mem.mpr (hEq ▸ List.mem_map_of_mem hp)
                      rw [hT] at hFlgNC; cases hFlgNC
                    have hneC : p.id ≠ cmpVar := by
                      intro hEq
                      have hT : (cert.params.map (·.id)).contains cmpVar = true :=
                        List.contains_iff_mem.mpr (hEq ▸ List.mem_map_of_mem hp)
                      rw [hT] at hCmpNC; cases hCmpNC
                    dsimp [envHdr]; rw [lookup_ne hneF, lookup_ne hneC]; exact hPPresPre p hp
        rw [← hPreLen] at hVS0
        cases hVS : validateCertSteps (cert.params.map (·.id)) cert.params.length cert.ivSlot cert.accSlot
            preVals.length symHdr cert.steps with
        | none => rw [hVS0] at hVS; cases hVS
        | some symEnd =>
          have _ : symEnd0 = symEnd := Option.some.inj (hVS0.symm.trans hVS)
          subst symEnd0
          obtain ⟨hSubOk, hTailValid⟩ := unpack_if_not_false hAfterVS
          obtain ⟨stepVals, envEnd, hStepLen, hSymEnd, hPPresSteps, hStepsValid, hTailEv⟩ :=
            validateCertSteps_step hInitLen cert.steps preVals symHdr symEnd envHdr hVS hSymHdr hStepsEv
          let nodeVals := preVals ++ stepVals
          let nodes := allDagNodes cert
          have hNVLen : nodeVals.length = nodes.length := by
            simp [nodeVals, nodes, allDagNodes, hPreLen, hStepLen]
          have hNodesValid : ∀ idx < nodes.length, DagNodeValidAt cert initVals curIv h nodes nodeVals idx := by
            intro idx hIdxLt
            unfold DagNodeValidAt
            by_cases hLtPre : idx < cert.preLits.length
            · have hLtPV : idx < preVals.length := by omega
              obtain ⟨⟨d, s, bv⟩, hPIdx⟩ := getElem?_some_of_lt cert.preLits hLtPre
              have hNIdx : nodes[idx]? = some (.lit s bv) := by
                dsimp [nodes, allDagNodes]
                rw [List.getElem?_append_left (by simpa using hLtPre), List.getElem?_map, hPIdx]; rfl
              rw [hNIdx]
              dsimp [nodeVals]
              rw [List.getElem?_append_left hLtPV]
              have hPV := hPreNodes idx hLtPre
              rw [hPIdx] at hPV; exact hPV
            · have hGe : cert.preLits.length ≤ idx := Nat.le_of_not_lt hLtPre
              let j := idx - cert.preLits.length
              have hjLt : j < cert.steps.length := by
                dsimp [nodes, allDagNodes] at hIdxLt
                simp only [List.length_append, List.length_map] at hIdxLt; omega
              obtain ⟨st, hStIdx⟩ := getElem?_some_of_lt cert.steps hjLt
              have hIdxEq : idx = preVals.length + j := by omega
              have hNIdx : nodes[idx]? = some st.node := by
                dsimp [nodes, allDagNodes]
                rw [List.getElem?_append_right (by simpa using hGe)]
                simp only [List.length_map, List.getElem?_map]
                change (cert.steps[j]?).map (·.node) = some st.node
                rw [hStIdx]; rfl
              have hNVIdx : nodeVals[idx]? = stepVals[j]? := by
                dsimp [nodeVals]; rw [hIdxEq, List.getElem?_append_right (Nat.le_add_right _ _)]
                simp
              rw [hNIdx]
              have hSJ := hStepsValid j hjLt
              rw [hStIdx] at hSJ; dsimp only at hSJ
              cases hStN : st.node with
              | lit s bv =>
                rw [hStN] at hSJ; dsimp only at hSJ ⊢; rw [hNVIdx]; exact hSJ
              | op sOut prim refs =>
                rw [hStN] at hSJ; dsimp only at hSJ ⊢
                rw [← hIdxEq] at hSJ
                obtain ⟨hRB, argVals, vOut, hMap, hOp, hSVJ⟩ := hSJ
                exact ⟨hRB, argVals, vOut, hMap, hOp, hNVIdx.trans hSVJ⟩
          -- Prove `nodeVals[cert.ivSubIdx]? = some (.word .i64 (curIv - 1#64))`
          rcases Bool.and_eq_true_iff.mp hSubOk with ⟨hSub123, hSubNdB⟩
          rcases Bool.and_eq_true_iff.mp hSub123 with ⟨hSub12, hOneNdB⟩
          rcases Bool.and_eq_true_iff.mp hSub12 with ⟨hOneLtB, hSubLtB⟩
          have hOneLt : cert.oneIdx < cert.ivSubIdx := of_decide_eq_true hOneLtB
          have hSubLt : cert.ivSubIdx < nodes.length := of_decide_eq_true hSubLtB
          have hOneNd := opt_dagNode_beq_lit hOneNdB
          have hSubNd := opt_dagNode_beq_ivSub hSubNdB
          have hOneVal : nodeVals[cert.oneIdx]? = some (.word .i64 1#64) := by
            have hV1 := hNodesValid cert.oneIdx (Nat.lt_trans hOneLt hSubLt)
            unfold DagNodeValidAt at hV1; rw [hOneNd] at hV1
            simpa [evalLit] using hV1
          have hSubVal : nodeVals[cert.ivSubIdx]? = some (.word .i64 (curIv - 1#64)) := by
            have hVS2 := hNodesValid cert.ivSubIdx hSubLt
            unfold DagNodeValidAt at hVS2; rw [hSubNd] at hVS2
            obtain ⟨_, argVals, vOut, hMap, hOp, hValS⟩ := hVS2
            obtain ⟨v1, _, hv1, hMap1, rfl⟩ := mapM_cons_some_gen hMap
            obtain ⟨v2, _, hv2, hMap0, rfl⟩ := mapM_cons_some_gen hMap1
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hMap0; subst hMap0
            dsimp only [evalDagRef] at hv1 hv2
            rw [hOneVal] at hv2
            injection hv1 with e1; injection hv2 with e2; subst e1 e2
            obtain ⟨a, b, ha, hb, rfl⟩ := inv_sub64 hOp
            cases word_val_inj ha; cases word_val_inj hb
            exact hValS
          have hEndParams : ∀ p ∈ cert.params, envEnd.lookup? p.id = entryEnv.lookup? p.id :=
            fun p hp => (hPPresSteps p hp).trans (hPPresHdr p hp)
          have hEndAcc : envEnd.lookup? pAcc.id = some accIn := by
            rw [hEndParams pAcc (getElem?_mem hpAcc)]; exact hEntryAcc
          have hjf1 : jps1.find? (·.id == cert.jId) =
              some (.mk cert.jId cert.params capEnv capJps (rebuildLoopBody cert)) := by
            simp [jps1, List.find?, JPEntry.id]
          -- Case-split tail (`uncond` vs `condCases`)
          unfold rebuildTail at hTailEv
          cases hTl : cert.tail with
          | uncond accDst termRaw ivNextRaw accLeft backArgs =>
            rw [hTl] at hTailValid hTailEv
            cases hFl : cert.flagIdx? with
            | some _ => simp [hFl] at hTailValid
            | none =>
              rw [hFl] at hTailValid
              simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hTailValid
              rcases hTailValid with ⟨⟨⟨⟨⟨hAccDstNC, hAccNeIv⟩, hIvNextSym⟩, hTermSym⟩, hTermBnd⟩, hCB⟩
              rw [← hInitLen] at hTermBnd
              obtain ⟨_, vIvNext, hEvIvNext, hEnvIvNext⟩ := hSymEnd ivNextRaw (.node cert.ivSubIdx) hIvNextSym
              dsimp only [evalDagRef] at hEvIvNext
              change nodeVals[cert.ivSubIdx]? = some vIvNext at hEvIvNext
              rw [hSubVal] at hEvIvNext; injection hEvIvNext with hIvEq; subst hIvEq
              obtain ⟨_, vTerm, hEvTerm, hEnvTerm⟩ := hSymEnd termRaw cert.termRef hTermSym
              cases hTailEv with
              | @letOp _ _ _ _ _ _ _ _ vRed _ _ hmRed hopRed hJmp =>
                obtain ⟨accBv, effBv, hAccEq, hTermEq, hvRedEq⟩ :
                    ∃ accBv effBv : BitVec 64,
                      accIn = .word .i64 accBv ∧
                      vTerm = .word .i64 effBv ∧
                      vRed = .word .i64 (cert.redOp.eval accBv effBv) := by
                  cases accLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmRed
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hmRed
                    obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_redOp64 cert.redOp hopRed
                    rw [hEnvTerm] at hv1; rw [hEndAcc] at hv2
                    injection hv1 with e1; injection hv2 with e2
                    refine ⟨b, a, e2, e1, ?_⟩
                    rw [RedOp64.eval_comm]
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hmRed
                    obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_redOp64 cert.redOp hopRed
                    rw [hEndAcc] at hv1; rw [hEnvTerm] at hv2
                    injection hv1 with e1; injection hv2 with e2
                    exact ⟨a, b, e1, e2, rfl⟩
                subst hvRedEq hTermEq
                let accOut := Val.word .i64 (cert.redOp.eval accBv effBv)
                let envRed := envEnd.bind accDst accOut
                cases hJmp with
                | jmp hjm hjf hjb hNext =>
                  rw [hjf1] at hjf
                  injection (Option.some.inj hjf) with _ ep ec ej eb; subst ep ec ej eb
                  have hBackMap : backArgs.mapM envRed.lookup? =
                      some (mkEntryVals initVals cert.ivSlot cert.accSlot (curIv - 1#64) accOut) := by
                    apply checkBackArgs_mapM_eq hInitLen hCB
                    · dsimp [envRed]; rw [lookup_ne (Ne.symm hAccNeIv)]; exact hEnvIvNext
                    · exact lookup_self envEnd accDst accOut
                    · intro k p hk1 hk2 hpk
                      dsimp [envRed]
                      rw [lookup_ne (param_ne_of_not_contains hAccDstNC hpk),
                          hEndParams p (getElem?_mem hpk)]
                      exact hEntryInv k p hk1 hk2 hpk
                  rw [hBackMap] at hjm; injection hjm with hjmEq; subst hjmEq
                  obtain ⟨_, hEnvNextEq⟩ := bindParamList_inv hjb; subst hEnvNextEq
                  refine ⟨{
                    nodeVals := nodeVals
                    effBv := effBv
                    flgBv := 1#64
                    accOut := accOut
                    hLen := hNVLen
                    hNodes := hNodesValid
                    hFlg01 := Or.inr rfl
                    hTermBnd := hTermBnd
                    hEff := by simp [hFl]; exact hEvTerm
                    hRel := Or.inr ⟨rfl, accBv, hAccEq, rfl⟩
                    hNext := hNext
                  }⟩
          | condCases flagRaw accDst termRaw ivNextRaw skipFirst accLeft backSkip backHit =>
            rw [hTl] at hTailValid hTailEv
            cases hFl : cert.flagIdx? with
            | none => simp [hFl] at hTailValid
            | some fIdx =>
              rw [hFl] at hTailValid
              simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hTailValid
              rcases hTailValid with
                ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAccDstNC, hAccNeIv⟩, ⟨hfLt, hfZext⟩⟩, hFlagSym⟩, hIvNextSym⟩, hTermSym⟩, hTermBnd⟩, hTermI64⟩, hCBSkip⟩, hCBHit⟩
              rw [← hInitLen] at hTermBnd
              obtain ⟨flgBv, hFlgVal, hFlg01⟩ :
                  ∃ flgBv : BitVec 64,
                    nodeVals[fIdx]? = some (.word .i8 flgBv) ∧
                    (flgBv = 0#64 ∨ flgBv = 1#64) := by
                cases hNf : nodes[fIdx]? with
                | none => rw [hNf] at hfZext; simp at hfZext
                | some ndf =>
                  rw [hNf] at hfZext
                  have hVF := hNodesValid fIdx hfLt
                  unfold DagNodeValidAt at hVF; rw [hNf] at hVF
                  cases ndf with
                  | lit _ _ => simp at hfZext
                  | op sOut prim refs =>
                    cases sOut <;> try (simp at hfZext; done)
                    cases prim <;> try (simp at hfZext; done)
                    rename_i sFrom sTo
                    cases sFrom <;> try (simp at hfZext; done)
                    cases sTo <;> try (simp at hfZext; done)
                    rcases refs with _ | ⟨srcR, _ | _⟩ <;> try (simp at hfZext; done)
                    obtain ⟨_, argVals, vOut, hMapF, hOpF, hNVF⟩ := hVF
                    obtain ⟨v1, _, _, hNil, rfl⟩ := mapM_cons_some_gen hMapF
                    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hNil; subst hNil
                    obtain ⟨a, _, rfl, h01⟩ := inv_zext_i1_i8 hOpF
                    exact ⟨ScalarTy.i1.clamp a, hNVF, h01⟩
              obtain ⟨_, vFlag, hEvFlag, hEnvFlag⟩ := hSymEnd flagRaw (.node fIdx) hFlagSym
              dsimp only [evalDagRef] at hEvFlag
              change nodeVals[fIdx]? = some vFlag at hEvFlag
              rw [hFlgVal] at hEvFlag; injection hEvFlag with hFlEq; subst hFlEq
              obtain ⟨_, vIvNext, hEvIvNext, hEnvIvNext⟩ := hSymEnd ivNextRaw (.node cert.ivSubIdx) hIvNextSym
              dsimp only [evalDagRef] at hEvIvNext
              change nodeVals[cert.ivSubIdx]? = some vIvNext at hEvIvNext
              rw [hSubVal] at hEvIvNext; injection hEvIvNext with hIvEq; subst hIvEq
              obtain ⟨rawBv, hRawTerm⟩ := dagNodeAlwaysI64_sound hNodesValid (nodes.length + 1) cert.termRef hTermI64
              obtain ⟨_, vTerm, hEvTerm, hEnvTerm⟩ := hSymEnd termRaw cert.termRef hTermSym
              rw [hRawTerm] at hEvTerm; injection hEvTerm with hTermEq; subst hTermEq
              cases hTailEv with
              | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                rw [hEnvFlag] at hsc; injection hsc with hsc'; subst hsc'
                rw [matchCases_lit8_01 hFlg01 skipFirst] at hmc
                injection hmc with hmcP; rcases Prod.mk.inj hmcP with ⟨rfl, rfl⟩
                rcases hFlg01 with rfl | rfl
                · simp only [beq_self_eq_true, ↓reduceIte] at hbr
                  cases hbr with
                  | jmp hjm hjf hjb hNext =>
                    rw [hjf1] at hjf
                    injection (Option.some.inj hjf) with _ ep ec ej eb; subst ep ec ej eb
                    have hBackMap : backSkip.mapM envEnd.lookup? =
                        some (mkEntryVals initVals cert.ivSlot cert.accSlot (curIv - 1#64) accIn) := by
                      apply checkBackArgs_mapM_eq hInitLen hCBSkip hEnvIvNext hEndAcc
                      intro k p hk1 hk2 hpk
                      rw [hEndParams p (getElem?_mem hpk)]
                      exact hEntryInv k p hk1 hk2 hpk
                    rw [hBackMap] at hjm; injection hjm with hjmEq; subst hjmEq
                    obtain ⟨_, hEnvNextEq⟩ := bindParamList_inv hjb; subst hEnvNextEq
                    refine ⟨{
                      nodeVals := nodeVals
                      effBv := cert.redOp.idBits
                      flgBv := 0#64
                      accOut := accIn
                      hLen := hNVLen
                      hNodes := hNodesValid
                      hFlg01 := Or.inl rfl
                      hTermBnd := hTermBnd
                      hEff := by
                        simp only [hFl]
                        exact ⟨hfLt, hFlgVal, rawBv, hRawTerm, rfl⟩
                      hRel := Or.inl ⟨rfl, rfl, rfl⟩
                      hNext := hNext
                    }⟩
                · simp only [show (1#64 == (0#64 : BitVec 64)) = false by decide,
                    Bool.false_eq_true, ↓reduceIte] at hbr
                  cases hbr with
                  | @letOp _ _ _ _ _ _ _ _ vRed _ _ hmRed hopRed hJmp =>
                    obtain ⟨accBv, hAccEq, hvRedEq⟩ :
                        ∃ accBv : BitVec 64,
                          accIn = .word .i64 accBv ∧
                          vRed = .word .i64 (cert.redOp.eval accBv rawBv) := by
                      cases accLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmRed
                      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hmRed
                        obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_redOp64 cert.redOp hopRed
                        rw [hEnvTerm] at hv1; rw [hEndAcc] at hv2
                        injection hv1 with e1; injection hv2 with e2
                        have e1' := word_val_inj e1; subst e1'
                        refine ⟨b, e2, ?_⟩
                        rw [RedOp64.eval_comm]
                      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hmRed
                        obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_redOp64 cert.redOp hopRed
                        rw [hEndAcc] at hv1; rw [hEnvTerm] at hv2
                        injection hv1 with e1; injection hv2 with e2
                        have e2' := word_val_inj e2; subst e2'
                        exact ⟨a, e1, rfl⟩
                    subst hvRedEq
                    let accOut := Val.word .i64 (cert.redOp.eval accBv rawBv)
                    let envRed := envEnd.bind accDst accOut
                    cases hJmp with
                    | jmp hjm hjf hjb hNext =>
                      rw [hjf1] at hjf
                      injection (Option.some.inj hjf) with _ ep ec ej eb; subst ep ec ej eb
                      have hBackMap : backHit.mapM envRed.lookup? =
                          some (mkEntryVals initVals cert.ivSlot cert.accSlot (curIv - 1#64) accOut) := by
                        apply checkBackArgs_mapM_eq hInitLen hCBHit
                        · dsimp [envRed]; rw [lookup_ne (Ne.symm hAccNeIv)]; exact hEnvIvNext
                        · exact lookup_self envEnd accDst accOut
                        · intro k p hk1 hk2 hpk
                          dsimp [envRed]
                          rw [lookup_ne (param_ne_of_not_contains hAccDstNC hpk),
                              hEndParams p (getElem?_mem hpk)]
                          exact hEntryInv k p hk1 hk2 hpk
                      rw [hBackMap] at hjm; injection hjm with hjmEq; subst hjmEq
                      obtain ⟨_, hEnvNextEq⟩ := bindParamList_inv hjb; subst hEnvNextEq
                      refine ⟨{
                        nodeVals := nodeVals
                        effBv := rawBv
                        flgBv := 1#64
                        accOut := accOut
                        hLen := hNVLen
                        hNodes := hNodesValid
                        hFlg01 := Or.inr rfl
                        hTermBnd := hTermBnd
                        hEff := by
                          simp only [hFl]
                          refine ⟨hfLt, hFlgVal, rawBv, hRawTerm, ?_⟩
                          simp
                        hRel := Or.inr ⟨rfl, accBv, hAccEq, rfl⟩
                        hNext := hNext
                      }⟩

/-! ### Target Lane Replay (`emitLaneDag` + `emitLaneEffective`) & 4-Lane `fastBody` Induction -/

private theorem resolveLaneRef_lookup {cert : CountdownRedCert} {nv0 laneIvVar laneBase : VarId}
    {capEnv env : VarEnv} {initVals nodeVals : List Val} {curIv : BitVec 64} {idx : Nat}
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (hBaseGe : (nv0 : Nat) ≤ laneBase)
    (hCapPres : ∀ x : VarId, (x : Nat) < nv0 → env.lookup? x = capEnv.lookup? x)
    (hIvLk : env.lookup? laneIvVar = some (.word .i64 curIv))
    (hNodeLk : ∀ j < idx, env.lookup? (laneBase + j) = nodeVals[j]?)
    {r : DagRef} (hr : checkDagRefBound initVals.length idx cert.ivSlot cert.accSlot r = true) :
    env.lookup? (resolveLaneRef cert laneIvVar laneBase r) =
      evalDagRef initVals curIv nodeVals r ∧
    (resolveLaneRef cert laneIvVar laneBase r : Nat) <
      max (laneIvVar + 1) (laneBase + idx) := by
  have hILen : initVals.length = cert.initArgs.length := mapM_length hInitMap
  cases r with
  | curIv =>
    exact ⟨hIvLk, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)⟩
  | invParam slot =>
    simp only [checkDagRefBound, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hSlotLt : slot < cert.initArgs.length := by have := hr.1.1; omega
    obtain ⟨ak, hak⟩ := getElem?_some_of_lt cert.initArgs hSlotLt
    obtain ⟨vk, hvk, hCapAk⟩ := mapM_getElem? hInitMap hak
    have hakLt : (ak : Nat) < nv0 := hInitBnd ak (getElem?_mem hak)
    dsimp only [resolveLaneRef, evalDagRef]
    rw [hak]; dsimp only [Option.getD]
    rw [hCapPres ak hakLt, hCapAk, hvk]
    exact ⟨rfl, Nat.lt_of_lt_of_le (by dsimp [VarId] at *; omega) (Nat.le_max_right _ _)⟩
  | node j =>
    simp only [checkDagRefBound, decide_eq_true_eq] at hr
    dsimp only [resolveLaneRef, evalDagRef]
    exact ⟨hNodeLk j hr, Nat.lt_of_lt_of_le (by dsimp [VarId] at *; omega) (Nat.le_max_right _ _)⟩

private theorem mapM_resolveLaneRef {cert : CountdownRedCert} {nv0 laneIvVar laneBase : VarId}
    {capEnv env : VarEnv} {initVals nodeVals : List Val} {curIv : BitVec 64} {idx : Nat}
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (hBaseGe : (nv0 : Nat) ≤ laneBase)
    (hCapPres : ∀ x : VarId, (x : Nat) < nv0 → env.lookup? x = capEnv.lookup? x)
    (hIvLk : env.lookup? laneIvVar = some (.word .i64 curIv))
    (hNodeLk : ∀ j < idx, env.lookup? (laneBase + j) = nodeVals[j]?) :
    ∀ {refs : List DagRef},
      (∀ r ∈ refs, checkDagRefBound initVals.length idx cert.ivSlot cert.accSlot r = true) →
      (refs.map (resolveLaneRef cert laneIvVar laneBase)).mapM env.lookup? =
        refs.mapM (evalDagRef initVals curIv nodeVals)
  | [], _ => rfl
  | r :: rs, hB => by
    have h0 := (resolveLaneRef_lookup hInitMap hInitBnd hBaseGe hCapPres hIvLk hNodeLk
      (hB r (List.Mem.head _))).1
    have hRest := mapM_resolveLaneRef hInitMap hInitBnd hBaseGe hCapPres hIvLk hNodeLk
      (fun r' hr' => hB r' (List.Mem.tail _ hr'))
    simp [List.map_cons, List.mapM_cons, h0, hRest]

private theorem emitLaneDag_replay {prog : ProgEnv} {cert : CountdownRedCert}
    {nv0 laneIvVar laneBase : VarId} {capEnv : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {initVals nodeVals : List Val} {curIv : BitVec 64}
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (hBaseGe : (nv0 : Nat) ≤ laneBase)
    (hIvBnd : (laneIvVar : Nat) < laneBase)
    (hNodesValid : ∀ idx < (allDagNodes cert).length,
      DagNodeValidAt cert initVals curIv h (allDagNodes cert) nodeVals idx) :
    ∀ (remNodes : List DagNode) (idx : Nat) (env : VarEnv) (k : Code),
      idx + remNodes.length = (allDagNodes cert).length →
      (∀ j < remNodes.length, (allDagNodes cert)[idx + j]? = remNodes[j]?) →
      (∀ x : VarId, (x : Nat) < nv0 → env.lookup? x = capEnv.lookup? x) →
      env.lookup? laneIvVar = some (.word .i64 curIv) →
      (∀ j < idx, env.lookup? (laneBase + j) = nodeVals[j]?) →
      (∀ envAfter : VarEnv,
        (∀ x : VarId, (x : Nat) < laneBase + idx ∨ laneBase + (allDagNodes cert).length ≤ (x : Nat) →
          envAfter.lookup? x = env.lookup? x) →
        (∀ j < (allDagNodes cert).length, envAfter.lookup? (laneBase + j) = nodeVals[j]?) →
        OmniEval prog envAfter jps h k Q) →
      OmniEval prog env jps h (emitLaneDag cert laneIvVar laneBase idx remNodes k) Q
  | [], idx, env, k, hSum, _, _, _, hNodeLk, hK => by
    simp only [List.length_nil, Nat.add_zero] at hSum
    apply hK env (fun _ _ => rfl)
    rw [← hSum]; exact hNodeLk
  | nd :: rest, idx, env, k, hSum, hAlign, hCapPres, hIvLk, hNodeLk, hK => by
    have hIdxLt : idx < (allDagNodes cert).length := by simp only [List.length_cons] at hSum; omega
    have hNdEq : (allDagNodes cert)[idx]? = some nd := by
      have h0 := hAlign 0 (by simp)
      simpa using h0
    have hV := hNodesValid idx hIdxLt
    unfold DagNodeValidAt at hV; rw [hNdEq] at hV
    unfold emitLaneDag
    cases nd with
    | lit s bv =>
      refine .letLit ?_
      let env1 := env.bind (laneBase + idx) (evalLit (.word s bv))
      refine emitLaneDag_replay hInitMap hInitBnd hBaseGe hIvBnd hNodesValid
        rest (idx + 1) env1 k
        (by simp only [List.length_cons] at hSum; omega)
        (fun j hj => by
          have h1 := hAlign (j + 1) (by simp only [List.length_cons]; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1)
        (fun x hx => by dsimp [env1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hCapPres x hx)
        (by dsimp [env1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hIvLk)
        (fun j hj => by
          dsimp [env1]
          by_cases hje : j = idx
          · subst hje; rw [lookup_self, hV]
          · rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hNodeLk j (by omega))
        (fun envAfter hPres1 hAllNodes => ?_)
      apply hK envAfter
      · intro x hx
        have hx1 : (x : Nat) < laneBase + (idx + 1) ∨ laneBase + (allDagNodes cert).length ≤ (x : Nat) := by
          rcases hx with hL | hR
          · exact Or.inl (by dsimp [VarId] at *; omega)
          · exact Or.inr hR
        rw [hPres1 x hx1]
        dsimp [env1]
        rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
      · exact hAllNodes
    | op sOut prim refs =>
      obtain ⟨hRefsB, argVals, vOut, hRefsEval, hOp, hValIdx⟩ := hV
      have hMapEnv : (refs.map (resolveLaneRef cert laneIvVar laneBase)).mapM env.lookup? =
          some argVals := by
        rw [mapM_resolveLaneRef hInitMap hInitBnd hBaseGe hCapPres hIvLk hNodeLk hRefsB]
        exact hRefsEval
      refine .letOp hMapEnv hOp ?_
      let env1 := env.bind (laneBase + idx) vOut
      refine emitLaneDag_replay hInitMap hInitBnd hBaseGe hIvBnd hNodesValid
        rest (idx + 1) env1 k
        (by simp only [List.length_cons] at hSum; omega)
        (fun j hj => by
          have h1 := hAlign (j + 1) (by simp only [List.length_cons]; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1)
        (fun x hx => by dsimp [env1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hCapPres x hx)
        (by dsimp [env1]; rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hIvLk)
        (fun j hj => by
          dsimp [env1]
          by_cases hje : j = idx
          · subst hje; rw [lookup_self, hValIdx]
          · rw [lookup_ne (by dsimp [VarId] at *; omega)]; exact hNodeLk j (by omega))
        (fun envAfter hPres1 hAllNodes => ?_)
      apply hK envAfter
      · intro x hx
        have hx1 : (x : Nat) < laneBase + (idx + 1) ∨ laneBase + (allDagNodes cert).length ≤ (x : Nat) := by
          rcases hx with hL | hR
          · exact Or.inl (by dsimp [VarId] at *; omega)
          · exact Or.inr hR
        rw [hPres1 x hx1]
        dsimp [env1]
        rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
      · exact hAllNodes

private theorem emitLane_replay {prog : ProgEnv} {cert : CountdownRedCert}
    {nv0 laneIvVar laneBase : VarId} {capEnv env : VarEnv} {capJps jpsFast : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop} {initVals : List Val}
    {curIv : BitVec 64} {accIn : Val}
    (w : CountdownStepWitness prog cert initVals capEnv capJps h Q curIv accIn)
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (hBaseGe16 : (nv0 : Nat) + 16 ≤ laneBase)
    (hIvBnd : (laneIvVar : Nat) < laneBase)
    (hCapPres : ∀ x : VarId, (x : Nat) < nv0 → env.lookup? x = capEnv.lookup? x)
    (hOne8 : env.lookup? (nv0 + 2) = some (.word .i8 1#64))
    (hId : env.lookup? (nv0 + 3) = some (.word .i64 cert.redOp.idBits))
    (hIvLk : env.lookup? laneIvVar = some (.word .i64 curIv))
    (k : VarId → VarId → Code)
    (hK : ∀ (envOut : VarEnv) (effVar flgVar : VarId),
      (∀ x : VarId, (x : Nat) < laneBase ∨ laneBase + ((allDagNodes cert).length + 2) ≤ (x : Nat) →
        envOut.lookup? x = env.lookup? x) →
      (effVar : Nat) < laneBase + ((allDagNodes cert).length + 2) →
      (flgVar : Nat) < laneBase + ((allDagNodes cert).length + 2) →
      envOut.lookup? effVar = some (.word .i64 w.effBv) →
      envOut.lookup? flgVar = some (.word .i8 w.flgBv) →
      OmniEval prog envOut jpsFast h (k effVar flgVar) Q) :
    OmniEval prog env jpsFast h
      (emitLaneDag cert laneIvVar laneBase 0 (allDagNodes cert)
        (emitLaneEffective cert laneIvVar laneBase (laneBase + (allDagNodes cert).length)
          (nv0 + 2) (nv0 + 3) k)) Q := by
  have hBaseGe : (nv0 : Nat) ≤ laneBase := by dsimp [VarId] at *; omega
  refine emitLaneDag_replay hInitMap hInitBnd hBaseGe hIvBnd w.hNodes
    (allDagNodes cert) 0 env _ (Nat.zero_add _) (fun j _ => by simp)
    hCapPres hIvLk (fun _ hj => by simp at hj) ?_
  intro envDag hPresDag hNodeLk
  have hPresLt : ∀ x : VarId, (x : Nat) < laneBase → envDag.lookup? x = env.lookup? x :=
    fun x hx => hPresDag x (Or.inl (by dsimp [VarId] at *; omega))
  have hPresOut : ∀ x : VarId, (x : Nat) < laneBase ∨ laneBase + ((allDagNodes cert).length + 2) ≤ (x : Nat) →
      envDag.lookup? x = env.lookup? x := by
    intro x hx
    apply hPresDag x
    rcases hx with hL | hR
    · exact Or.inl (by dsimp [VarId] at *; omega)
    · exact Or.inr (by dsimp [VarId] at *; omega)
  have hCapDag : ∀ x : VarId, (x : Nat) < nv0 → envDag.lookup? x = capEnv.lookup? x :=
    fun x hx => (hPresLt x (by dsimp [VarId] at *; omega)).trans (hCapPres x hx)
  have hIvDag : envDag.lookup? laneIvVar = some (.word .i64 curIv) :=
    (hPresLt laneIvVar hIvBnd).trans hIvLk
  have hTermPair := resolveLaneRef_lookup hInitMap hInitBnd hBaseGe hCapDag hIvDag hNodeLk w.hTermBnd
  unfold emitLaneEffective; dsimp only
  have hEffProp := w.hEff
  cases hFl : cert.flagIdx? with
  | none =>
    rw [hFl] at hEffProp
    rcases hEffProp with ⟨hFlg1, hTermEv⟩
    apply hK envDag (resolveLaneRef cert laneIvVar laneBase cert.termRef) (nv0 + 2) hPresOut
    · have := hTermPair.2; dsimp [VarId] at *; omega
    · dsimp [VarId] at *; omega
    · rw [hTermPair.1, hTermEv]
    · rw [hFlg1, hPresLt (nv0 + 2) (by dsimp [VarId] at *; omega)]; exact hOne8
  | some fIdx =>
    rw [hFl] at hEffProp
    rcases hEffProp with ⟨hfLt, hFlgNode, rawBv, hRawEv, hEffEq⟩
    have hFlgLk : envDag.lookup? (laneBase + fIdx) = some (.word .i8 w.flgBv) := by
      rw [hNodeLk fIdx hfLt]; exact hFlgNode
    have hRawLk : envDag.lookup? (resolveLaneRef cert laneIvVar laneBase cert.termRef) =
        some (.word .i64 rawBv) := hTermPair.1.trans hRawEv
    have hIdLk : envDag.lookup? (nv0 + 3) = some (.word .i64 cert.redOp.idBits) :=
      (hPresLt (nv0 + 3) (by dsimp [VarId] at *; omega)).trans hId
    have hSelOp : evalPrimOp (.select .i64)
        [.word .i8 w.flgBv, .word .i64 rawBv, .word .i64 cert.redOp.idBits] h =
        some (.word .i64 w.effBv) := by
      simp [evalPrimOp, clamp8_01 w.hFlg01, hEffEq]
    refine .letOp (mapM3 hFlgLk hRawLk hIdLk) hSelOp ?_
    let selVar : VarId := laneBase + (allDagNodes cert).length
    let envOut := envDag.bind selVar (.word .i64 w.effBv)
    apply hK envOut selVar (laneBase + fIdx)
    · intro x hx
      dsimp [envOut, selVar]
      rw [lookup_ne (by rcases hx with hL | hR <;> (dsimp [VarId] at *; omega))]
      exact hPresOut x hx
    · dsimp [selVar, VarId] at *; omega
    · dsimp [VarId] at *; omega
    · exact lookup_self envDag selVar (.word .i64 w.effBv)
    · dsimp [envOut, selVar]
      rw [lookup_ne (by dsimp [VarId] at *; omega)]
      exact hFlgLk

private def FastAccRel (op : RedOp64) (vInitAcc : Val)
    (hit a0 a1 a2 a3 : BitVec 64) (curAccVal : Val) : Prop :=
  (hit = 0#64 ∧ a0 = op.idBits ∧ a1 = op.idBits ∧ a2 = op.idBits ∧ a3 = op.idBits ∧
    curAccVal = vInitAcc) ∨
  (hit = 1#64 ∧ ∃ initBv : BitVec 64,
    vInitAcc = .word .i64 initBv ∧
    curAccVal = .word .i64 (op.eval initBv (op.eval (op.eval a0 a1) (op.eval a2 a3))))

private theorem laneStepRel_word (op : RedOp64) {flg eff curBv : BitVec 64} {accOut : Val}
    (hRel : LaneStepRel op flg eff (.word .i64 curBv) accOut) :
    accOut = .word .i64 (op.eval curBv eff) := by
  rcases hRel with ⟨_, rfl, rfl⟩ | ⟨_, prevBv, hEq, rfl⟩
  · rw [RedOp64.eval_id_right]
  · injection hEq with h1 h2; subst h2; rfl

private theorem fastAccRel_step4_word (op : RedOp64)
    {a0 a1 a2 a3 eff0 flg0 eff1 flg1 eff2 flg2 eff3 flg3 initBv : BitVec 64}
    {acc0 acc1 acc2 acc3 acc4 : Val}
    (hA0 : acc0 = .word .i64 (op.eval initBv (op.eval (op.eval a0 a1) (op.eval a2 a3))))
    (hR0 : LaneStepRel op flg0 eff0 acc0 acc1)
    (hR1 : LaneStepRel op flg1 eff1 acc1 acc2)
    (hR2 : LaneStepRel op flg2 eff2 acc2 acc3)
    (hR3 : LaneStepRel op flg3 eff3 acc3 acc4) :
    acc4 = .word .i64 (op.eval initBv
      (op.eval (op.eval (op.eval a0 eff0) (op.eval a1 eff1))
               (op.eval (op.eval a2 eff2) (op.eval a3 eff3)))) := by
  rw [hA0] at hR0
  have hA1 := laneStepRel_word op hR0; rw [hA1] at hR1
  have hA2 := laneStepRel_word op hR1; rw [hA2] at hR2
  have hA3 := laneStepRel_word op hR2; rw [hA3] at hR3
  have hA4 := laneStepRel_word op hR3
  rw [hA4, RedOp64.reassoc4_lanes]

private theorem fastAccRel_step4 (op : RedOp64) (vInitAcc : Val)
    {hit a0 a1 a2 a3 eff0 flg0 eff1 flg1 eff2 flg2 eff3 flg3 : BitVec 64}
    {acc0 acc1 acc2 acc3 acc4 : Val}
    (hFast : FastAccRel op vInitAcc hit a0 a1 a2 a3 acc0)
    (hR0 : LaneStepRel op flg0 eff0 acc0 acc1)
    (hR1 : LaneStepRel op flg1 eff1 acc1 acc2)
    (hR2 : LaneStepRel op flg2 eff2 acc2 acc3)
    (hR3 : LaneStepRel op flg3 eff3 acc3 acc4) :
    let hitNext := ((((hit ||| flg0) ||| flg1) ||| flg2) ||| flg3)
    let b0 := op.eval a0 eff0
    let b1 := op.eval a1 eff1
    let b2 := op.eval a2 eff2
    let b3 := op.eval a3 eff3
    (hitNext = 0#64 ∨ hitNext = 1#64) ∧
    FastAccRel op vInitAcc hitNext b0 b1 b2 b3 acc4 := by
  have hId4 : ∀ x : BitVec 64,
      op.eval x (op.eval (op.eval op.idBits op.idBits) (op.eval op.idBits op.idBits)) = x := by
    intro x; simp [RedOp64.eval_id_right]
  have hFlg01 : ∀ {f e : BitVec 64} {x y : Val}, LaneStepRel op f e x y → f = 0#64 ∨ f = 1#64 := by
    rintro f e x y (⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hf0 := hFlg01 hR0
  have hf1 := hFlg01 hR1
  have hf2 := hFlg01 hR2
  have hf3 := hFlg01 hR3
  rcases hFast with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, initBv, hInitW, hA0⟩
  · by_cases hZ0 : flg0 = 0#64
    · have h0' : eff0 = op.idBits ∧ acc1 = acc0 := by
        rcases hR0 with ⟨_, he, ha⟩ | ⟨h1, _⟩
        · exact ⟨he, ha⟩
        · rw [hZ0] at h1; cases h1
      by_cases hZ1 : flg1 = 0#64
      · have h1' : eff1 = op.idBits ∧ acc2 = acc1 := by
          rcases hR1 with ⟨_, he, ha⟩ | ⟨h1, _⟩
          · exact ⟨he, ha⟩
          · rw [hZ1] at h1; cases h1
        by_cases hZ2 : flg2 = 0#64
        · have h2' : eff2 = op.idBits ∧ acc3 = acc2 := by
            rcases hR2 with ⟨_, he, ha⟩ | ⟨h1, _⟩
            · exact ⟨he, ha⟩
            · rw [hZ2] at h1; cases h1
          by_cases hZ3 : flg3 = 0#64
          · have h3' : eff3 = op.idBits ∧ acc4 = acc3 := by
              rcases hR3 with ⟨_, he, ha⟩ | ⟨h1, _⟩
              · exact ⟨he, ha⟩
              · rw [hZ3] at h1; cases h1
            subst hZ0 hZ1 hZ2 hZ3
            rcases h0' with ⟨rfl, rfl⟩; rcases h1' with ⟨rfl, rfl⟩
            rcases h2' with ⟨rfl, rfl⟩; rcases h3' with ⟨rfl, rfl⟩
            have h0 : ((((0#64 ||| 0#64) ||| 0#64) ||| 0#64) ||| (0#64 : BitVec 64)) = 0#64 := by decide
            refine ⟨Or.inl h0, Or.inl ⟨h0, ?_, ?_, ?_, ?_, rfl⟩⟩ <;>
              exact RedOp64.eval_id_right op op.idBits
          · have hF3 : flg3 = 1#64 := hf3.resolve_left hZ3
            obtain ⟨bv, hW, _⟩ : ∃ bv, acc3 = .word .i64 bv ∧ True := by
              rcases hR3 with ⟨h0, _⟩ | ⟨_, bv, hw, _⟩
              · exact absurd h0 hZ3
              · exact ⟨bv, hw, trivial⟩
            rw [h2'.2, h1'.2, h0'.2] at hW
            have hHN : ((((0#64 ||| flg0) ||| flg1) ||| flg2) ||| flg3) = 1#64 := by
              rw [hZ0, hZ1, hZ2, hF3]; decide
            refine ⟨Or.inr hHN, Or.inr ⟨hHN, bv, hW, ?_⟩⟩
            exact fastAccRel_step4_word op (hW.trans (congrArg (Val.word .i64) (hId4 bv).symm))
              hR0 hR1 hR2 hR3
        · have hF2 : flg2 = 1#64 := hf2.resolve_left hZ2
          obtain ⟨bv, hW⟩ : ∃ bv, acc2 = .word .i64 bv := by
            rcases hR2 with ⟨h0, _⟩ | ⟨_, bv, hw, _⟩
            · exact absurd h0 hZ2
            · exact ⟨bv, hw⟩
          rw [h1'.2, h0'.2] at hW
          have hHN : ((((0#64 ||| flg0) ||| flg1) ||| flg2) ||| flg3) = 1#64 := by
            rcases hf3 with h3 | h3 <;> (rw [hZ0, hZ1, hF2, h3]; decide)
          refine ⟨Or.inr hHN, Or.inr ⟨hHN, bv, hW, ?_⟩⟩
          exact fastAccRel_step4_word op (hW.trans (congrArg (Val.word .i64) (hId4 bv).symm))
            hR0 hR1 hR2 hR3
      · have hF1 : flg1 = 1#64 := hf1.resolve_left hZ1
        obtain ⟨bv, hW⟩ : ∃ bv, acc1 = .word .i64 bv := by
          rcases hR1 with ⟨h0, _⟩ | ⟨_, bv, hw, _⟩
          · exact absurd h0 hZ1
          · exact ⟨bv, hw⟩
        rw [h0'.2] at hW
        have hHN : ((((0#64 ||| flg0) ||| flg1) ||| flg2) ||| flg3) = 1#64 := by
          rcases hf2 with h2 | h2 <;> rcases hf3 with h3 | h3 <;> (rw [hZ0, hF1, h2, h3]; decide)
        refine ⟨Or.inr hHN, Or.inr ⟨hHN, bv, hW, ?_⟩⟩
        exact fastAccRel_step4_word op (hW.trans (congrArg (Val.word .i64) (hId4 bv).symm))
          hR0 hR1 hR2 hR3
    · have hF0 : flg0 = 1#64 := hf0.resolve_left hZ0
      obtain ⟨bv, hW⟩ : ∃ bv, acc0 = .word .i64 bv := by
        rcases hR0 with ⟨h0, _⟩ | ⟨_, bv, hw, _⟩
        · exact absurd h0 hZ0
        · exact ⟨bv, hw⟩
      have hHN : ((((0#64 ||| flg0) ||| flg1) ||| flg2) ||| flg3) = 1#64 := by
        rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2 <;> rcases hf3 with h3 | h3 <;>
          (rw [hF0, h1, h2, h3]; decide)
      refine ⟨Or.inr hHN, Or.inr ⟨hHN, bv, hW, ?_⟩⟩
      exact fastAccRel_step4_word op (hW.trans (congrArg (Val.word .i64) (hId4 bv).symm))
        hR0 hR1 hR2 hR3
  · have hHN : ((((1#64 ||| flg0) ||| flg1) ||| flg2) ||| flg3) = 1#64 := by
      rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;>
        rcases hf2 with h2 | h2 <;> rcases hf3 with h3 | h3 <;> (rw [h0, h1, h2, h3]; decide)
    refine ⟨Or.inr hHN, Or.inr ⟨hHN, initBv, hInitW, ?_⟩⟩
    exact fastAccRel_step4_word op hA0 hR0 hR1 hR2 hR3

private theorem countdown_fastBody_loop {prog : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {cert : CountdownRedCert} {capEnv : VarEnv} {capJps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {initVals : List Val} {vInitAcc : Val}
    (hValid : validCert nv0 nj0 cert = true)
    (hInitMap : cert.initArgs.mapM capEnv.lookup? = some initVals)
    (hInitLen : initVals.length = cert.params.length)
    (hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0)
    (_hAccInit : initVals[cert.accSlot]? = some vInitAcc)
    (hAccInitLk : capEnv.lookup? (cert.initArgs[cert.accSlot]?.getD 0) = some vInitAcc)
    (hAccInitBnd : ((cert.initArgs[cert.accSlot]?.getD 0) : Nat) < nv0)
    (hJNe : cert.jId ≠ nj0) :
    let origBody := rebuildLoopBody cert
    let jps1 := JPEntry.mk cert.jId cert.params capEnv capJps origBody ::
      capJps.filter (·.id != cert.jId)
    let capFast := (((capEnv.bind nv0 (.word .i64 4#64)).bind (nv0 + 1) (.word .i8 0#64)).bind
      (nv0 + 2) (.word .i8 1#64)).bind (nv0 + 3) (.word .i64 cert.redOp.idBits)
    let fastParams : List Param :=
      [ ⟨nv0 + 4, "r", .scalar .i64, false⟩
      , ⟨nv0 + 5, "hit", .scalar .i8, false⟩
      , ⟨nv0 + 6, "a0", .scalar .i64, false⟩
      , ⟨nv0 + 7, "a1", .scalar .i64, false⟩
      , ⟨nv0 + 8, "a2", .scalar .i64, false⟩
      , ⟨nv0 + 9, "a3", .scalar .i64, false⟩ ]
    let nodes := allDagNodes cert
    let stride := nodes.length + 2
    let base0 := nv0 + 16
    let base1 := base0 + stride
    let base2 := base1 + stride
    let base3 := base2 + stride
    let post := base3 + stride
    let redPrim := cert.redOp.prim
    let initAcc := cert.initArgs[cert.accSlot]?.getD 0
    let fastBody : Code :=
      .letLit (nv0 + 10) (.scalar .i64) (.word .i64 1#64) <|
      .letLit (nv0 + 11) (.scalar .i64) (.word .i64 2#64) <|
      .letLit (nv0 + 12) (.scalar .i64) (.word .i64 3#64) <|
      emitLaneDag cert (nv0 + 4) base0 0 nodes <|
      emitLaneEffective cert (nv0 + 4) base0 (base0 + nodes.length) (nv0 + 2) (nv0 + 3) fun eff0 flg0 =>
      .letOp post (.scalar .i64) redPrim [nv0 + 6, eff0] <|
      .letOp (post + 4) (.scalar .i8) (.bor .i8) [nv0 + 5, flg0] <|
      .letOp (nv0 + 13) (.scalar .i64) (.sub .i64) [nv0 + 4, nv0 + 10] <|
      emitLaneDag cert (nv0 + 13) base1 0 nodes <|
      emitLaneEffective cert (nv0 + 13) base1 (base1 + nodes.length) (nv0 + 2) (nv0 + 3) fun eff1 flg1 =>
      .letOp (post + 1) (.scalar .i64) redPrim [nv0 + 7, eff1] <|
      .letOp (post + 5) (.scalar .i8) (.bor .i8) [post + 4, flg1] <|
      .letOp (nv0 + 14) (.scalar .i64) (.sub .i64) [nv0 + 4, nv0 + 11] <|
      emitLaneDag cert (nv0 + 14) base2 0 nodes <|
      emitLaneEffective cert (nv0 + 14) base2 (base2 + nodes.length) (nv0 + 2) (nv0 + 3) fun eff2 flg2 =>
      .letOp (post + 2) (.scalar .i64) redPrim [nv0 + 8, eff2] <|
      .letOp (post + 6) (.scalar .i8) (.bor .i8) [post + 5, flg2] <|
      .letOp (nv0 + 15) (.scalar .i64) (.sub .i64) [nv0 + 4, nv0 + 12] <|
      emitLaneDag cert (nv0 + 15) base3 0 nodes <|
      emitLaneEffective cert (nv0 + 15) base3 (base3 + nodes.length) (nv0 + 2) (nv0 + 3) fun eff3 flg3 =>
      .letOp (post + 3) (.scalar .i64) redPrim [nv0 + 9, eff3] <|
      .letOp (post + 7) (.scalar .i8) (.bor .i8) [post + 6, flg3] <|
      .letOp (post + 8) (.scalar .i64) (.sub .i64) [nv0 + 4, nv0] <|
      .guard (.wordUlt .i64 (post + 8) nv0)
        (.guard (.nonZero .i8 (post + 7))
          (.letOp (post + 9) (.scalar .i64) redPrim [post, post + 1] <|
           .letOp (post + 10) (.scalar .i64) redPrim [post + 2, post + 3] <|
           .letOp (post + 11) (.scalar .i64) redPrim [post + 9, post + 10] <|
           .letOp (post + 12) (.scalar .i64) redPrim [initAcc, post + 11] <|
           .jmp cert.jId (countdownTailArgs cert (post + 8) (post + 12)))
          (.jmp cert.jId (countdownTailArgs cert (post + 8) initAcc)))
        (.jmp nj0 [post + 8, post + 7, post, post + 1, post + 2, post + 3])
    let jpsFast := JPEntry.mk nj0 fastParams capFast jps1 fastBody ::
      jps1.filter (·.id != nj0)
    ∀ (fuel : Nat) (r hit a0 a1 a2 a3 : BitVec 64) (curAccVal : Val),
      r.toNat / 4 ≤ fuel →
      4 ≤ r.toNat →
      (hit = 0#64 ∨ hit = 1#64) →
      FastAccRel cert.redOp vInitAcc hit a0 a1 a2 a3 curAccVal →
      OmniEval prog
        (bindParamsTotal cert.params (mkEntryVals initVals cert.ivSlot cert.accSlot r curAccVal) capEnv)
        jps1 h origBody Q →
      OmniEval prog
        ((((((capFast.bind (nv0 + 4) (.word .i64 r)).bind (nv0 + 5) (.word .i8 hit)).bind
          (nv0 + 6) (.word .i64 a0)).bind (nv0 + 7) (.word .i64 a1)).bind
          (nv0 + 8) (.word .i64 a2)).bind (nv0 + 9) (.word .i64 a3))
        jpsFast h fastBody Q := by
  intro origBody jps1 capFast fastParams nodes stride base0 base1 base2 base3 post redPrim initAcc fastBody jpsFast
  intro fuel
  induction fuel with
  | zero =>
    intro r _ _ _ _ _ _ hle h4
    omega
  | succ fuel' ih =>
    intro r hit a0 a1 a2 a3 curAccVal hle h4 hHit01 hFastRel hEv0
    have hrSz : r.toNat < 2 ^ 64 := r.isLt
    have hr0 : r ≠ 0#64 := by intro h0; subst h0; simp at h4
    have hr1Eq : r - 1#64 = r - 1#64 := rfl
    have hr2Eq : (r - 1#64) - 1#64 = r - 2#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ (r - 1#64).toNat; rw [BitVec.toNat_sub_of_le (by show 1 ≤ r.toNat; omega)]; show 1 ≤ r.toNat - 1; omega),
          BitVec.toNat_sub_of_le (by show 1 ≤ r.toNat; omega),
          BitVec.toNat_sub_of_le (by show 2 ≤ r.toNat; omega)]
      change (r.toNat - 1) - 1 = r.toNat - 2; omega
    have hr3Eq : (r - 2#64) - 1#64 = r - 3#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ (r - 2#64).toNat; rw [BitVec.toNat_sub_of_le (by show 2 ≤ r.toNat; omega)]; show 1 ≤ r.toNat - 2; omega),
          BitVec.toNat_sub_of_le (by show 2 ≤ r.toNat; omega),
          BitVec.toNat_sub_of_le (by show 3 ≤ r.toNat; omega)]
      change (r.toNat - 2) - 1 = r.toNat - 3; omega
    have hr4Eq : (r - 3#64) - 1#64 = r - 4#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ (r - 3#64).toNat; rw [BitVec.toNat_sub_of_le (by show 3 ≤ r.toNat; omega)]; show 1 ≤ r.toNat - 3; omega),
          BitVec.toNat_sub_of_le (by show 3 ≤ r.toNat; omega),
          BitVec.toNat_sub_of_le (by show 4 ≤ r.toNat; omega)]
      change (r.toNat - 3) - 1 = r.toNat - 4; omega
    have hr4Nat : (r - 4#64).toNat = r.toNat - 4 := by
      rw [BitVec.toNat_sub_of_le (by show 4 ≤ r.toNat; omega)]; rfl
    have hr1Ne : r - 1#64 ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_sub_of_le (by show 1 ≤ r.toNat; omega)] at this
      change r.toNat - 1 = 0 at this; omega
    have hr2Ne : r - 2#64 ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_sub_of_le (by show 2 ≤ r.toNat; omega)] at this
      change r.toNat - 2 = 0 at this; omega
    have hr3Ne : r - 3#64 ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_sub_of_le (by show 3 ≤ r.toNat; omega)] at this
      change r.toNat - 3 = 0 at this; omega
    -- Peel 4 source iterations
    obtain ⟨w0⟩ := countdown_one_step_peel hValid hInitLen hr0 hEv0
    have hEv1 := w0.hNext
    obtain ⟨w1⟩ := countdown_one_step_peel hValid hInitLen hr1Ne hEv1
    have hEv2 := w1.hNext; rw [hr2Eq] at hEv2
    obtain ⟨w2⟩ := countdown_one_step_peel hValid hInitLen hr2Ne hEv2
    have hEv3 := w2.hNext; rw [hr3Eq] at hEv3
    obtain ⟨w3⟩ := countdown_one_step_peel hValid hInitLen hr3Ne hEv3
    have hEv4 := w3.hNext; rw [hr4Eq] at hEv4
    obtain ⟨hHN01, hFast4⟩ := fastAccRel_step4 cert.redOp vInitAcc hFastRel w0.hRel w1.hRel w2.hRel w3.hRel
    -- Replay `fastBody`
    let envEntry := ((((((capFast.bind (nv0 + 4) (.word .i64 r)).bind (nv0 + 5) (.word .i8 hit)).bind
      (nv0 + 6) (.word .i64 a0)).bind (nv0 + 7) (.word .i64 a1)).bind
      (nv0 + 8) (.word .i64 a2)).bind (nv0 + 9) (.word .i64 a3))
    change OmniEval prog envEntry jpsFast h fastBody Q
    unfold fastBody
    refine .letLit (.letLit (.letLit ?_))
    have hLit1 : evalLit (.word .i64 1#64) = .word .i64 1#64 := by decide
    have hLit2 : evalLit (.word .i64 2#64) = .word .i64 2#64 := by decide
    have hLit3 : evalLit (.word .i64 3#64) = .word .i64 3#64 := by decide
    rw [hLit1, hLit2, hLit3]
    let ePre := ((envEntry.bind (nv0 + 10) (.word .i64 1#64)).bind (nv0 + 11) (.word .i64 2#64)).bind
      (nv0 + 12) (.word .i64 3#64)
    have hPreCap : ∀ x : VarId, (x : Nat) < nv0 → ePre.lookup? x = capEnv.lookup? x := by
      intro x hx
      dsimp [ePre, envEntry, capFast]
      repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
    -- Lane 0
    refine emitLane_replay w0 hInitMap hInitBnd (by dsimp [base0, VarId] at *; omega)
      (by dsimp [base0, VarId] at *; omega) hPreCap
      (by dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (by dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (by dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..) _ ?_
    intro eL0 eff0 flg0 hPres0 hEff0B hFlg0B hEff0Lk hFlg0Lk
    have hL0A0 : eL0.lookup? (nv0 + 6) = some (.word .i64 a0) := by
      rw [hPres0 (nv0 + 6) (Or.inl (by dsimp [base0, VarId] at *; omega))]
      dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL0Hit : eL0.lookup? (nv0 + 5) = some (.word .i8 hit) := by
      rw [hPres0 (nv0 + 5) (Or.inl (by dsimp [base0, VarId] at *; omega))]
      dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL0R : eL0.lookup? (nv0 + 4) = some (.word .i64 r) := by
      rw [hPres0 (nv0 + 4) (Or.inl (by dsimp [base0, VarId] at *; omega))]
      dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL0C1 : eL0.lookup? (nv0 + 10) = some (.word .i64 1#64) := by
      rw [hPres0 (nv0 + 10) (Or.inl (by dsimp [base0, VarId] at *; omega))]
      dsimp [ePre]; peel_lk; exact lookup_self ..
    have hb01 := bor8_01 hHit01 w0.hFlg01
    refine .letOp (mapM2 hL0A0 hEff0Lk) (eval_redOp64 cert.redOp a0 w0.effBv h) ?_
    refine .letOp (mapM2 (by rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, nodes, VarId] at *; omega)]; exact hL0Hit)
      (by rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, nodes, VarId] at *; omega)]; exact hFlg0Lk))
      (eval_bor8_op hb01.1 h) ?_
    refine .letOp (mapM2
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL0R)
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL0C1))
      (eval_sub64_op r 1#64 h) ?_
    let b0Val := cert.redOp.eval a0 w0.effBv
    let h01Val := hit ||| w0.flgBv
    let eAfter0 := ((eL0.bind post (.word .i64 b0Val)).bind (post + 4) (.word .i8 h01Val)).bind
      (nv0 + 13) (.word .i64 (r - 1#64))
    have hA0Pres : ∀ x : VarId, (x : Nat) < nv0 + 13 → eAfter0.lookup? x = ePre.lookup? x := by
      intro x hx
      dsimp [eAfter0]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact hPres0 x (Or.inl (by dsimp [base0, VarId] at *; omega))
    -- Lane 1
    refine emitLane_replay w1 hInitMap hInitBnd (by dsimp [base1, base0, stride, VarId] at *; omega)
      (by dsimp [base1, base0, stride, VarId] at *; omega)
      (fun x hx => (hA0Pres x (by dsimp [VarId] at *; omega)).trans (hPreCap x hx))
      (by rw [hA0Pres (nv0 + 2) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (by rw [hA0Pres (nv0 + 3) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (lookup_self ..) _ ?_
    intro eL1 eff1 flg1 hPres1 hEff1B hFlg1B hEff1Lk hFlg1Lk
    have hL1PresLow : ∀ x : VarId, (x : Nat) < nv0 + 13 → eL1.lookup? x = ePre.lookup? x :=
      fun x hx => (hPres1 x (Or.inl (by dsimp [base1, base0, stride, VarId] at *; omega))).trans (hA0Pres x hx)
    have hL1A1 : eL1.lookup? (nv0 + 7) = some (.word .i64 a1) := by
      rw [hL1PresLow (nv0 + 7) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL1H01 : eL1.lookup? (post + 4) = some (.word .i8 h01Val) := by
      rw [hPres1 (post + 4) (Or.inr (by dsimp [post, base3, base2, base1, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter0]; rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hL1R : eL1.lookup? (nv0 + 4) = some (.word .i64 r) := by
      rw [hL1PresLow (nv0 + 4) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL1C2 : eL1.lookup? (nv0 + 11) = some (.word .i64 2#64) := by
      rw [hL1PresLow (nv0 + 11) (by dsimp [VarId] at *; omega)]; dsimp [ePre]; peel_lk; exact lookup_self ..
    have hb23 := bor8_01 hb01.2 w1.hFlg01
    refine .letOp (mapM2 hL1A1 hEff1Lk) (eval_redOp64 cert.redOp a1 w1.effBv h) ?_
    refine .letOp (mapM2
      (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact hL1H01)
      (by rw [lookup_ne (by dsimp [post, base3, base2, base1, stride, nodes, VarId] at *; omega)]; exact hFlg1Lk))
      (eval_bor8_op hb23.1 h) ?_
    refine .letOp (mapM2
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL1R)
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL1C2))
      (eval_sub64_op r 2#64 h) ?_
    let b1Val := cert.redOp.eval a1 w1.effBv
    let h23Val := h01Val ||| w1.flgBv
    let eAfter1 := ((eL1.bind (post + 1) (.word .i64 b1Val)).bind (post + 5) (.word .i8 h23Val)).bind
      (nv0 + 14) (.word .i64 (r - 2#64))
    have hA1Pres : ∀ x : VarId, (x : Nat) < nv0 + 13 → eAfter1.lookup? x = ePre.lookup? x := by
      intro x hx
      dsimp [eAfter1]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact hL1PresLow x hx
    -- Lane 2
    refine emitLane_replay w2 hInitMap hInitBnd (by dsimp [base2, base1, base0, stride, VarId] at *; omega)
      (by dsimp [base2, base1, base0, stride, VarId] at *; omega)
      (fun x hx => (hA1Pres x (by dsimp [VarId] at *; omega)).trans (hPreCap x hx))
      (by rw [hA1Pres (nv0 + 2) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (by rw [hA1Pres (nv0 + 3) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (lookup_self ..) _ ?_
    intro eL2 eff2 flg2 hPres2 hEff2B hFlg2B hEff2Lk hFlg2Lk
    have hL2PresLow : ∀ x : VarId, (x : Nat) < nv0 + 13 → eL2.lookup? x = ePre.lookup? x :=
      fun x hx => (hPres2 x (Or.inl (by dsimp [base2, base1, base0, stride, VarId] at *; omega))).trans (hA1Pres x hx)
    have hL2A2 : eL2.lookup? (nv0 + 8) = some (.word .i64 a2) := by
      rw [hL2PresLow (nv0 + 8) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL2H23 : eL2.lookup? (post + 5) = some (.word .i8 h23Val) := by
      rw [hPres2 (post + 5) (Or.inr (by dsimp [post, base3, base2, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter1]; rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hL2R : eL2.lookup? (nv0 + 4) = some (.word .i64 r) := by
      rw [hL2PresLow (nv0 + 4) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL2C3 : eL2.lookup? (nv0 + 12) = some (.word .i64 3#64) := by
      rw [hL2PresLow (nv0 + 12) (by dsimp [VarId] at *; omega)]; dsimp [ePre]; exact lookup_self ..
    have hbAll := bor8_01 hb23.2 w2.hFlg01
    refine .letOp (mapM2 hL2A2 hEff2Lk) (eval_redOp64 cert.redOp a2 w2.effBv h) ?_
    refine .letOp (mapM2
      (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact hL2H23)
      (by rw [lookup_ne (by dsimp [post, base3, base2, stride, nodes, VarId] at *; omega)]; exact hFlg2Lk))
      (eval_bor8_op hbAll.1 h) ?_
    refine .letOp (mapM2
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL2R)
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL2C3))
      (eval_sub64_op r 3#64 h) ?_
    let b2Val := cert.redOp.eval a2 w2.effBv
    let hAllVal := h23Val ||| w2.flgBv
    let eAfter2 := ((eL2.bind (post + 2) (.word .i64 b2Val)).bind (post + 6) (.word .i8 hAllVal)).bind
      (nv0 + 15) (.word .i64 (r - 3#64))
    have hA2Pres : ∀ x : VarId, (x : Nat) < nv0 + 13 → eAfter2.lookup? x = ePre.lookup? x := by
      intro x hx
      dsimp [eAfter2]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact hL2PresLow x hx
    -- Lane 3
    refine emitLane_replay w3 hInitMap hInitBnd (by dsimp [base3, base2, base1, base0, stride, VarId] at *; omega)
      (by dsimp [base3, base2, base1, base0, stride, VarId] at *; omega)
      (fun x hx => (hA2Pres x (by dsimp [VarId] at *; omega)).trans (hPreCap x hx))
      (by rw [hA2Pres (nv0 + 2) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (by rw [hA2Pres (nv0 + 3) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..)
      (lookup_self ..) _ ?_
    intro eL3 eff3 flg3 hPres3 hEff3B hFlg3B hEff3Lk hFlg3Lk
    have hL3PresLow : ∀ x : VarId, (x : Nat) < nv0 + 13 → eL3.lookup? x = ePre.lookup? x :=
      fun x hx => (hPres3 x (Or.inl (by dsimp [base3, base2, base1, base0, stride, VarId] at *; omega))).trans (hA2Pres x hx)
    have hL3A3 : eL3.lookup? (nv0 + 9) = some (.word .i64 a3) := by
      rw [hL3PresLow (nv0 + 9) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL3HAll : eL3.lookup? (post + 6) = some (.word .i8 hAllVal) := by
      rw [hPres3 (post + 6) (Or.inr (by dsimp [post, base3, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter2]; rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hL3R : eL3.lookup? (nv0 + 4) = some (.word .i64 r) := by
      rw [hL3PresLow (nv0 + 4) (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry]; peel_lk; exact lookup_self ..
    have hL3Four : eL3.lookup? nv0 = some (.word .i64 4#64) := by
      rw [hL3PresLow nv0 (by dsimp [VarId] at *; omega)]; dsimp [ePre, envEntry, capFast]; peel_lk; exact lookup_self ..
    have hL3B0 : eL3.lookup? post = some (.word .i64 b0Val) := by
      rw [hPres3 post (Or.inr (by dsimp [post, base3, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter2]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      rw [hPres2 post (Or.inr (by dsimp [post, base3, base2, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter1]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      rw [hPres1 post (Or.inr (by dsimp [post, base3, base2, base1, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter0]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hL3B1 : eL3.lookup? (post + 1) = some (.word .i64 b1Val) := by
      rw [hPres3 (post + 1) (Or.inr (by dsimp [post, base3, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter2]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      rw [hPres2 (post + 1) (Or.inr (by dsimp [post, base3, base2, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter1]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hL3B2 : eL3.lookup? (post + 2) = some (.word .i64 b2Val) := by
      rw [hPres3 (post + 2) (Or.inr (by dsimp [post, base3, stride, nodes, VarId] at *; omega))]
      dsimp [eAfter2]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact lookup_self ..
    have hbNext := bor8_01 hbAll.2 w3.hFlg01
    refine .letOp (mapM2 hL3A3 hEff3Lk) (eval_redOp64 cert.redOp a3 w3.effBv h) ?_
    refine .letOp (mapM2
      (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact hL3HAll)
      (by rw [lookup_ne (by dsimp [post, base3, stride, nodes, VarId] at *; omega)]; exact hFlg3Lk))
      (eval_bor8_op hbNext.1 h) ?_
    refine .letOp (mapM2
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL3R)
      (by (repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]); exact hL3Four))
      (eval_sub64_op r 4#64 h) ?_
    let b3Val := cert.redOp.eval a3 w3.effBv
    let hitNextVal := hAllVal ||| w3.flgBv
    let eEnd := ((eL3.bind (post + 3) (.word .i64 b3Val)).bind (post + 7) (.word .i8 hitNextVal)).bind
      (post + 8) (.word .i64 (r - 4#64))
    change OmniEval prog eEnd jpsFast h _ Q
    have hEndCap : ∀ x : VarId, (x : Nat) < nv0 → eEnd.lookup? x = capEnv.lookup? x := by
      intro x hx
      dsimp [eEnd]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact (hL3PresLow x (by dsimp [VarId] at *; omega)).trans (hPreCap x hx)
    have hEndR4 : eEnd.lookup? (post + 8) = some (.word .i64 (r - 4#64)) := lookup_self ..
    have hEndHN : eEnd.lookup? (post + 7) = some (.word .i8 hitNextVal) := by
      dsimp [eEnd]; rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact lookup_self ..
    have hEndB3 : eEnd.lookup? (post + 3) = some (.word .i64 b3Val) := by
      dsimp [eEnd]; peel_lk; exact lookup_self ..
    have hEndB2 : eEnd.lookup? (post + 2) = some (.word .i64 b2Val) := by
      dsimp [eEnd]; peel_lk; exact hL3B2
    have hEndB1 : eEnd.lookup? (post + 1) = some (.word .i64 b1Val) := by
      dsimp [eEnd]; peel_lk; exact hL3B1
    have hEndB0 : eEnd.lookup? post = some (.word .i64 b0Val) := by
      dsimp [eEnd]; peel_lk; exact hL3B0
    have hEndFour : eEnd.lookup? nv0 = some (.word .i64 4#64) := by
      dsimp [eEnd]
      repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
      exact hL3Four
    by_cases hUlt : (r - 4#64).ult 4#64 = true
    · refine .guardTrue (by dsimp only [evalGuard]; simp [hEndR4, hEndFour, hUlt]) ?_
      have hjfOrig : jpsFast.find? (·.id == cert.jId) =
          some (.mk cert.jId cert.params capEnv capJps origBody) := by
        have hne1 : (nj0 == cert.jId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hJNe)
        have hne2 : (cert.jId != nj0) = true := bne_iff_ne.mpr hJNe
        simp [jpsFast, jps1, List.find?, JPEntry.id, List.filter, hne1, hne2]
      rcases hFast4 with ⟨hHN0, _, _, _, _, hAcc4Eq⟩ | ⟨hHN1, initBv, hInitW, hAcc4Eq⟩
      · have hHN0' : hitNextVal = 0#64 := hHN0
        refine .guardFalse (by dsimp only [evalGuard]; rw [hEndHN, hHN0']; decide) ?_
        have hInitAccEnd : eEnd.lookup? initAcc = some vInitAcc := by
          rw [hEndCap initAcc hAccInitBnd]; exact hAccInitLk
        have hTailMap := countdownTailArgs_mapM_eq hInitMap hInitBnd hEndCap hEndR4 hInitAccEnd
        have hBind := bindParamList_eq_some (params := cert.params)
          (vals := mkEntryVals initVals cert.ivSlot cert.accSlot (r - 4#64) vInitAcc)
          (by rw [mkEntryVals_length, hInitLen]) capEnv
        refine .jmp hTailMap hjfOrig hBind ?_
        rw [← hAcc4Eq]; exact hEv4
      · have hHN1' : hitNextVal = 1#64 := hHN1
        refine .guardTrue (by dsimp only [evalGuard]; rw [hEndHN, hHN1']; decide) ?_
        refine .letOp (mapM2 hEndB0 hEndB1) (eval_redOp64 cert.redOp b0Val b1Val h) ?_
        refine .letOp (mapM2
          (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact hEndB2)
          (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact hEndB3))
          (eval_redOp64 cert.redOp b2Val b3Val h) ?_
        refine .letOp (mapM2
          (by rw [lookup_ne (by dsimp [post, VarId] at *; omega)]; exact lookup_self ..)
          (lookup_self ..))
          (eval_redOp64 cert.redOp _ _ h) ?_
        have hInitAccTree : ∀ eTree : VarEnv,
            (∀ x : VarId, (x : Nat) < nv0 → eTree.lookup? x = capEnv.lookup? x) →
            eTree.lookup? initAcc = some (.word .i64 initBv) := by
          intro eTree hP
          rw [hP initAcc hAccInitBnd, hAccInitLk, hInitW]
        let s01Val := cert.redOp.eval b0Val b1Val
        let s23Val := cert.redOp.eval b2Val b3Val
        let sAllVal := cert.redOp.eval s01Val s23Val
        let finalVal := cert.redOp.eval initBv sAllVal
        let eS := ((eEnd.bind (post + 9) (.word .i64 s01Val)).bind (post + 10) (.word .i64 s23Val)).bind
          (post + 11) (.word .i64 sAllVal)
        have hSCap : ∀ x : VarId, (x : Nat) < nv0 → eS.lookup? x = capEnv.lookup? x := by
          intro x hx; dsimp only [eS]
          repeat rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
          exact (hL3PresLow x (by dsimp [VarId] at *; omega)).trans (hPreCap x hx)
        refine .letOp (mapM2 (hInitAccTree eS hSCap) (lookup_self ..))
          (eval_redOp64 cert.redOp initBv sAllVal h) ?_
        let eFin := eS.bind (post + 12) (.word .i64 finalVal)
        have hFinCap : ∀ x : VarId, (x : Nat) < nv0 → eFin.lookup? x = capEnv.lookup? x := by
          intro x hx; dsimp only [eFin]
          rw [lookup_ne (by dsimp [post, base3, base2, base1, base0, stride, VarId] at *; omega)]
          exact hSCap x hx
        have hFinR4 : eFin.lookup? (post + 8) = some (.word .i64 (r - 4#64)) := by
          dsimp only [eFin, eS]; peel_lk; exact hEndR4
        have hFinAcc : eFin.lookup? (post + 12) = some (.word .i64 finalVal) := lookup_self ..
        have hTailMap := countdownTailArgs_mapM_eq hInitMap hInitBnd hFinCap hFinR4 hFinAcc
        have hBind := bindParamList_eq_some (params := cert.params)
          (vals := mkEntryVals initVals cert.ivSlot cert.accSlot (r - 4#64) (.word .i64 finalVal))
          (by rw [mkEntryVals_length, hInitLen]) capEnv
        refine .jmp hTailMap hjfOrig hBind ?_
        rw [← hAcc4Eq]; exact hEv4
    · have hUltF : (r - 4#64).ult 4#64 = false := Bool.eq_false_of_ne_true hUlt
      have hGe4 : 4 ≤ (r - 4#64).toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hUltF
        change ¬ ((r - 4#64).toNat < 4) at hUltF; omega
      have hFuel' : (r - 4#64).toNat / 4 ≤ fuel' := by rw [hr4Nat]; omega
      refine .guardFalse (by dsimp only [evalGuard]; simp [hEndR4, hEndFour, hUltF]) ?_
      have hjfFast : jpsFast.find? (·.id == nj0) =
          some (.mk nj0 fastParams capFast jps1 fastBody) := by
        simp only [jpsFast, List.find?_cons, JPEntry.id, beq_self_eq_true]
      refine .jmp (mapM6 hEndR4 hEndHN hEndB0 hEndB1 hEndB2 hEndB3) hjfFast rfl ?_
      exact ih (r - 4#64) hitNextVal b0Val b1Val b2Val b3Val w3.accOut hFuel' hGe4 hHN01 hFast4 hEv4

/-- **Unconditional `OmniEval` Refinement for `matchCountdownRed?`**:
every certified cyclic-`.jp` `.i64` countdown monoid reduction is refined by its guarded do-while
4-way superscalar loop `buildKWay4Countdown nv0 nj0 cert` (preserving untyped initial accumulators
on zero-hit traces via `pHit`). -/
theorem countdownRed_refine {progO : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {c : Code} {cert : CountdownRedCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hm : matchCountdownRed? nv0 nj0 c = some cert)
    (hEO : OmniEval progO env jps h c Q) :
    OmniEval progO env jps h (buildKWay4Countdown nv0 nj0 cert) Q := by
  unfold matchCountdownRed? at hm
  cases hex : extractCountdownCert? c with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hValid, hEqC⟩
    rw [Code.exactEq_sound _ _ hEqC] at hEO
    -- Extract freshness & slot bounds from `validCert`
    have hVCopy := hValid
    unfold validCert at hVCopy; dsimp only at hVCopy
    obtain ⟨hMaxDiv, hVCopy⟩ := unpack_if_false hVCopy
    rcases Bool.or_eq_false_iff.mp hMaxDiv with ⟨hMaxNB, _⟩
    have hMaxB : (decide ((rebuildSourceLoop cert).maxVar < nv0) &&
                  decide ((rebuildSourceLoop cert).maxJp < nj0)) = true :=
      bool_true_of_not_false (fun hf => by rw [hf] at hMaxNB; cases hMaxNB)
    rcases Bool.and_eq_true_iff.mp hMaxB with ⟨hMaxVarB, hMaxJpB⟩
    have hMaxVar := of_decide_eq_true hMaxVarB
    have hMaxJp := of_decide_eq_true hMaxJpB
    obtain ⟨hPInfo, _⟩ := unpack_if_not_false hVCopy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hPInfo
    rcases hPInfo with ⟨⟨⟨⟨_, hIALen⟩, hIvLt⟩, hAccLt⟩, _⟩
    have hInitBnd : ∀ a ∈ cert.initArgs, (a : Nat) < nv0 := by
      intro a ha
      unfold rebuildSourceLoop at hMaxVar
      dsimp only [Code.maxVar] at hMaxVar
      have h1 : (a : Nat) ≤ cert.initArgs.foldl max 0 := (foldl_max_le cert.initArgs 0).2 a ha
      have h2 : cert.initArgs.foldl max 0 ≤
          max (cert.params.foldl (fun acc p => max acc p.id) 0)
              (max (rebuildLoopBody cert).maxVar (cert.initArgs.foldl max 0)) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hMaxVar
    have hJNe : cert.jId ≠ nj0 := by
      unfold rebuildSourceLoop at hMaxJp
      dsimp only [Code.maxJp] at hMaxJp
      have hjLe : (cert.jId : Nat) ≤ max cert.jId (max (rebuildLoopBody cert).maxJp cert.jId) :=
        Nat.le_max_left _ _
      exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hjLe hMaxJp)
    unfold rebuildSourceLoop at hEO
    cases hEO with
    | jp hJmp0 =>
      let origBody := rebuildLoopBody cert
      let jps1 := JPEntry.mk cert.jId cert.params env jps origBody ::
        jps.filter (·.id != cert.jId)
      cases hJmp0 with
      | @jmp _ _ _ _ _ initVals _ _ _ _ _ _ hjm hjf hjb hBody0 =>
        have hjf0 : jps1.find? (·.id == cert.jId) =
            some (.mk cert.jId cert.params env jps origBody) := by
          simp [jps1, List.find?, JPEntry.id]
        rw [hjf0] at hjf
        injection (Option.some.inj hjf) with _ ep ec ej eb; subst ep ec ej eb
        obtain ⟨hInitLen, hEnv0Eq⟩ := bindParamList_inv hjb; subst hEnv0Eq
        obtain ⟨iv0, hIv0Val⟩ := countdown_entry_iv hValid hInitLen hBody0
        obtain ⟨aIv, haIv⟩ := getElem?_some_of_lt cert.initArgs (k := cert.ivSlot) (by omega)
        obtain ⟨vIv', hvIv', hCapIv⟩ := mapM_getElem? hjm haIv
        rw [hIv0Val] at hvIv'; injection hvIv' with hvEq; subst hvEq
        obtain ⟨aAcc, haAcc⟩ := getElem?_some_of_lt cert.initArgs (k := cert.accSlot) (by omega)
        obtain ⟨vInitAcc, hAcc0Val, hCapAcc⟩ := mapM_getElem? hjm haAcc
        have haIvLt : (aIv : Nat) < nv0 := hInitBnd aIv (getElem?_mem haIv)
        have haAccLt : (aAcc : Nat) < nv0 := hInitBnd aAcc (getElem?_mem haAcc)
        have hInitIVEq : cert.initArgs[cert.ivSlot]?.getD 0 = aIv := by simp [haIv]
        have hInitAccEq : cert.initArgs[cert.accSlot]?.getD 0 = aAcc := by simp [haAcc]
        unfold buildKWay4Countdown
        refine .jp (.letLit ?_)
        have hLit4 : evalLit (.word .i64 4#64) = .word .i64 4#64 := by decide
        rw [hLit4]
        let e4 := env.bind nv0 (.word .i64 4#64)
        change OmniEval progO e4 _ h _ Q
        have he4Four : e4.lookup? nv0 = some (.word .i64 4#64) := lookup_self ..
        have he4Iv : e4.lookup? (cert.initArgs[cert.ivSlot]?.getD 0) = some (.word .i64 iv0) := by
          rw [hInitIVEq]; dsimp [e4]; rw [lookup_ne (Nat.ne_of_lt haIvLt)]; exact hCapIv
        by_cases hUlt : iv0.ult 4#64 = true
        · refine .guardTrue (by dsimp only [evalGuard]; simp [he4Iv, he4Four, hUlt]) ?_
          have hMapE4 : cert.initArgs.mapM e4.lookup? = some initVals := by
            apply mapM_eq_of_getElem? (mapM_length hjm).symm
            intro k a y ha hy
            obtain ⟨y', hy', hCapA⟩ := mapM_getElem? hjm ha
            rw [hy] at hy'; injection hy' with hEq; subst hEq
            dsimp only [e4]; rw [lookup_ne (Nat.ne_of_lt (hInitBnd a (getElem?_mem ha)))]
            exact hCapA
          refine .jmp hMapE4 hjf0 hjb hBody0
        · have hUltF : iv0.ult 4#64 = false := Bool.eq_false_of_ne_true hUlt
          have hGe4 : 4 ≤ iv0.toNat := by
            simp only [BitVec.ult, decide_eq_false_iff_not] at hUltF
            change ¬ (iv0.toNat < 4) at hUltF; omega
          refine .guardFalse (by dsimp only [evalGuard]; simp [he4Iv, he4Four, hUltF]) ?_
          refine .letLit (.letLit (.letLit ?_))
          have hLZ8 : evalLit (.word .i8 0#64) = .word .i8 0#64 := by decide
          have hLO8 : evalLit (.word .i8 1#64) = .word .i8 1#64 := by decide
          have hLId : evalLit (.word .i64 cert.redOp.idBits) = .word .i64 cert.redOp.idBits := by
            cases cert.redOp <;> decide
          rw [hLZ8, hLO8, hLId]
          let capFast := ((e4.bind (nv0 + 1) (.word .i8 0#64)).bind
            (nv0 + 2) (.word .i8 1#64)).bind (nv0 + 3) (.word .i64 cert.redOp.idBits)
          have hCF_Iv : capFast.lookup? (cert.initArgs[cert.ivSlot]?.getD 0) = some (.word .i64 iv0) := by
            rw [hInitIVEq]; dsimp only [capFast, e4]
            repeat rw [lookup_ne (by dsimp [VarId] at *; omega)]
            exact hCapIv
          have hCF_Z8 : capFast.lookup? (nv0 + 1) = some (.word .i8 0#64) := by
            dsimp only [capFast]; peel_lk; exact lookup_self ..
          have hCF_Id : capFast.lookup? (nv0 + 3) = some (.word .i64 cert.redOp.idBits) := lookup_self ..
          refine .jp ?_
          refine .jmp (mapM6 hCF_Iv hCF_Z8 hCF_Id hCF_Id hCF_Id hCF_Id)
            (by simp only [List.find?_cons, JPEntry.id, beq_self_eq_true]; rfl) rfl ?_
          have hSelfEq : mkEntryVals initVals cert.ivSlot cert.accSlot iv0 vInitAcc = initVals :=
            mkEntryVals_self hIv0Val hAcc0Val
          refine countdown_fastBody_loop hValid hjm hInitLen hInitBnd hAcc0Val
            (by rw [hInitAccEq]; exact hCapAcc)
            (by rw [hInitAccEq]; exact haAccLt)
            hJNe (iv0.toNat / 4) iv0 0#64 cert.redOp.idBits cert.redOp.idBits
            cert.redOp.idBits cert.redOp.idBits vInitAcc
            (Nat.le_refl _) hGe4 (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
          rw [hSelfEq]; exact hBody0

/-- **Two-Sided Regression (`FALSE_GOAL` Caught by Kernel)**:
a synthetic countdown certificate whose final reduction `.letOp accDst` shadows `ivNextRaw`
(`accDst == ivNextRaw`) is rejected by `validCert`, preventing the back-edge induction variable
slot from reading the reduced accumulator instead of `iv - 1`. -/
theorem false_goal_shadowed_ivNext_refuted :
    let badCert : CountdownRedCert := {
      jId := 1
      params := [⟨0, "r", .scalar .i64, false⟩, ⟨1, "acc", .scalar .i64, false⟩]
      initArgs := [10, 11]
      ivSlot := 0
      accSlot := 1
      redOp := .add
      preLits := []
      header := .guardNonZero
      steps := [
        { dst := 2, node := .lit .i64 1#64, rawArgs := [] },
        { dst := 3, node := .op .i64 (.sub .i64) [.curIv, .node 0], rawArgs := [0, 2] }
      ]
      oneIdx := 0
      ivSubIdx := 1
      termRef := .curIv
      flagIdx? := none
      tail := .uncond 3 0 3 true [3, 3]
    }
    let goodCert : CountdownRedCert := { badCert with tail := .uncond 4 0 3 true [3, 4] }
    validCert 20 5 badCert = false ∧ validCert 20 5 goodCert = true := by
  decide

/-! ### Context-Walker Soundness (`walkCode_refine`) -/

private theorem matchCases_walkAlts {scrut : Val} {h : Heap} {env env' : VarEnv}
    {alts : List (Alt Code)} {def? : Option Code} {branch : Code}
    (hm : matchCases scrut h env alts def? = some (env', branch))
    (nv : VarId) (nj : JoinPointId) :
    let (alts', nv1, nj1, _) := walkAlts nv nj alts
    let (def', _, _, _) := walkOpt nv1 nj1 def?
    ∃ nvB njB,
      matchCases scrut h env alts' def' = some (env', (walkCode false nvB njB branch).1) := by
  induction alts generalizing nv nj with
  | nil =>
    cases def? with
    | none => simp [matchCases] at hm
    | some d =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨nv, nj, rfl⟩
  | cons a rest ih =>
    cases a with
    | litAlt l body =>
      dsimp only [walkAlts, walkAlt, matchCases] at hm ⊢
      by_cases hEq : (evalLit l.normalized == scrut) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        exact ih hm (walkCode false nv nj body).2.1 (walkCode false nv nj body).2.2.1
    | ctorAlt tag ob sb body =>
      dsimp only [walkAlts, walkAlt, matchCases] at hm ⊢
      cases scrut with
      | word _ _ | unit => simp at hm
      | imm t =>
        by_cases hTag : (t == tag && ob.isEmpty && sb.isEmpty) = true
        · simp only [hTag, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
        · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact ih hm (walkCode false nv nj body).2.1 (walkCode false nv nj body).2.2.1
      | ptr addr =>
        cases hLk : h.lookup? addr with
        | none => simp [hLk] at hm
        | some o =>
          simp only [hLk] at hm ⊢
          by_cases hTag : (o.tag == tag) = true
          · simp only [hTag, ↓reduceIte] at hm ⊢
            by_cases hEmp : (ob.isEmpty && sb.isEmpty) = true
            · simp only [hEmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
              rcases hm with ⟨rfl, rfl⟩
              exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
            · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
              by_cases hLen : (ob.length == o.objs.length) = true
              · simp only [hLen, ↓reduceIte] at hm ⊢
                cases hSc : scalarFields? (sb.map Prod.snd) o.scalars with
                | none => simp [hSc] at hm
                | some scVals =>
                  simp only [hSc, Option.some.injEq, Prod.mk.injEq] at hm ⊢
                  rcases hm with ⟨rfl, rfl⟩
                  exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
              · simp [hLen] at hm
          · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            exact ih hm (walkCode false nv nj body).2.1 (walkCode false nv nj body).2.2.1

private theorem noFreeJmp_wrapPreLits (bound : List JoinPointId)
    (lits : List (VarId × ScalarTy × BitVec 64)) (k : Code) :
    noFreeJmp bound (wrapPreLits lits k) = noFreeJmp bound k := by
  induction lits with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _, _⟩; dsimp [wrapPreLits, noFreeJmp]; exact ih

private theorem noFreeJmp_rebuildSteps (bound : List JoinPointId)
    (steps : List CertStep) (k : Code) :
    noFreeJmp bound (rebuildSteps steps k) = noFreeJmp bound k := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    unfold rebuildSteps; dsimp only
    cases st.node <;> dsimp only [noFreeJmp] <;> exact ih

private theorem noFreeJmp_rebuildTail (cert : CountdownRedCert) (acc : VarId)
    (bound : List JoinPointId) (hMem : cert.jId ∈ bound) :
    noFreeJmp bound (rebuildTail cert acc) = true := by
  unfold rebuildTail
  cases cert.tail with
  | uncond _ _ _ _ _ => simp [noFreeJmp, hMem]
  | condCases _ _ _ _ sf _ _ _ =>
    cases sf <;> simp [noFreeJmp, noFreeJmpAlts, noFreeJmpAlt, noFreeJmpOpt, hMem]

private theorem noFreeJmp_rebuildHeader (cert : CountdownRedCert) (iv acc : VarId)
    (stepC : Code) (bound : List JoinPointId) :
    noFreeJmp bound (rebuildHeader cert iv acc stepC) = noFreeJmp bound stepC := by
  unfold rebuildHeader
  cases cert.header with
  | casesEqZero _ _ _ _ ef =>
    cases ef <;> simp [noFreeJmp, noFreeJmpAlts, noFreeJmpAlt, noFreeJmpOpt]
  | guardEqZero _ _ => simp [noFreeJmp]
  | guardNonZero => simp [noFreeJmp]

private theorem noFreeJmp_rebuildSourceLoop (cert : CountdownRedCert) :
    noFreeJmp [] (rebuildSourceLoop cert) = true := by
  simp [rebuildSourceLoop, rebuildLoopBody, noFreeJmp, noFreeJmp_wrapPreLits,
    noFreeJmp_rebuildHeader, noFreeJmp_rebuildSteps,
    noFreeJmp_rebuildTail cert _ [cert.jId] (by simp)]

private theorem matchCountdownRed_noFreeJmp {nv : VarId} {nj : JoinPointId} {c : Code}
    {cert : CountdownRedCert} (hm : matchCountdownRed? nv nj c = some cert) :
    noFreeJmp [] c = true := by
  unfold matchCountdownRed? at hm
  cases hex : extractCountdownCert? c with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    rw [Code.exactEq_sound _ _ hOk.2]
    exact noFreeJmp_rebuildSourceLoop _

/-- **Context-Walking `OmniEval` Refinement (`walkCode_refine`)**:
refines declaration preambles, `.cases`/`.guard` arms, and nested `.jp` bodies across both direct
`jp 0` recognizers (when `isTop = true`, supplied via `hDirectTop`) and general `matchCountdownRed?`
sites at any context depth. -/
theorem walkCode_refine {progO : ProgEnv}
    (hDirectTop : ∀ {c : Code} {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop},
      OmniEval progO env jps h c Q →
      (∀ bound init, matchSquareBodyParam? c = some (bound, init) →
        OmniEval progO env jps h (kWaySquareBodyParam4 bound init) Q) ∧
      (∀ hi init, matchSquareBodyClosed? c = some (hi, init) →
        OmniEval progO env jps h (kWaySquareBody 4 hi init) Q) ∧
      (∀ hi a b init, matchAffineLoopClosed? c = some (hi, a, b, init) →
        OmniEval progO env jps h (affineCollapsedBody hi a b init) Q))
    {c : Code} {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progO env jps h c Q) :
    ∀ {jps' : JPEnv},
      JPEnvRel (fun nv nj b => (walkCode false nv nj b).1) jps jps' →
      ∀ (isTop : Bool), (isTop = true → jps' = jps) →
        ∀ (nv : VarId) (nj : JoinPointId),
          OmniEval progO env jps' h (walkCode isTop nv nj c).1 Q := by
  induction hEv with
  | ret hx hwf hQ =>
    intro _ _ _ _ _ _; exact .ret hx hwf hQ
  | letLit _ ih =>
    intro _ hj _ _ nv nj; exact .letLit (ih hj false (fun h => nomatch h) nv nj)
  | letOp hargs hop _ ih =>
    intro _ hj _ _ nv nj; exact .letOp hargs hop (ih hj false (fun h => nomatch h) nv nj)
  | alloc hobjs hscs halloc _ ih =>
    intro _ hj _ _ nv nj; exact .alloc hobjs hscs halloc (ih hj false (fun h => nomatch h) nv nj)
  | reuse hslot hobjs hscs hreuse _ ih =>
    intro _ hj _ _ nv nj; exact .reuse hslot hobjs hscs hreuse (ih hj false (fun h => nomatch h) nv nj)
  | rcInc hx hinc _ ih =>
    intro _ hj _ _ nv nj; exact .rcInc hx hinc (ih hj false (fun h => nomatch h) nv nj)
  | rcDec hx hdec _ ih =>
    intro _ hj _ _ nv nj; exact .rcDec hx hdec (ih hj false (fun h => nomatch h) nv nj)
  | callExtern hargs hno hcall _ ihK =>
    intro _ hj _ _ nv nj
    exact .callExtern hargs hno hcall (fun v hm hQ => ihK v hm hQ hj false (fun h => nomatch h) nv nj)
  | callInternal hargs hfind hbind hCallee _ _ ihK =>
    intro _ hj _ _ nv nj
    exact .callInternal hargs hfind hbind hCallee
      (fun v hm hQ => ihK v hm hQ hj false (fun h => nomatch h) nv nj)
  | @cases envC jpsC hC scrut scrutVal alts def? env' branch QC hsc hmc _ ih =>
    intro _ hj _ _ nv nj
    unfold walkCode
    obtain ⟨nvB, njB, hmc'⟩ := matchCases_walkAlts hmc nv nj
    exact .cases hsc hmc' (ih hj false (fun h => nomatch h) nvB njB)
  | guardTrue hg _ ih =>
    intro _ hj _ _ nv nj; exact .guardTrue hg (ih hj false (fun h => nomatch h) nv nj)
  | guardFalse hg _ ih =>
    intro _ hj _ _ nv nj
    exact .guardFalse hg
      (ih hj false (fun h => nomatch h) (walkCode false nv _ _).2.1 (walkCode false nv _ _).2.2.1)
  | jmp hargs hfind hbind _ ihBody =>
    intro _ hj _ _ _ _
    obtain ⟨capJps2, nvB, njB, hfind2, hCapRel⟩ := jpEnvRel_find hj hfind
    exact .jmp hargs hfind2 hbind
      (ihBody (jpEnvRel_push hCapRel _ _ _ _ nvB njB) false (fun h => nomatch h) nvB njB)
  | @jp envJ jpsJ hJ jId params body k QJ hK ihK =>
    intro jps' hj isTop hTop nv nj
    have hWhole : OmniEval progO envJ jpsJ hJ (.jp jId params body k) QJ := .jp hK
    unfold walkCode; dsimp only
    cases hTry : trySpecializeJpSite? isTop nv nj (.jp jId params body k) with
    | none =>
      dsimp only
      exact .jp (ihK (jpEnvRel_push hj jId params envJ body nv nj) false (fun h => nomatch h)
        (walkCode false nv nj body).2.1 (walkCode false nv nj body).2.2.1)
    | some triple =>
      rcases triple with ⟨out, nv', nj'⟩
      dsimp only
      unfold trySpecializeJpSite? at hTry
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte] at hTry
        cases hM : matchCountdownRed? nv nj (.jp jId params body k) with
        | none => simp [hM] at hTry
        | some cert =>
          simp only [hM, Option.some.injEq, Prod.mk.injEq] at hTry
          rcases hTry with ⟨rfl, _, _⟩
          have hWhole' := omniEval_noFreeJmp_swap hWhole jps' (matchCountdownRed_noFreeJmp hM)
          exact countdownRed_refine hM hWhole'
      · rw [hTop rfl]
        simp only [↓reduceIte] at hTry
        obtain ⟨hL1, hL2, hL3⟩ := hDirectTop hWhole
        cases hM1 : matchSquareBodyParam? (.jp jId params body k) with
        | some p =>
          rcases p with ⟨bound, init⟩
          simp only [hM1, Option.some.injEq, Prod.mk.injEq] at hTry
          rcases hTry with ⟨rfl, _, _⟩
          exact hL1 bound init hM1
        | none =>
          simp only [hM1] at hTry
          cases hM2 : matchSquareBodyClosed? (.jp jId params body k) with
          | some p =>
            rcases p with ⟨hi, init⟩
            simp only [hM2, Option.some.injEq, Prod.mk.injEq] at hTry
            rcases hTry with ⟨rfl, _, _⟩
            exact hL2 hi init hM2
          | none =>
            simp only [hM2] at hTry
            cases hM3 : matchAffineLoopClosed? (.jp jId params body k) with
            | some p =>
              rcases p with ⟨hi, a, b, init⟩
              simp only [hM3, Option.some.injEq, Prod.mk.injEq] at hTry
              rcases hTry with ⟨rfl, _, _⟩
              exact hL3 hi a b init hM3
            | none =>
              simp only [hM3] at hTry
              cases hM4 : matchCountdownRed? nv nj (.jp jId params body k) with
              | none => simp [hM4] at hTry
              | some cert =>
                simp only [hM4, Option.some.injEq, Prod.mk.injEq] at hTry
                rcases hTry with ⟨rfl, _, _⟩
                exact countdownRed_refine hM4 hWhole

end LeanNative.Proofs.Passes.Wave12KWayCountdown
