import LeanNative.Proofs.Passes.Wave12SimdRules
import LeanNative.Semantics.OmniEvalDual
import LeanNative.Proofs.Par.ParCheck

/-!
# Wave 12 `OmniEval` Refinement Proofs for `SimdLoopSpecialize`
(`LeanNative.Proofs.Passes.Wave12SimdOmni`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`) `OmniEval`
refinement proofs for:
1. `kernighanDecl_refine`: self-tail-recursive Kernighan bit-clear loops → guarded 12-op SWAR popcount;
2. `ctzDecl_refine` + `false_goal_ctz_zero_diverges`: self-tail-recursive trailing-zeros loops →
   guarded SWAR `popcount(~x & (x - 1))` (with structural `OmniEval` divergence elimination at `x = 0`);
3. `f2ShiftXor4_refine` + `walkF2Code_refine`: post-`RangeSpec` cyclic-`.jp` `𝔽₂`-linear shift-XOR
   loops → guarded do-while 4-bit parallel `𝔽₂`-basis loop + `< 4`-trip remainder passthrough.
-/

namespace LeanNative.Proofs.Passes.Wave12SimdOmni

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.SimdLoopSpecialize
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)
open LeanNative.Proofs.Passes.Wave12SimdRules

/-! ## 1. Shared Environment, `LitMap`, `PrimOp` & `GuardCond` Inversion Lemmas -/

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem bool_true_of_not_false {b : Bool} (h : ¬ (b = false)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem some_word_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : some (Val.word s1 a) = some (Val.word s2 b)) : a = b := by
  injection h with h1
  injection h1

private theorem word_val_inj {s1 s2 : ScalarTy} {a b : BitVec 64}
    (h : Val.word s1 a = Val.word s2 b) : a = b := by
  injection h

private theorem find_filter_ne_gen {α : Type} (m : List (VarId × α)) {x y : VarId} (hne : y ≠ x) :
    (m.filter (·.1 != x)).find? (·.1 == y) = m.find? (·.1 == y) := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.filter_cons]
    by_cases h1 : hd.1 = x
    · subst h1
      have hfy : (hd.1 == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp [hfy, ih]
    · have hfx : (hd.1 != x) = true := bne_iff_ne.mpr h1
      simp [hfx, List.find?_cons, ih]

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

private theorem lookupLit64_bind (m : LitMap64) (x y : VarId) (bv : BitVec 64) :
    lookupLit64? (bindLit64 m x bv) y = if y = x then some bv else lookupLit64? m y := by
  unfold bindLit64 lookupLit64?
  by_cases h : y = x
  · subst h; simp
  · have hne : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [hne, h, find_filter_ne_gen m h]

private theorem lookupLit64_erase (m : LitMap64) (x y : VarId) :
    lookupLit64? (eraseLit64 m x) y = if y = x then none else lookupLit64? m y := by
  unfold eraseLit64 lookupLit64?
  by_cases h : y = x
  · subst h
    suffices ∀ l : LitMap64, (l.filter (·.1 != y)).find? (·.1 == y) = none by simp [this m]
    intro l; induction l with
    | nil => rfl
    | cons a r ih =>
      rw [List.filter_cons]
      by_cases ha : a.1 = y <;> simp [ha, ih]
  · simp [h, find_filter_ne_gen m h]

private theorem lookupTypedLit_bind (m : TypedLitMap) (x y : VarId) (s : ScalarTy) (bv : BitVec 64) :
    lookupTypedLit? (bindTypedLit m x s bv) y =
      if y = x then some (s, s.clamp bv) else lookupTypedLit? m y := by
  unfold bindTypedLit lookupTypedLit?
  by_cases h : y = x
  · subst h; simp
  · have hne : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [hne, h, find_filter_ne_gen m h]

private theorem lookupTypedLit_erase (m : TypedLitMap) (x y : VarId) :
    lookupTypedLit? (eraseTypedLit m x) y = if y = x then none else lookupTypedLit? m y := by
  unfold eraseTypedLit lookupTypedLit?
  by_cases h : y = x
  · subst h
    suffices ∀ l : TypedLitMap, (l.filter (·.1 != y)).find? (·.1 == y) = none by simp [this m]
    intro l; induction l with
    | nil => rfl
    | cons a r ih =>
      rw [List.filter_cons]
      by_cases ha : a.1 = y <;> simp [ha, ih]
  · simp [h, find_filter_ne_gen m h]

private theorem inv_eq_prim {s : ScalarTy} {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.eq s) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word s a ∧ v2 = .word s b ∧
      out = .word .i1 (if s.clamp a == s.clamp b then 1#64 else 0#64) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_zext_i1_i8 {v out : Val} {h : Heap}
    (hop : evalPrimOp (.zext .i1 .i8) [v] h = some out) :
    ∃ a : BitVec 64, v = .word .i1 a ∧ out = .word .i8 (ScalarTy.i1.clamp a) := by
  cases v with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word sa a =>
    dsimp only [evalPrimOp] at hop
    split at hop <;> cases hop
    rename_i hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ⟨rfl, _⟩
    have hcl : ScalarTy.i8.clamp (ScalarTy.i1.clamp a) = ScalarTy.i1.clamp a := by
      unfold ScalarTy.clamp ScalarTy.mask64
      rw [BitVec.and_assoc]
      rfl
    rw [hcl]
    exact ⟨a, rfl, rfl⟩

private theorem clamp_i1_bool (c : Bool) :
    ScalarTy.i1.clamp (if c then 1#64 else 0#64) = (if c then 1#64 else 0#64) := by
  cases c <;> decide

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
      rw [clamp64]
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
      rw [clamp64]
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_band_s {s : ScalarTy} {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.band s) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word s a ∧ v2 = .word s b ∧ out = .word s (s.clamp (a &&& b)) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_bxor_s {s : ScalarTy} {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.bxor s) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word s a ∧ v2 = .word s b ∧ out = .word s (s.clamp (a ^^^ b)) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem inv_lshr_s {s : ScalarTy} {v1 v2 out : Val} {h : Heap}
    (hop : evalPrimOp (.lshr s) [v1, v2] h = some out) :
    ∃ a b : BitVec 64, v1 = .word s a ∧ v2 = .word s b ∧
      out = .word s (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64))) := by
  cases v1 with
  | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
  | word s1 a =>
    cases v2 with
    | ptr _ | imm _ | unit => simp [evalPrimOp] at hop
    | word s2 b =>
      dsimp only [evalPrimOp] at hop
      split at hop <;> cases hop
      rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; rcases hs with ⟨rfl, rfl⟩
      exact ⟨a, b, rfl, rfl, rfl⟩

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

/-! ## 2. Recognizer C1 Soundness (`kernighanDecl_refine`) -/

private theorem buildSwarPopcount64Body_zero {prog : ProgEnv} {nv0 xId accId : Nat}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {accVal : Val}
    (hxLt : xId < nv0) (haLt : accId < nv0)
    (hx : env.lookup? xId = some (.word .i64 0#64))
    (ha : env.lookup? accId = some accVal)
    (hwf : valWellFormed h accVal = true) (hQ : Q accVal h) :
    OmniEval prog env jps h (buildSwarPopcount64Body nv0 xId accId) Q := by
  unfold buildSwarPopcount64Body
  refine .letLit ?_
  have hx' : (env.bind nv0 (evalLit (.word .i64 0#64))).lookup? xId = some (.word .i64 0#64) := by
    rw [lookup_ne (Nat.ne_of_lt hxLt)]; exact hx
  have hz' : (env.bind nv0 (evalLit (.word .i64 0#64))).lookup? nv0 = some (.word .i64 0#64) := by
    simp [evalLit, lookup_self]
  have ha' : (env.bind nv0 (evalLit (.word .i64 0#64))).lookup? accId = some accVal := by
    rw [lookup_ne (Nat.ne_of_lt haLt)]; exact ha
  refine .guardTrue (by simp [evalGuard, hx', hz']) ?_
  exact .ret ha' hwf hQ

private theorem buildSwarPopcount64Body_nonzero {prog : ProgEnv} {nv0 xId accId : Nat}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {x acc : BitVec 64}
    (hxLt : xId < nv0) (haLt : accId < nv0)
    (hx : env.lookup? xId = some (.word .i64 x)) (hxNe : x ≠ 0#64)
    (ha : env.lookup? accId = some (.word .i64 acc))
    (hQ : Q (.word .i64 (acc + popcountSwar64 x)) h) :
    OmniEval prog env jps h (buildSwarPopcount64Body nv0 xId accId) Q := by
  unfold buildSwarPopcount64Body
  refine .letLit ?_
  have hx0 : (env.bind nv0 (evalLit (.word .i64 0#64))).lookup? xId = some (.word .i64 x) := by
    rw [lookup_ne (Nat.ne_of_lt hxLt)]; exact hx
  have hz0 : (env.bind nv0 (evalLit (.word .i64 0#64))).lookup? nv0 = some (.word .i64 0#64) := by
    simp [evalLit, lookup_self]
  have hgF : evalGuard (.wordEq .i64 xId nv0) (env.bind nv0 (evalLit (.word .i64 0#64))) h = some false := by
    simp [evalGuard, hx0, hz0, beq_eq_false_iff_ne.mpr hxNe]
  refine .guardFalse hgF ?_
  refine .letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit ?_)))))))
  generalize heC :
    (((((((((env.bind nv0 (evalLit (.word .i64 0#64))).bind
      (nv0 + 1) (evalLit (.word .i64 1#64))).bind
      (nv0 + 2) (evalLit (.word .i64 2#64))).bind
      (nv0 + 3) (evalLit (.word .i64 4#64))).bind
      (nv0 + 4) (evalLit (.word .i64 56#64))).bind
      (nv0 + 5) (evalLit (.word .i64 0x5555555555555555#64))).bind
      (nv0 + 6) (evalLit (.word .i64 0x3333333333333333#64))).bind
      (nv0 + 7) (evalLit (.word .i64 0x0F0F0F0F0F0F0F0F#64))).bind
      (nv0 + 8) (evalLit (.word .i64 0x0101010101010101#64))) = eC
  have hLkC :
      eC.lookup? xId = some (.word .i64 x) ∧
      eC.lookup? accId = some (.word .i64 acc) ∧
      eC.lookup? (nv0 + 1) = some (.word .i64 1#64) ∧
      eC.lookup? (nv0 + 2) = some (.word .i64 2#64) ∧
      eC.lookup? (nv0 + 3) = some (.word .i64 4#64) ∧
      eC.lookup? (nv0 + 4) = some (.word .i64 56#64) ∧
      eC.lookup? (nv0 + 5) = some (.word .i64 0x5555555555555555#64) ∧
      eC.lookup? (nv0 + 6) = some (.word .i64 0x3333333333333333#64) ∧
      eC.lookup? (nv0 + 7) = some (.word .i64 0x0F0F0F0F0F0F0F0F#64) ∧
      eC.lookup? (nv0 + 8) = some (.word .i64 0x0101010101010101#64) := by
    rw [← heC]; clear heC
    repeat' apply And.intro
    all_goals { peel_lk; first | simp only [lookup_self, evalLit, clamp64] | exact hx | exact ha }
  rcases hLkC with ⟨hcX, hcA, hc1, hc2, hc4, hc56, hm55, hm33, hm0F, hm01⟩
  let vt1 := x >>> 1
  let vt2 := vt1 &&& 0x5555555555555555#64
  let vx1 := x - vt2
  let vt3 := vx1 &&& 0x3333333333333333#64
  let vt4 := vx1 >>> 2
  let vt5 := vt4 &&& 0x3333333333333333#64
  let vx2 := vt3 + vt5
  have hop9 : evalPrimOp (.lshr .i64) [.word .i64 x, .word .i64 1#64] h = some (.word .i64 vt1) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt1]
  have hop10 : evalPrimOp (.band .i64) [.word .i64 vt1, .word .i64 0x5555555555555555#64] h = some (.word .i64 vt2) := by
    simp [evalPrimOp, vt2]
  have hop11 : evalPrimOp (.sub .i64) [.word .i64 x, .word .i64 vt2] h = some (.word .i64 vx1) := by
    simp [evalPrimOp, vx1]
  have hop12 : evalPrimOp (.band .i64) [.word .i64 vx1, .word .i64 0x3333333333333333#64] h = some (.word .i64 vt3) := by
    simp [evalPrimOp, vt3]
  have hop13 : evalPrimOp (.lshr .i64) [.word .i64 vx1, .word .i64 2#64] h = some (.word .i64 vt4) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt4]
  have hop14 : evalPrimOp (.band .i64) [.word .i64 vt4, .word .i64 0x3333333333333333#64] h = some (.word .i64 vt5) := by
    simp [evalPrimOp, vt5]
  have hop15 : evalPrimOp (.add .i64) [.word .i64 vt3, .word .i64 vt5] h = some (.word .i64 vx2) := by
    simp [evalPrimOp, vx2]
  refine .letOp (mapM2 hcX hc1) hop9 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm55)) hop10 ?_
  refine .letOp (mapM2 (by peel_lk; exact hcX) (lookup_self ..)) hop11 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm33)) hop12 ?_
  refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (by peel_lk; exact hc2)) hop13 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm33)) hop14 ?_
  refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..)) hop15 ?_
  generalize heM :
    (((((((eC.bind (nv0 + 9) (.word .i64 vt1)).bind (nv0 + 10) (.word .i64 vt2)).bind
      (nv0 + 11) (.word .i64 vx1)).bind (nv0 + 12) (.word .i64 vt3)).bind
      (nv0 + 13) (.word .i64 vt4)).bind (nv0 + 14) (.word .i64 vt5)).bind
      (nv0 + 15) (.word .i64 vx2)) = eM
  have hLkM :
      eM.lookup? accId = some (.word .i64 acc) ∧
      eM.lookup? (nv0 + 3) = some (.word .i64 4#64) ∧
      eM.lookup? (nv0 + 4) = some (.word .i64 56#64) ∧
      eM.lookup? (nv0 + 7) = some (.word .i64 0x0F0F0F0F0F0F0F0F#64) ∧
      eM.lookup? (nv0 + 8) = some (.word .i64 0x0101010101010101#64) ∧
      eM.lookup? (nv0 + 15) = some (.word .i64 vx2) := by
    rw [← heM]; clear heM
    repeat' apply And.intro
    all_goals { peel_lk; first | exact lookup_self _ _ _ | exact hcA | exact hc4 | exact hc56 | exact hm0F | exact hm01 }
  rcases hLkM with ⟨hmA, hm4, hm56, hm0F', hm01', hmx2⟩
  let vt6 := vx2 >>> 4
  let vt7 := vx2 + vt6
  let vx3 := vt7 &&& 0x0F0F0F0F0F0F0F0F#64
  let vt8 := vx3 * 0x0101010101010101#64
  let vpc := vt8 >>> 56
  have hop16 : evalPrimOp (.lshr .i64) [.word .i64 vx2, .word .i64 4#64] h = some (.word .i64 vt6) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt6]
  have hop17 : evalPrimOp (.add .i64) [.word .i64 vx2, .word .i64 vt6] h = some (.word .i64 vt7) := by
    simp [evalPrimOp, vt7]
  have hop18 : evalPrimOp (.band .i64) [.word .i64 vt7, .word .i64 0x0F0F0F0F0F0F0F0F#64] h = some (.word .i64 vx3) := by
    simp [evalPrimOp, vx3]
  have hop19 : evalPrimOp (.mul .i64) [.word .i64 vx3, .word .i64 0x0101010101010101#64] h = some (.word .i64 vt8) := by
    simp [evalPrimOp, vt8]
  have hop20 : evalPrimOp (.lshr .i64) [.word .i64 vt8, .word .i64 56#64] h = some (.word .i64 vpc) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vpc]
  have hpcEq : vpc = popcountSwar64 x := rfl
  have hop21 : evalPrimOp (.add .i64) [.word .i64 acc, .word .i64 vpc] h =
      some (.word .i64 (acc + popcountSwar64 x)) := by
    rw [hpcEq]; simp [evalPrimOp]
  refine .letOp (mapM2 hmx2 hm4) hop16 ?_
  refine .letOp (mapM2 (by peel_lk; exact hmx2) (lookup_self ..)) hop17 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm0F')) hop18 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm01')) hop19 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm56)) hop20 ?_
  refine .letOp (mapM2 (by peel_lk; exact hmA) (lookup_self ..)) hop21 ?_
  exact .ret (lookup_self ..) rfl hQ

private theorem wrapKernLits_inv {prog : ProgEnv} {xId accId : VarId}
    {lits : List (VarId × BitVec 64)} {m mOut : LitMap64} {afterPre : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hApp : applyKernPreLits xId accId m lits = some mOut)
    (hLits : ∀ v bv, lookupLit64? m v = some bv → env.lookup? v = some (.word .i64 bv))
    (hEv : OmniEval prog env jps h (wrapKernLits lits afterPre) Q) :
    ∃ envPre,
      envPre.lookup? xId = env.lookup? xId ∧
      envPre.lookup? accId = env.lookup? accId ∧
      (∀ v bv, lookupLit64? mOut v = some bv → envPre.lookup? v = some (.word .i64 bv)) ∧
      OmniEval prog envPre jps h afterPre Q := by
  induction lits generalizing m env with
  | nil =>
    simp only [applyKernPreLits, Option.some.injEq] at hApp; subst hApp
    exact ⟨env, rfl, rfl, hLits, hEv⟩
  | cons hd tl ih =>
    rcases hd with ⟨dst, bv⟩
    simp only [applyKernPreLits] at hApp
    split at hApp; · cases hApp
    rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    cases hEv with
    | letLit hk =>
      have hLits' : ∀ v bv', lookupLit64? (bindLit64 m dst bv) v = some bv' →
          (env.bind dst (evalLit (.word .i64 bv))).lookup? v = some (.word .i64 bv') := by
        intro v bv' hl
        rw [lookupLit64_bind] at hl
        rw [lookup_bind]
        by_cases hv : v = dst
        · simp [hv, evalLit] at hl ⊢; rw [hl]
        · simp [hv] at hl ⊢; exact hLits v bv' hl
      obtain ⟨envPre, hxE, haE, hLO, hEO⟩ := ih hApp hLits' hk
      refine ⟨envPre, ?_, ?_, hLO, hEO⟩
      · rw [hxE, lookup_ne (Ne.symm hne.1)]
      · rw [haE, lookup_ne (Ne.symm hne.2)]

private structure KernStateInv (x : BitVec 64) (origAcc : Option Val) (xId accId : VarId)
    (st : KernState) (env : VarEnv) : Prop where
  hx : env.lookup? xId = some (.word .i64 x)
  ha : env.lookup? accId = origAcc
  hlits : ∀ v bv, lookupLit64? st.lits v = some bv → env.lookup? v = some (.word .i64 bv)
  hxm1 : ∀ v, st.xm1Vars.contains v = true → env.lookup? v = some (.word .i64 (x - 1#64))
  hxn : ∀ v, st.xNexts.contains v = true → env.lookup? v = some (.word .i64 (x &&& (x - 1#64)))
  han : ∀ v, st.accNexts.contains v = true →
    ∃ acc, origAcc = some (.word .i64 acc) ∧ env.lookup? v = some (.word .i64 (acc + 1#64))

private theorem contains_filter_ne {l : List VarId} {dst v : VarId} (hne : v ≠ dst) :
    (l.filter (· != dst)).contains v = l.contains v := by
  simp only [List.contains_eq_mem, List.mem_filter, bne_iff_ne]
  by_cases hm : v ∈ l <;> simp [hm, hne]

private theorem contains_cons_filter {l : List VarId} {dst v : VarId} :
    (dst :: l.filter (· != dst)).contains v = true ↔ (v = dst ∨ (l.contains v = true ∧ v ≠ dst)) := by
  simp only [List.contains_eq_mem, List.mem_cons, List.mem_filter, bne_iff_ne, decide_eq_true_eq]

private theorem rebuildKernSteps_inv {prog : ProgEnv} {xId accId : VarId} {x : BitVec 64}
    {origAcc : Option Val} {steps : List KernBind} {st stEnd : KernState} {k : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hVal : validateKernSteps xId accId st steps = some stEnd)
    (hInv : KernStateInv x origAcc xId accId st env)
    (hEv : OmniEval prog env jps h (rebuildKernSteps xId accId steps k) Q) :
    ∃ envEnd, KernStateInv x origAcc xId accId stEnd envEnd ∧ OmniEval prog envEnd jps h k Q := by
  induction steps generalizing st env with
  | nil =>
    simp only [validateKernSteps, Option.some.injEq] at hVal; subst hVal
    exact ⟨env, hInv, hEv⟩
  | cons b rest ih =>
    simp only [validateKernSteps, Option.bind_eq_bind] at hVal
    cases hStep : stepKernState xId accId st b with
    | none => simp [hStep] at hVal
    | some st' =>
      simp only [hStep, Option.bind_some] at hVal
      cases b with
      | lit64 dst bv =>
        simp only [stepKernState] at hStep
        split at hStep; · cases hStep
        rename_i hne; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
        cases hEv with
        | letLit hk =>
          refine ih hVal ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hk
          · rw [lookup_ne (Ne.symm hne.1)]; exact hInv.hx
          · rw [lookup_ne (Ne.symm hne.2)]; exact hInv.ha
          · intro v bv' hl; rw [lookupLit64_bind] at hl; rw [lookup_bind]
            by_cases hv : v = dst
            · simp [hv, evalLit] at hl ⊢; rw [hl]
            · simp [hv] at hl ⊢; exact hInv.hlits v bv' hl
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxm1 v hv
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv
      | subX1 dst oneV =>
        simp only [stepKernState] at hStep
        split at hStep; · cases hStep
        rename_i hcond; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hcond
        rcases hcond with ⟨⟨hneX, hneA⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
          rw [hInv.hx] at hv1; rw [hInv.hlits oneV 1#64 hone] at hv2
          cases hv1; cases hv2
          obtain ⟨_, _, h1, h2, hout⟩ := inv_sub64 hop
          cases word_val_inj h1; cases word_val_inj h2; subst hout
          refine ih hVal ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hk
          · rw [lookup_ne (Ne.symm hneX)]; exact hInv.hx
          · rw [lookup_ne (Ne.symm hneA)]; exact hInv.ha
          · intro v bv' hl; rw [lookupLit64_erase] at hl; by_cases hv : v = dst
            · simp [hv] at hl
            · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv' hl
          · intro v hv; rw [contains_cons_filter] at hv
            rcases hv with rfl | ⟨hv', hvne⟩
            · exact lookup_self ..
            · rw [lookup_ne hvne]; exact hInv.hxm1 v hv'
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv
      | andXm1 dst xm1V xLeft =>
        simp only [stepKernState] at hStep
        split at hStep; · cases hStep
        rename_i hcond; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hcond
        rcases hcond with ⟨⟨hneX, hneA⟩, hxm1B⟩
        have hxm1Mem : st.xm1Vars.contains xm1V = true := bool_true_of_not_false hxm1B
        cases hEv with
        | letOp hm hop hk =>
          have hk' : OmniEval prog (env.bind dst (.word .i64 (x &&& (x - 1#64)))) jps h
              (rebuildKernSteps xId accId rest k) Q := by
            cases xLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hxm1 xm1V hxm1Mem] at hv1; rw [hInv.hx] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_band_s hop
              cases word_val_inj h1; cases word_val_inj h2
              rw [clamp64, BitVec.and_comm] at hout; rwa [hout] at hk
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hx] at hv1; rw [hInv.hxm1 xm1V hxm1Mem] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_band_s hop
              cases word_val_inj h1; cases word_val_inj h2
              rw [clamp64] at hout; rwa [hout] at hk
          refine ih hVal ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hk'
          · rw [lookup_ne (Ne.symm hneX)]; exact hInv.hx
          · rw [lookup_ne (Ne.symm hneA)]; exact hInv.ha
          · intro v bv' hl; rw [lookupLit64_erase] at hl; by_cases hv : v = dst
            · simp [hv] at hl
            · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv' hl
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxm1 v hv
          · intro v hv; rw [contains_cons_filter] at hv
            rcases hv with rfl | ⟨hv', hvne⟩
            · exact lookup_self ..
            · rw [lookup_ne hvne]; exact hInv.hxn v hv'
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv
      | addAcc1 dst oneV accLeft =>
        simp only [stepKernState] at hStep
        split at hStep; · cases hStep
        rename_i hcond; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hcond
        rcases hcond with ⟨⟨hneX, hneA⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨acc, hOrigEq, hk'⟩ : ∃ acc : BitVec 64,
              origAcc = some (.word .i64 acc) ∧
              OmniEval prog (env.bind dst (.word .i64 (acc + 1#64))) jps h
                (rebuildKernSteps xId accId rest k) Q := by
            cases accLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv1; cases hv1
              obtain ⟨_, acc, h1Eq, h2Eq, hout⟩ := inv_add64 hop
              cases word_val_inj h1Eq; subst h2Eq
              rw [BitVec.add_comm 1#64 acc] at hout; rw [hout] at hk
              exact ⟨acc, hInv.ha.symm.trans hv2, hk⟩
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
              obtain ⟨acc, _, h1Eq, h2Eq, hout⟩ := inv_add64 hop
              subst h1Eq; cases word_val_inj h2Eq
              rw [hout] at hk
              exact ⟨acc, hInv.ha.symm.trans hv1, hk⟩
          refine ih hVal ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hk'
          · rw [lookup_ne (Ne.symm hneX)]; exact hInv.hx
          · rw [lookup_ne (Ne.symm hneA)]; exact hInv.ha
          · intro v bv' hl; rw [lookupLit64_erase] at hl; by_cases hv : v = dst
            · simp [hv] at hl
            · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv' hl
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxm1 v hv
          · intro v hv; have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
            rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
          · intro v hv; rw [contains_cons_filter] at hv
            rcases hv with rfl | ⟨hv', hvne⟩
            · exact ⟨acc, hOrigEq, lookup_self ..⟩
            · rw [lookup_ne hvne]; exact hInv.han v hv'

private theorem kern_peel {progR : ProgEnv} {d : Decl} {cert : KernighanCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validKernCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildKernBody d.name cert)
    (hER : OmniEval progR env jps h d.body Q) :
    (cert.xId < d.maxVar + 1 ∧ cert.accId < d.maxVar + 1) ∧
    ((∃ accVal,
        env.lookup? cert.xId = some (.word .i64 0#64) ∧
        env.lookup? cert.accId = some accVal ∧
        valWellFormed h accVal = true ∧ Q accVal h) ∨
     (∃ (x acc : BitVec 64) (calleeEnv : VarEnv) (Qmid : Val → Heap → Prop),
        x ≠ 0#64 ∧
        env.lookup? cert.xId = some (.word .i64 x) ∧
        env.lookup? cert.accId = some (.word .i64 acc) ∧
        calleeEnv.lookup? cert.xId = some (.word .i64 (x &&& (x - 1#64))) ∧
        calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) ∧
        OmniEval progR calleeEnv [] h d.body Qmid ∧
        (∀ w, Qmid (.word .i64 w) h → Q (.word .i64 w) h))) := by
  unfold validKernCert at hValid
  split at hValid; · cases hValid
  rename_i hRetMax
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
    Classical.not_not] at hRetMax
  cases hParams : d.params with
  | nil => simp [hParams] at hValid
  | cons p0 ps =>
    cases ps with
    | nil => simp [hParams] at hValid
    | cons p1 ps2 =>
      cases ps2 with
      | cons _ _ => simp [hParams] at hValid
      | nil =>
        simp only [hParams] at hValid
        try dsimp only at hValid
        split at hValid; · cases hValid
        rename_i hpOk
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hpOk
        rcases hpOk with ⟨⟨_, _⟩, hpNe⟩
        have hpm : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                    else cert.xId == p1.id && cert.accId == p0.id) = true := by
          cases hb : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                      else cert.xId == p1.id && cert.accId == p0.id)
          · simp [hb] at hValid
          · rfl
        simp only [hpm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
        have hBounds : (cert.xId : Nat) < d.maxVar + 1 ∧ (cert.accId : Nat) < d.maxVar + 1 := by
          have hp0Le : (p0.id : Nat) ≤ d.maxVar := by
            unfold Decl.maxVar; rw [hParams]; dsimp [List.foldl]
            exact Nat.le_trans (Nat.le_trans (Nat.le_max_right 0 _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
          have hp1Le : (p1.id : Nat) ≤ d.maxVar := by
            unfold Decl.maxVar; rw [hParams]; dsimp [List.foldl]
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          cases hf : cert.xFirst <;>
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpm
          · rw [hpm.1, hpm.2]; exact ⟨Nat.lt_succ_of_le hp1Le, Nat.lt_succ_of_le hp0Le⟩
          · rw [hpm.1, hpm.2]; exact ⟨Nat.lt_succ_of_le hp0Le, Nat.lt_succ_of_le hp1Le⟩
        refine ⟨hBounds, ?_⟩
        cases hApp : applyKernPreLits cert.xId cert.accId [] cert.preLits with
        | none => simp [hApp] at hValid
        | some preMap =>
          simp only [hApp] at hValid
          rw [hBody] at hER
          unfold rebuildKernBody at hER
          obtain ⟨envPre, hxPre, haPre, hLPre, hAfter⟩ :=
            wrapKernLits_inv hApp (fun v bv h => by simp [lookupLit64?] at h) hER
          let callArgs := if cert.xFirst then [cert.xNext, cert.accNext] else [cert.accNext, cert.xNext]
          let stepCode :=
            rebuildKernSteps cert.xId cert.accId cert.steps
              (.call cert.callDst (.scalar .i64) d.name callArgs (.ret cert.callDst))
          have hFinishStep : ∀ (x : BitVec 64) (hl : LitMap64) (envHdr : VarEnv),
              validateKernSteps cert.xId cert.accId ⟨hl, [], [], []⟩ cert.steps ≠ none →
              (match validateKernSteps cert.xId cert.accId ⟨hl, [], [], []⟩ cert.steps with
               | none => false
               | some stEnd => stEnd.xNexts.contains cert.xNext && stEnd.accNexts.contains cert.accNext) = true →
              envHdr.lookup? cert.xId = some (.word .i64 x) →
              envHdr.lookup? cert.accId = env.lookup? cert.accId →
              (∀ v bv, lookupLit64? hl v = some bv → envHdr.lookup? v = some (.word .i64 bv)) →
              OmniEval progR envHdr jps h stepCode Q →
              ∃ (acc : BitVec 64) (calleeEnv : VarEnv) (Qmid : Val → Heap → Prop),
                env.lookup? cert.accId = some (.word .i64 acc) ∧
                calleeEnv.lookup? cert.xId = some (.word .i64 (x &&& (x - 1#64))) ∧
                calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) ∧
                OmniEval progR calleeEnv [] h d.body Qmid ∧
                (∀ w, Qmid (.word .i64 w) h → Q (.word .i64 w) h) := by
            intro x hl envHdr _ hStepsOk hxH haH hLH hEvStep
            cases hVS : validateKernSteps cert.xId cert.accId ⟨hl, [], [], []⟩ cert.steps with
            | none => simp [hVS] at hStepsOk
            | some stEnd =>
              simp only [hVS, Bool.and_eq_true] at hStepsOk
              have hInv0 : KernStateInv x (env.lookup? cert.accId) cert.xId cert.accId ⟨hl, [], [], []⟩ envHdr :=
                ⟨hxH, haH, hLH, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
              obtain ⟨envEnd, hInvEnd, hEvCall⟩ := rebuildKernSteps_inv hVS hInv0 hEvStep
              have hxn := hInvEnd.hxn cert.xNext hStepsOk.1
              obtain ⟨acc, hAccOrig, han⟩ := hInvEnd.han cert.accNext hStepsOk.2
              cases hEvCall with
              | callExtern _ hnone _ _ => rw [hfindD] at hnone; cases hnone
              | @callInternal _ _ _ _ _ _ _ _ _ calleeEnv _ _ Qmid hargs hfind hbind hCallee hCont =>
                rw [hfindD] at hfind; injection hfind with hdEq; subst hdEq
                have hCalleeLk :
                    calleeEnv.lookup? cert.xId = some (.word .i64 (x &&& (x - 1#64))) ∧
                    calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) := by
                  rw [hParams] at hbind
                  cases hf : cert.xFirst <;>
                    simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpm <;>
                    dsimp only [callArgs] at hargs <;>
                    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hargs
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hargs
                    rw [han] at hv1; rw [hxn] at hv2; cases hv1; cases hv2
                    simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
                    rw [hpm.1, hpm.2]
                    exact ⟨lookup_self .., by rw [lookup_ne hpNe]; exact lookup_self ..⟩
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hargs
                    rw [hxn] at hv1; rw [han] at hv2; cases hv1; cases hv2
                    simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
                    rw [hpm.1, hpm.2]
                    exact ⟨by rw [lookup_ne hpNe]; exact lookup_self .., lookup_self ..⟩
                refine ⟨acc, calleeEnv, Qmid, hAccOrig, hCalleeLk.1, hCalleeLk.2, hCallee, ?_⟩
                intro w hQw
                have hRet := hCont (.word .i64 w) h hQw
                cases hRet with
                | ret hlk _ hQ' =>
                  rw [lookup_self] at hlk; injection hlk with hw; rw [hw]; exact hQ'
          cases hHdr : cert.header with
          | guardNonZero =>
            simp only [hHdr, Option.bind_eq_bind, Option.bind_some] at hValid hAfter
            cases hAfter with
            | guardFalse hg hRet =>
              obtain ⟨x, hxP, hRes⟩ := inv_guard_nonZero64 hg
              have hx0 : x = 0#64 := bne_eq_false_iff_eq.mp hRes.symm
              subst hx0
              cases hRet with
              | ret hlk hwf hQ =>
                rw [hxPre] at hxP; rw [haPre] at hlk
                exact Or.inl ⟨_, hxP, hlk, hwf, hQ⟩
            | guardTrue hg hStep =>
              obtain ⟨x, hxP, hRes⟩ := inv_guard_nonZero64 hg
              have hxNe : x ≠ 0#64 := bne_iff_ne.mp hRes.symm
              rw [hxPre] at hxP
              have hStep' : OmniEval progR envPre jps h stepCode Q := hStep
              cases hVS : validateKernSteps cert.xId cert.accId ⟨preMap, [], [], []⟩ cert.steps with
              | none => simp [hVS] at hValid
              | some stEnd =>
                obtain ⟨acc, cEnv, Qm, hAccO, hcX, hcA, hCal, hK⟩ :=
                  hFinishStep x preMap envPre (by simp [hVS]) (by simpa [hVS] using hValid)
                    (by rw [hxPre]; exact hxP) haPre hLPre hStep'
                exact Or.inr ⟨x, acc, cEnv, Qm, hxNe, hxP, hAccO, hcX, hcA, hCal, hK⟩
          | guardEqZero zV xLeft =>
            simp only [hHdr, Option.bind_eq_bind] at hValid hAfter
            cases hz0B : (lookupLit64? preMap zV == some 0#64)
            · simp [hz0B] at hValid
            simp only [hz0B, ↓reduceIte, Option.bind_some] at hValid
            have hz0Lit : lookupLit64? preMap zV = some 0#64 := beq_iff_eq.mp hz0B
            have hzPre := hLPre zV 0#64 hz0Lit
            cases hAfter with
            | guardTrue hg hRet =>
              obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
              have hxP : envPre.lookup? cert.xId = some (.word .i64 0#64) := by
                cases xLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
                · rw [hzPre] at hva; have he0 := some_word_inj hva; subst he0
                  have he : 0#64 = vb := beq_iff_eq.mp hRes.symm; subst he; exact hvb
                · rw [hzPre] at hvb; have he0 := some_word_inj hvb; subst he0
                  have he : va = 0#64 := beq_iff_eq.mp hRes.symm; subst he; exact hva
              cases hRet with
              | ret hlk hwf hQ =>
                rw [hxPre] at hxP; rw [haPre] at hlk
                exact Or.inl ⟨_, hxP, hlk, hwf, hQ⟩
            | guardFalse hg hStep =>
              obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
              obtain ⟨x, hxP, hxNe⟩ : ∃ x, envPre.lookup? cert.xId = some (.word .i64 x) ∧ x ≠ 0#64 := by
                cases xLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
                · rw [hzPre] at hva; have he0 := some_word_inj hva; subst he0
                  exact ⟨vb, hvb, fun h0 => by subst h0; simp at hRes⟩
                · rw [hzPre] at hvb; have he0 := some_word_inj hvb; subst he0
                  exact ⟨va, hva, beq_eq_false_iff_ne.mp hRes.symm⟩
              have hxOrig : env.lookup? cert.xId = some (.word .i64 x) := by rw [← hxPre]; exact hxP
              cases hVS : validateKernSteps cert.xId cert.accId ⟨preMap, [], [], []⟩ cert.steps with
              | none => simp [hVS] at hValid
              | some stEnd =>
                obtain ⟨acc, cEnv, Qm, hAccO, hcX, hcA, hCal, hK⟩ :=
                  hFinishStep x preMap envPre (by simp [hVS]) (by simpa [hVS] using hValid)
                    hxP haPre hLPre hStep
                exact Or.inr ⟨x, acc, cEnv, Qm, hxNe, hxOrig, hAccO, hcX, hcA, hCal, hK⟩
          | casesEqZero cmpV flagV zV xLeft stepFirst =>
            simp only [hHdr, Option.bind_eq_bind] at hValid hAfter
            cases hHdrB : (cmpV != cert.xId && cmpV != cert.accId &&
                           flagV != cert.xId && flagV != cert.accId &&
                           cmpV != flagV && lookupLit64? preMap zV == some 0#64)
            · simp [hHdrB] at hValid
            simp only [hHdrB, ↓reduceIte, Option.bind_some] at hValid
            have hHdrCond := hHdrB
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hHdrCond
            rcases hHdrCond with ⟨⟨⟨⟨⟨hcx, hca⟩, hfx⟩, hfa⟩, hcf⟩, hz0Lit⟩
            have hzPre := hLPre zV 0#64 hz0Lit
            cases hAfter with
            | @letOp _ _ _ _ _ _ _ _ vCmp _ _ hm1 hop1 hk1 =>
              obtain ⟨x, hxP, hvCmp⟩ :
                  ∃ x : BitVec 64, envPre.lookup? cert.xId = some (.word .i64 x) ∧
                    vCmp = .word .i1 (if x == 0#64 then 1#64 else 0#64) := by
                cases xLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                  obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim hop1
                  simp only [clamp64]
                  rw [hzPre] at hv1; have ha0 := some_word_inj hv1; subst ha0
                  refine ⟨b, hv2, ?_⟩
                  have hcomm : (0#64 == b) = (b == 0#64) := by
                    cases hb0 : (b == 0#64)
                    · exact beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hb0))
                    · exact beq_iff_eq.mpr (beq_iff_eq.mp hb0).symm
                  rw [hcomm]
                · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                  obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim hop1
                  simp only [clamp64]
                  rw [hzPre] at hv2; have hb0 := some_word_inj hv2; subst hb0
                  exact ⟨a, hv1, rfl⟩
              rw [hvCmp] at hk1
              cases hk1 with
              | letOp hm2 hop2 hk2 =>
                obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm2
                rw [lookup_self] at hvc; cases hvc
                obtain ⟨_, h1, rfl⟩ := inv_zext_i1_i8 hop2; cases word_val_inj h1
                rw [clamp_i1_bool (x == 0#64)] at hk2
                cases hk2 with
                | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                  rw [lookup_self] at hsc; injection hsc with hsc'; subst hsc'
                  by_cases hx0 : x = 0#64
                  · subst hx0; simp only [beq_self_eq_true, ↓reduceIte] at hmc
                    have hmcEq : env' = (envPre.bind cmpV (.word .i1 1#64)).bind flagV (.word .i8 1#64) ∧
                        branch = Code.ret cert.accId := by
                      have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                      have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                      have he11 : (Val.word .i8 1#64 == Val.word .i8 1#64) = true := by decide
                      have he01 : (Val.word .i8 0#64 == Val.word .i8 1#64) = false := by decide
                      cases stepFirst <;>
                        simp [matchCases, Lit.normalized, evalLit, hcl0, hcl1, he11, he01] at hmc <;>
                        exact ⟨hmc.1.symm, hmc.2.symm⟩
                    rcases hmcEq with ⟨rfl, rfl⟩
                    cases hbr with
                    | ret hlk hwf hQ =>
                      rw [lookup_ne (Ne.symm hfa), lookup_ne (Ne.symm hca), haPre] at hlk
                      rw [hxPre] at hxP
                      exact Or.inl ⟨_, hxP, hlk, hwf, hQ⟩
                  · simp only [beq_eq_false_iff_ne.mpr hx0, Bool.false_eq_true, ↓reduceIte] at hmc
                    let envHdr := (envPre.bind cmpV (.word .i1 0#64)).bind flagV (.word .i8 0#64)
                    have hmcEq : env' = envHdr ∧ branch = stepCode := by
                      have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                      have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                      have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
                      have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
                      cases stepFirst <;>
                        simp [matchCases, Lit.normalized, evalLit, hcl0, hcl1, he00, he10] at hmc <;>
                        exact ⟨hmc.1.symm, hmc.2.symm⟩
                    rcases hmcEq with ⟨rfl, rfl⟩
                    let hl := eraseLit64 (eraseLit64 preMap cmpV) flagV
                    have hxH : envHdr.lookup? cert.xId = some (.word .i64 x) := by
                      dsimp [envHdr]; rw [lookup_ne (Ne.symm hfx), lookup_ne (Ne.symm hcx)]; exact hxP
                    have haH : envHdr.lookup? cert.accId = env.lookup? cert.accId := by
                      dsimp [envHdr]; rw [lookup_ne (Ne.symm hfa), lookup_ne (Ne.symm hca)]; exact haPre
                    have hLH : ∀ v bv, lookupLit64? hl v = some bv → envHdr.lookup? v = some (.word .i64 bv) := by
                      intro v bv hll
                      dsimp [hl] at hll
                      rw [lookupLit64_erase, lookupLit64_erase] at hll
                      by_cases hvf : v = flagV; · simp [hvf] at hll
                      by_cases hvc : v = cmpV; · simp [hvc] at hll
                      simp only [hvf, hvc, ↓reduceIte] at hll
                      dsimp [envHdr]; rw [lookup_ne hvf, lookup_ne hvc]; exact hLPre v bv hll
                    have hxOrig : env.lookup? cert.xId = some (.word .i64 x) := by rw [← hxPre]; exact hxP
                    cases hVS : validateKernSteps cert.xId cert.accId ⟨hl, [], [], []⟩ cert.steps with
                    | none => simp [hl, hVS] at hValid
                    | some stEnd =>
                      obtain ⟨acc, cEnv, Qm, hAccO, hcX, hcA, hCal, hK⟩ :=
                        hFinishStep x hl envHdr (by simp [hVS]) (by simpa [hl, hVS] using hValid)
                          hxH haH hLH hbr
                      exact Or.inr ⟨x, acc, cEnv, Qm, hx0, hxOrig, hAccO, hcX, hcA, hCal, hK⟩

private theorem kern_eval_word {progR : ProgEnv} {d : Decl} {cert : KernighanCert} {h : Heap}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validKernCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildKernBody d.name cert) :
    ∀ (n : Nat) {env : VarEnv} {jps : JPEnv} {Q : Val → Heap → Prop} (x acc : BitVec 64),
      popSum64 x.toNat ≤ n →
      env.lookup? cert.xId = some (.word .i64 x) →
      env.lookup? cert.accId = some (.word .i64 acc) →
      OmniEval progR env jps h d.body Q →
      Q (.word .i64 (acc + popcountSwar64 x)) h
  | 0, env, jps, Q, x, acc, hle, hx, ha, hER => by
    obtain ⟨_, hCases⟩ := kern_peel hfindD hValid hBody hER
    rcases hCases with ⟨accVal, hx0, ha0, _, hQ⟩ | ⟨x', _, _, _, hxNe, hx', _, _, _, _, _⟩
    · rw [hx] at hx0; cases some_word_inj hx0
      rw [ha] at ha0; injection ha0 with haEq; subst haEq
      rw [popcountSwar64_zero, BitVec.add_zero]; exact hQ
    · rw [hx] at hx'; cases some_word_inj hx'
      have hpos := popSum64_pos_of_ne_zero hxNe; omega
  | n + 1, env, jps, Q, x, acc, hle, hx, ha, hER => by
    obtain ⟨_, hCases⟩ := kern_peel hfindD hValid hBody hER
    rcases hCases with ⟨accVal, hx0, ha0, _, hQ⟩ | ⟨x', acc', cEnv, Qm, hxNe, hx', ha', hcX, hcA, hCal, hK⟩
    · rw [hx] at hx0; cases some_word_inj hx0
      rw [ha] at ha0; injection ha0 with haEq; subst haEq
      rw [popcountSwar64_zero, BitVec.add_zero]; exact hQ
    · rw [hx] at hx'; cases some_word_inj hx'
      rw [ha] at ha'; cases some_word_inj ha'
      have hDec := popSum64_kernighan_dec hxNe
      have hSub := kern_eval_word hfindD hValid hBody n (x &&& (x - 1#64)) (acc + 1#64)
        (by omega) hcX hcA hCal
      have hStep := popcountSwar64_kernighan_step hxNe
      have hAdd : (acc + 1#64) + popcountSwar64 (x &&& (x - 1#64)) = acc + popcountSwar64 x := by
        rw [BitVec.add_assoc, BitVec.add_comm 1#64 _, hStep]
      rw [hAdd] at hSub
      exact hK _ hSub

/-- **`OmniEval` Refinement for `matchKernighanDecl?`**:
replaces any certified self-tail-recursive Kernighan bit-clear declaration with the guarded
12-op branchless 64-bit SWAR popcount body (`0` loops, `0` calls). -/
theorem kernighanDecl_refine {progR progO : ProgEnv} {d : Decl} {cert : KernighanCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hm : matchKernighanDecl? d = some cert)
    (hER : OmniEval progR env jps h d.body Q) :
    OmniEval progO env jps h (buildSwarPopcount64Body (d.maxVar + 1) cert.xId cert.accId) Q := by
  unfold matchKernighanDecl? at hm
  cases hex : extractKernCert? d with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    have hBody := Code.exactEq_sound _ _ hOk.2
    obtain ⟨⟨hxLt, haLt⟩, hCases⟩ := kern_peel hfindD hOk.1 hBody hER
    rcases hCases with ⟨accVal, hx0, ha0, hwf, hQ⟩ | ⟨x, acc, _, _, hxNe, hx, ha, _, _, _, _⟩
    · exact buildSwarPopcount64Body_zero hxLt haLt hx0 ha0 hwf hQ
    · have hQ := kern_eval_word hfindD hOk.1 hBody (popSum64 x.toNat) x acc (Nat.le_refl _) hx ha hER
      exact buildSwarPopcount64Body_nonzero hxLt haLt hx hxNe ha hQ

/-! ## 3. Recognizer C1b Soundness (`ctzDecl_refine` + `false_goal_ctz_zero_diverges`) -/

private theorem buildSwarCtz64Body_odd {prog : ProgEnv} {nv0 xId accId : Nat} {nj0 : JoinPointId}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {x : BitVec 64} {accVal : Val}
    (hxLt : xId < nv0) (haLt : accId < nv0)
    (hx : env.lookup? xId = some (.word .i64 x)) (hodd : x &&& 1#64 ≠ 0#64)
    (ha : env.lookup? accId = some accVal)
    (hwf : valWellFormed h accVal = true) (hQ : Q accVal h) :
    OmniEval prog env jps h (buildSwarCtz64Body nv0 nj0 xId accId) Q := by
  have hxNe : x ≠ 0#64 := fun h0 => hodd (by subst h0; rfl)
  unfold buildSwarCtz64Body
  refine .guardTrue (by simp [evalGuard, hx, bne_iff_ne.mpr hxNe]) ?_
  refine .letLit ?_
  have hx0 : (env.bind nv0 (evalLit (.word .i64 1#64))).lookup? xId = some (.word .i64 x) := by
    rw [lookup_ne (Nat.ne_of_lt hxLt)]; exact hx
  have hc1 : (env.bind nv0 (evalLit (.word .i64 1#64))).lookup? nv0 = some (.word .i64 1#64) := by
    simp [evalLit, lookup_self]
  have hopB : evalPrimOp (.band .i64) [.word .i64 x, .word .i64 1#64] h = some (.word .i64 (x &&& 1#64)) := by
    simp [evalPrimOp]
  refine .letOp (mapM2 hx0 hc1) hopB ?_
  have hlsb : (((env.bind nv0 (evalLit (.word .i64 1#64))).bind (nv0 + 1) (.word .i64 (x &&& 1#64)))).lookup? (nv0 + 1) =
      some (.word .i64 (x &&& 1#64)) := lookup_self ..
  have ha1 : (((env.bind nv0 (evalLit (.word .i64 1#64))).bind (nv0 + 1) (.word .i64 (x &&& 1#64)))).lookup? accId =
      some accVal := by
    peel_lk; exact ha
  refine .guardTrue (by simp [evalGuard, hlsb, bne_iff_ne.mpr hodd]) ?_
  exact .ret ha1 hwf hQ

private theorem buildSwarCtz64Body_even {prog : ProgEnv} {nv0 xId accId : Nat} {nj0 : JoinPointId}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {x acc : BitVec 64}
    (hxLt : xId < nv0) (haLt : accId < nv0)
    (hx : env.lookup? xId = some (.word .i64 x)) (hxNe : x ≠ 0#64) (heven : x &&& 1#64 = 0#64)
    (ha : env.lookup? accId = some (.word .i64 acc))
    (hQ : Q (.word .i64 (acc + ctzSwar64 x)) h) :
    OmniEval prog env jps h (buildSwarCtz64Body nv0 nj0 xId accId) Q := by
  unfold buildSwarCtz64Body
  refine .guardTrue (by simp [evalGuard, hx, bne_iff_ne.mpr hxNe]) ?_
  refine .letLit ?_
  have hx0 : (env.bind nv0 (evalLit (.word .i64 1#64))).lookup? xId = some (.word .i64 x) := by
    rw [lookup_ne (Nat.ne_of_lt hxLt)]; exact hx
  have hc1 : (env.bind nv0 (evalLit (.word .i64 1#64))).lookup? nv0 = some (.word .i64 1#64) := by
    simp [evalLit, lookup_self]
  have hopB : evalPrimOp (.band .i64) [.word .i64 x, .word .i64 1#64] h = some (.word .i64 (x &&& 1#64)) := by
    simp [evalPrimOp]
  refine .letOp (mapM2 hx0 hc1) hopB ?_
  have hlsb : (((env.bind nv0 (evalLit (.word .i64 1#64))).bind (nv0 + 1) (.word .i64 (x &&& 1#64)))).lookup? (nv0 + 1) =
      some (.word .i64 (x &&& 1#64)) := lookup_self ..
  refine .guardFalse (by simp only [evalGuard, hlsb]; simp [heven]) ?_
  let m := (~~~x) &&& (x - 1#64)
  have hopNot : evalPrimOp (.not .i64) [.word .i64 x] h = some (.word .i64 (~~~x)) := by
    simp [evalPrimOp]
  have hopSub : evalPrimOp (.sub .i64) [.word .i64 x, .word .i64 1#64] h = some (.word .i64 (x - 1#64)) := by
    simp [evalPrimOp]
  have hopMask : evalPrimOp (.band .i64) [.word .i64 (~~~x), .word .i64 (x - 1#64)] h = some (.word .i64 m) := by
    simp [evalPrimOp, m]
  refine .letOp (mapM1 (by peel_lk; exact hx)) hopNot ?_
  refine .letOp (mapM2 (by peel_lk; exact hx)
    (by peel_lk; exact hc1)) hopSub ?_
  refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..)) hopMask ?_
  refine .letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit ?_))))))
  generalize heC :
    ((((((((((((env.bind nv0 (evalLit (.word .i64 1#64))).bind
      (nv0 + 1) (.word .i64 (x &&& 1#64))).bind
      (nv0 + 2) (.word .i64 (~~~x))).bind
      (nv0 + 3) (.word .i64 (x - 1#64))).bind
      (nv0 + 4) (.word .i64 m)).bind
      (nv0 + 5) (evalLit (.word .i64 2#64))).bind
      (nv0 + 6) (evalLit (.word .i64 4#64))).bind
      (nv0 + 7) (evalLit (.word .i64 56#64))).bind
      (nv0 + 8) (evalLit (.word .i64 0x5555555555555555#64))).bind
      (nv0 + 9) (evalLit (.word .i64 0x3333333333333333#64))).bind
      (nv0 + 10) (evalLit (.word .i64 0x0F0F0F0F0F0F0F0F#64))).bind
      (nv0 + 11) (evalLit (.word .i64 0x0101010101010101#64))) = eC
  have hLkC :
      eC.lookup? accId = some (.word .i64 acc) ∧
      eC.lookup? nv0 = some (.word .i64 1#64) ∧
      eC.lookup? (nv0 + 4) = some (.word .i64 m) ∧
      eC.lookup? (nv0 + 5) = some (.word .i64 2#64) ∧
      eC.lookup? (nv0 + 6) = some (.word .i64 4#64) ∧
      eC.lookup? (nv0 + 7) = some (.word .i64 56#64) ∧
      eC.lookup? (nv0 + 8) = some (.word .i64 0x5555555555555555#64) ∧
      eC.lookup? (nv0 + 9) = some (.word .i64 0x3333333333333333#64) ∧
      eC.lookup? (nv0 + 10) = some (.word .i64 0x0F0F0F0F0F0F0F0F#64) ∧
      eC.lookup? (nv0 + 11) = some (.word .i64 0x0101010101010101#64) := by
    rw [← heC]; clear heC
    repeat' apply And.intro
    all_goals { peel_lk; first | simp only [lookup_self, evalLit, clamp64] | exact ha }
  rcases hLkC with ⟨hcA, hc1', hcm, hc2, hc4, hc56, hm55, hm33, hm0F, hm01⟩
  let vt1 := m >>> 1
  let vt2 := vt1 &&& 0x5555555555555555#64
  let vx1 := m - vt2
  let vt3 := vx1 &&& 0x3333333333333333#64
  let vt4 := vx1 >>> 2
  let vt5 := vt4 &&& 0x3333333333333333#64
  let vx2 := vt3 + vt5
  have hop12 : evalPrimOp (.lshr .i64) [.word .i64 m, .word .i64 1#64] h = some (.word .i64 vt1) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt1]
  have hop13 : evalPrimOp (.band .i64) [.word .i64 vt1, .word .i64 0x5555555555555555#64] h = some (.word .i64 vt2) := by
    simp [evalPrimOp, vt2]
  have hop14 : evalPrimOp (.sub .i64) [.word .i64 m, .word .i64 vt2] h = some (.word .i64 vx1) := by
    simp [evalPrimOp, vx1]
  have hop15 : evalPrimOp (.band .i64) [.word .i64 vx1, .word .i64 0x3333333333333333#64] h = some (.word .i64 vt3) := by
    simp [evalPrimOp, vt3]
  have hop16 : evalPrimOp (.lshr .i64) [.word .i64 vx1, .word .i64 2#64] h = some (.word .i64 vt4) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt4]
  have hop17 : evalPrimOp (.band .i64) [.word .i64 vt4, .word .i64 0x3333333333333333#64] h = some (.word .i64 vt5) := by
    simp [evalPrimOp, vt5]
  have hop18 : evalPrimOp (.add .i64) [.word .i64 vt3, .word .i64 vt5] h = some (.word .i64 vx2) := by
    simp [evalPrimOp, vx2]
  refine .letOp (mapM2 hcm hc1') hop12 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm55)) hop13 ?_
  refine .letOp (mapM2 (by peel_lk; exact hcm) (lookup_self ..)) hop14 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm33)) hop15 ?_
  refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (by peel_lk; exact hc2)) hop16 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm33)) hop17 ?_
  refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..)) hop18 ?_
  generalize heM :
    (((((((eC.bind (nv0 + 12) (.word .i64 vt1)).bind (nv0 + 13) (.word .i64 vt2)).bind
      (nv0 + 14) (.word .i64 vx1)).bind (nv0 + 15) (.word .i64 vt3)).bind
      (nv0 + 16) (.word .i64 vt4)).bind (nv0 + 17) (.word .i64 vt5)).bind
      (nv0 + 18) (.word .i64 vx2)) = eM
  have hLkM :
      eM.lookup? accId = some (.word .i64 acc) ∧
      eM.lookup? (nv0 + 6) = some (.word .i64 4#64) ∧
      eM.lookup? (nv0 + 7) = some (.word .i64 56#64) ∧
      eM.lookup? (nv0 + 10) = some (.word .i64 0x0F0F0F0F0F0F0F0F#64) ∧
      eM.lookup? (nv0 + 11) = some (.word .i64 0x0101010101010101#64) ∧
      eM.lookup? (nv0 + 18) = some (.word .i64 vx2) := by
    rw [← heM]; clear heM
    repeat' apply And.intro
    all_goals { peel_lk; first | exact lookup_self _ _ _ | exact hcA | exact hc4 | exact hc56 | exact hm0F | exact hm01 }
  rcases hLkM with ⟨hmA, hm4, hm56, hm0F', hm01', hmx2⟩
  let vt6 := vx2 >>> 4
  let vt7 := vx2 + vt6
  let vx3 := vt7 &&& 0x0F0F0F0F0F0F0F0F#64
  let vt8 := vx3 * 0x0101010101010101#64
  let vpc := vt8 >>> 56
  have hop19 : evalPrimOp (.lshr .i64) [.word .i64 vx2, .word .i64 4#64] h = some (.word .i64 vt6) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vt6]
  have hop20 : evalPrimOp (.add .i64) [.word .i64 vx2, .word .i64 vt6] h = some (.word .i64 vt7) := by
    simp [evalPrimOp, vt7]
  have hop21 : evalPrimOp (.band .i64) [.word .i64 vt7, .word .i64 0x0F0F0F0F0F0F0F0F#64] h = some (.word .i64 vx3) := by
    simp [evalPrimOp, vx3]
  have hop22 : evalPrimOp (.mul .i64) [.word .i64 vx3, .word .i64 0x0101010101010101#64] h = some (.word .i64 vt8) := by
    simp [evalPrimOp, vt8]
  have hop23 : evalPrimOp (.lshr .i64) [.word .i64 vt8, .word .i64 56#64] h = some (.word .i64 vpc) := by
    simp [evalPrimOp, ScalarTy.shiftMask64, vpc]
  have hpcEq : vpc = ctzSwar64 x := rfl
  have hop24 : evalPrimOp (.add .i64) [.word .i64 acc, .word .i64 vpc] h =
      some (.word .i64 (acc + ctzSwar64 x)) := by
    rw [hpcEq]; simp [evalPrimOp]
  refine .letOp (mapM2 hmx2 hm4) hop19 ?_
  refine .letOp (mapM2 (by peel_lk; exact hmx2) (lookup_self ..)) hop20 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm0F')) hop21 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm01')) hop22 ?_
  refine .letOp (mapM2 (lookup_self ..) (by peel_lk; exact hm56)) hop23 ?_
  refine .letOp (mapM2 (by peel_lk; exact hmA) (lookup_self ..)) hop24 ?_
  exact .ret (lookup_self ..) rfl hQ

private structure CtzStateInv (origX origAcc : Option Val) (xId accId : VarId)
    (st : CtzState) (env : VarEnv) : Prop where
  hx : env.lookup? xId = origX
  ha : env.lookup? accId = origAcc
  hlits : ∀ v bv, lookupLit64? st.lits v = some bv → env.lookup? v = some (.word .i64 bv)
  hlsb : ∀ v, st.lsbVars.contains v = true →
    ∃ x, origX = some (.word .i64 x) ∧ env.lookup? v = some (.word .i64 (x &&& 1#64))
  hcmp0 : ∀ v, st.cmp0Vars.contains v = true →
    ∃ x, origX = some (.word .i64 x) ∧
      env.lookup? v = some (.word .i1 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))
  hflg0 : ∀ v, st.flg0Vars.contains v = true →
    ∃ x, origX = some (.word .i64 x) ∧
      env.lookup? v = some (.word .i8 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))
  hxn : ∀ v, st.xNexts.contains v = true →
    ∃ x, origX = some (.word .i64 x) ∧ env.lookup? v = some (.word .i64 (x >>> 1))
  han : ∀ v, st.accNexts.contains v = true →
    ∃ acc, origAcc = some (.word .i64 acc) ∧ env.lookup? v = some (.word .i64 (acc + 1#64))

private theorem rebuildCtzBinds_inv {prog : ProgEnv} {xId accId : VarId}
    {origX origAcc : Option Val} {bnds : List CtzBind} {st stEnd : CtzState} {k : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hVal : validateCtzBinds xId accId st bnds = some stEnd)
    (hInv : CtzStateInv origX origAcc xId accId st env)
    (hEv : OmniEval prog env jps h (rebuildCtzBinds xId accId bnds k) Q) :
    ∃ envEnd, CtzStateInv origX origAcc xId accId stEnd envEnd ∧ OmniEval prog envEnd jps h k Q := by
  induction bnds generalizing st env with
  | nil =>
    simp only [validateCtzBinds, Option.some.injEq] at hVal; subst hVal
    exact ⟨env, hInv, hEv⟩
  | cons b rest ih =>
    simp only [validateCtzBinds, Option.bind_eq_bind] at hVal
    cases hStep : stepCtzState xId accId st b with
    | none => simp [hStep] at hVal
    | some st' =>
      simp only [hStep, Option.bind_some] at hVal
      have hErase : ∀ (dst : VarId) (vVal : Val),
          dst ≠ xId → dst ≠ accId →
          let e' := env.bind dst vVal
          let s0 := eraseCtzVar st dst
          e'.lookup? xId = origX ∧ e'.lookup? accId = origAcc ∧
          (∀ v bv, lookupLit64? s0.lits v = some bv → e'.lookup? v = some (.word .i64 bv)) ∧
          (∀ v, s0.lsbVars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i64 (x &&& 1#64))) ∧
          (∀ v, s0.cmp0Vars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i1 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))) ∧
          (∀ v, s0.flg0Vars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i8 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))) ∧
          (∀ v, s0.xNexts.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i64 (x >>> 1))) ∧
          (∀ v, s0.accNexts.contains v = true → ∃ acc, origAcc = some (.word .i64 acc) ∧ e'.lookup? v = some (.word .i64 (acc + 1#64))) := by
        intro dst vVal hnx hna
        refine ⟨by rw [lookup_ne (Ne.symm hnx)]; exact hInv.hx,
                by rw [lookup_ne (Ne.symm hna)]; exact hInv.ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v bv hl; dsimp [eraseCtzVar] at hl; rw [lookupLit64_erase] at hl
          by_cases hv : v = dst; · simp [hv] at hl
          · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv hl
        · intro v hv; dsimp [eraseCtzVar] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hlsb v hv
        · intro v hv; dsimp [eraseCtzVar] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hcmp0 v hv
        · intro v hv; dsimp [eraseCtzVar] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hflg0 v hv
        · intro v hv; dsimp [eraseCtzVar] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
        · intro v hv; dsimp [eraseCtzVar] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv
      cases b with
      | lit64 dst bv =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hne; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
        cases hEv with
        | letLit hk =>
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst (evalLit (.word .i64 bv)) hne.1 hne.2
          refine ih hVal ⟨e1, e2, ?_, e4, e5, e6, e7, e8⟩ hk
          intro v bv' hl; rw [lookupLit64_bind] at hl
          by_cases hv : v = dst
          · subst hv; simp at hl; rw [← hl]; simp [lookup_self, evalLit]
          · simp [hv] at hl; exact e3 v bv' hl
      | bandLsb dst oneV xLeft =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hnx, hna⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨x, hxO, hk'⟩ : ∃ x, origX = some (.word .i64 x) ∧
              OmniEval prog (env.bind dst (.word .i64 (x &&& 1#64))) jps h
                (rebuildCtzBinds xId accId rest k) Q := by
            cases xLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv1; cases hv1
              obtain ⟨_, x, h1, h2, hout⟩ := inv_band_s hop
              cases word_val_inj h1; subst h2
              rw [clamp64, BitVec.and_comm] at hout; rw [hout] at hk
              exact ⟨x, hInv.hx.symm.trans hv2, hk⟩
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
              obtain ⟨x, _, h1, h2, hout⟩ := inv_band_s hop
              subst h1; cases word_val_inj h2
              rw [clamp64] at hout; rw [hout] at hk
              exact ⟨x, hInv.hx.symm.trans hv1, hk⟩
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst (.word .i64 (x &&& 1#64)) hnx hna
          refine ih hVal ⟨e1, e2, e3, ?_, e5, e6, e7, e8⟩ hk'
          intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨x, hxO, lookup_self ..⟩
          · exact e4 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
      | eqLsb0 dst lsbV zeroV lsbLeft =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨⟨hnx, hna⟩, hlsbB⟩, hzero⟩
        obtain ⟨x, hxO, hlsbLk⟩ := hInv.hlsb lsbV (bool_true_of_not_false hlsbB)
        cases hEv with
        | letOp hm hop hk =>
          have hk' : OmniEval prog (env.bind dst (.word .i1 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))) jps h
              (rebuildCtzBinds xId accId rest k) Q := by
            cases lsbLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits zeroV 0#64 hzero] at hv1; rw [hlsbLk] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
              cases word_val_inj h1; cases word_val_inj h2
              simp only [clamp64] at hout
              have hcomm : (0#64 == (x &&& 1#64)) = ((x &&& 1#64) == 0#64) := by
                cases hb : ((x &&& 1#64) == 0#64)
                · exact beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hb))
                · exact beq_iff_eq.mpr (beq_iff_eq.mp hb).symm
              rw [hcomm] at hout; rwa [hout] at hk
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hlsbLk] at hv1; rw [hInv.hlits zeroV 0#64 hzero] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
              cases word_val_inj h1; cases word_val_inj h2
              simp only [clamp64] at hout; rwa [hout] at hk
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst _ hnx hna
          refine ih hVal ⟨e1, e2, e3, e4, ?_, e6, e7, e8⟩ hk'
          intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨x, hxO, lookup_self ..⟩
          · exact e5 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
      | zextFlag dst cmpV =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc
        rcases hc with ⟨⟨hnx, hna⟩, hcmpB⟩
        obtain ⟨x, hxO, hcmpLk⟩ := hInv.hcmp0 cmpV (bool_true_of_not_false hcmpB)
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm
          rw [hcmpLk] at hvc; cases hvc
          obtain ⟨_, h1, hout⟩ := inv_zext_i1_i8 hop
          cases word_val_inj h1
          rw [clamp_i1_bool] at hout; rw [hout] at hk
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst _ hnx hna
          refine ih hVal ⟨e1, e2, e3, e4, e5, ?_, e7, e8⟩ hk
          intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨x, hxO, lookup_self ..⟩
          · exact e6 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
      | lshrX1 dst oneV =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hnx, hna⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
          rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
          obtain ⟨x, _, h1, h2, hout⟩ := inv_lshr_s hop; subst h1
          cases word_val_inj h2
          simp only [clamp64, show (1#64 &&& ScalarTy.i64.shiftMask64) = 1#64 by decide,
            BitVec.ushiftRight_eq'] at hout
          have hsh1 : x >>> (1#64 : BitVec 64).toNat = x >>> 1 := rfl
          rw [hsh1] at hout; rw [hout] at hk
          have hxO : origX = some (.word .i64 x) := hInv.hx.symm.trans hv1
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst (.word .i64 (x >>> 1)) hnx hna
          refine ih hVal ⟨e1, e2, e3, e4, e5, e6, ?_, e8⟩ hk
          intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨x, hxO, lookup_self ..⟩
          · exact e7 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
      | addAcc1 dst oneV accLeft =>
        simp only [stepCtzState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hnx, hna⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨acc, haO, hk'⟩ : ∃ acc, origAcc = some (.word .i64 acc) ∧
              OmniEval prog (env.bind dst (.word .i64 (acc + 1#64))) jps h
                (rebuildCtzBinds xId accId rest k) Q := by
            cases accLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv1; cases hv1
              obtain ⟨_, acc, h1, h2, hout⟩ := inv_add64 hop
              cases word_val_inj h1; subst h2
              rw [BitVec.add_comm 1#64 acc] at hout; rw [hout] at hk
              exact ⟨acc, hInv.ha.symm.trans hv2, hk⟩
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
              obtain ⟨acc, _, h1, h2, hout⟩ := inv_add64 hop
              subst h1; cases word_val_inj h2
              rw [hout] at hk
              exact ⟨acc, hInv.ha.symm.trans hv1, hk⟩
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hErase dst (.word .i64 (acc + 1#64)) hnx hna
          refine ih hVal ⟨e1, e2, e3, e4, e5, e6, e7, ?_⟩ hk'
          intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨acc, haO, lookup_self ..⟩
          · exact e8 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')

private theorem ctz_peel {progR : ProgEnv} {d : Decl} {cert : CtzShiftCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validCtzCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildCtzBody d.name cert)
    (hER : OmniEval progR env jps h d.body Q) :
    (cert.xId < d.maxVar + 1 ∧ cert.accId < d.maxVar + 1) ∧
    ((∃ (x : BitVec 64) (accVal : Val),
        x &&& 1#64 ≠ 0#64 ∧
        env.lookup? cert.xId = some (.word .i64 x) ∧
        env.lookup? cert.accId = some accVal ∧
        valWellFormed h accVal = true ∧ Q accVal h) ∨
     (∃ (x acc : BitVec 64) (calleeEnv : VarEnv) (Qmid : Val → Heap → Prop),
        x &&& 1#64 = 0#64 ∧
        env.lookup? cert.xId = some (.word .i64 x) ∧
        env.lookup? cert.accId = some (.word .i64 acc) ∧
        calleeEnv.lookup? cert.xId = some (.word .i64 (x >>> 1)) ∧
        calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) ∧
        OmniEval progR calleeEnv [] h d.body Qmid ∧
        (∀ w, Qmid (.word .i64 w) h → Q (.word .i64 w) h))) := by
  unfold validCtzCert at hValid
  split at hValid; · cases hValid
  cases hParams : d.params with
  | nil => simp [hParams] at hValid
  | cons p0 ps =>
    cases ps with
    | nil => simp [hParams] at hValid
    | cons p1 ps2 =>
      cases ps2 with
      | cons _ _ => simp [hParams] at hValid
      | nil =>
        simp only [hParams] at hValid
        try dsimp only at hValid
        split at hValid; · cases hValid
        rename_i hpOk
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hpOk
        rcases hpOk with ⟨⟨_, _⟩, hpNe⟩
        have hpm : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                    else cert.xId == p1.id && cert.accId == p0.id) = true := by
          cases hb : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                      else cert.xId == p1.id && cert.accId == p0.id)
          · simp [hb] at hValid
          · rfl
        simp only [hpm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
        have hBounds : (cert.xId : Nat) < d.maxVar + 1 ∧ (cert.accId : Nat) < d.maxVar + 1 := by
          have hp0Le : (p0.id : Nat) ≤ d.maxVar := by
            unfold Decl.maxVar; rw [hParams]; dsimp [List.foldl]
            exact Nat.le_trans (Nat.le_trans (Nat.le_max_right 0 _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
          have hp1Le : (p1.id : Nat) ≤ d.maxVar := by
            unfold Decl.maxVar; rw [hParams]; dsimp [List.foldl]
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          cases hf : cert.xFirst <;>
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpm
          · rw [hpm.1, hpm.2]; exact ⟨Nat.lt_succ_of_le hp1Le, Nat.lt_succ_of_le hp0Le⟩
          · rw [hpm.1, hpm.2]; exact ⟨Nat.lt_succ_of_le hp0Le, Nat.lt_succ_of_le hp1Le⟩
        refine ⟨hBounds, ?_⟩
        cases hVP : validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds with
        | none => simp [hVP] at hValid
        | some stPre =>
          rw [hVP] at hValid; dsimp only at hValid
          have hUnpackIf : ∀ {b r : Bool}, (if !b then false else r) = true → b = true ∧ r = true := by
            intro b r h; cases b <;> cases r <;> cases h; exact ⟨rfl, rfl⟩
          obtain ⟨hBrOk, hValid⟩ := hUnpackIf hValid
          cases hVS : validateCtzBinds cert.xId cert.accId stPre cert.stepBinds with
          | none => simp [hVS] at hValid
          | some stEnd =>
            simp only [hVS, Bool.and_eq_true] at hValid
            rw [hBody] at hER; unfold rebuildCtzBody at hER
            have hInv0 : CtzStateInv (env.lookup? cert.xId) (env.lookup? cert.accId) cert.xId cert.accId
                ⟨[], [], [], [], [], []⟩ env :=
              ⟨rfl, rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
               (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
            obtain ⟨envPre, hInvPre, hEvBr⟩ := rebuildCtzBinds_inv hVP hInv0 hER
            let callArgs := if cert.xFirst then [cert.xNext, cert.accNext] else [cert.accNext, cert.xNext]
            let stepCode :=
              rebuildCtzBinds cert.xId cert.accId cert.stepBinds
                (.call cert.callDst (.scalar .i64) d.name callArgs (.ret cert.callDst))
            have hDoStep : ∀ (x : BitVec 64),
                x &&& 1#64 = 0#64 →
                env.lookup? cert.xId = some (.word .i64 x) →
                OmniEval progR envPre jps h stepCode Q →
                ∃ (x' acc : BitVec 64) (calleeEnv : VarEnv) (Qmid : Val → Heap → Prop),
                  x' &&& 1#64 = 0#64 ∧
                  env.lookup? cert.xId = some (.word .i64 x') ∧
                  env.lookup? cert.accId = some (.word .i64 acc) ∧
                  calleeEnv.lookup? cert.xId = some (.word .i64 (x' >>> 1)) ∧
                  calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) ∧
                  OmniEval progR calleeEnv [] h d.body Qmid ∧
                  (∀ w, Qmid (.word .i64 w) h → Q (.word .i64 w) h) := by
              intro x hev hxO hStep
              obtain ⟨envEnd, hInvEnd, hEvCall⟩ := rebuildCtzBinds_inv hVS hInvPre hStep
              obtain ⟨x1, hx1, hxn⟩ := hInvEnd.hxn cert.xNext hValid.1
              rw [hxO] at hx1; cases some_word_inj hx1
              obtain ⟨acc, hAccO, han⟩ := hInvEnd.han cert.accNext hValid.2
              cases hEvCall with
              | callExtern _ hnone _ _ => rw [hfindD] at hnone; cases hnone
              | @callInternal _ _ _ _ _ _ _ _ _ calleeEnv _ _ Qmid hargs hfind hbind hCallee hCont =>
                rw [hfindD] at hfind; injection hfind with hdEq; subst hdEq
                have hCalleeLk :
                    calleeEnv.lookup? cert.xId = some (.word .i64 (x >>> 1)) ∧
                    calleeEnv.lookup? cert.accId = some (.word .i64 (acc + 1#64)) := by
                  rw [hParams] at hbind
                  cases hf : cert.xFirst <;>
                    simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpm <;>
                    dsimp only [callArgs] at hargs <;>
                    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hargs
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hargs
                    rw [han] at hv1; rw [hxn] at hv2; cases hv1; cases hv2
                    simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
                    rw [hpm.1, hpm.2]
                    exact ⟨lookup_self .., by rw [lookup_ne hpNe]; exact lookup_self ..⟩
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hargs
                    rw [hxn] at hv1; rw [han] at hv2; cases hv1; cases hv2
                    simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
                    rw [hpm.1, hpm.2]
                    exact ⟨by rw [lookup_ne hpNe]; exact lookup_self .., lookup_self ..⟩
                refine ⟨x, acc, calleeEnv, Qmid, hev, hxO, hAccO, hCalleeLk.1, hCalleeLk.2, hCallee, ?_⟩
                intro w hQw
                cases hCont (.word .i64 w) h hQw with
                | ret hlk _ hQ' => rw [lookup_self] at hlk; injection hlk with hw; rw [hw]; exact hQ'
            cases hBr : cert.branch with
            | casesFlag flagV retOnZero =>
              cases retOnZero
              · simp [hBr] at hBrOk
              · simp only [hBr] at hBrOk hEvBr
                obtain ⟨x, hxO, hflgLk⟩ := hInvPre.hflg0 flagV hBrOk
                cases hEvBr with
                | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                  rw [hflgLk] at hsc; injection hsc with hsc'; subst hsc'
                  by_cases hev : x &&& 1#64 = 0#64
                  · simp only [hev, beq_self_eq_true, ↓reduceIte, matchCases, Lit.normalized, evalLit] at hmc
                    injection hmc with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
                    exact Or.inr (hDoStep x hev hxO hbr)
                  · simp only [beq_eq_false_iff_ne.mpr hev, Bool.false_eq_true, ↓reduceIte,
                      matchCases, Lit.normalized, evalLit] at hmc
                    injection hmc with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
                    cases hbr with
                    | ret hlk hwf hQ =>
                      rw [hInvPre.ha] at hlk
                      exact Or.inl ⟨x, _, hev, hxO, hlk, hwf, hQ⟩
            | guardEqZero lsbV zeroV lsbLeft =>
              simp only [hBr, Bool.and_eq_true, beq_iff_eq] at hBrOk hEvBr
              obtain ⟨x, hxO, hlsbLk⟩ := hInvPre.hlsb lsbV hBrOk.1
              have hzLk := hInvPre.hlits zeroV 0#64 hBrOk.2
              cases hEvBr with
              | guardTrue hg hStep =>
                obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
                have hev : x &&& 1#64 = 0#64 := by
                  cases lsbLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
                  · rw [hzLk] at hva; rw [hlsbLk] at hvb
                    have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                    exact (beq_iff_eq.mp hRes.symm).symm
                  · rw [hlsbLk] at hva; rw [hzLk] at hvb
                    have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                    exact beq_iff_eq.mp hRes.symm
                exact Or.inr (hDoStep x hev hxO hStep)
              | guardFalse hg hRet =>
                obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
                have hodd : x &&& 1#64 ≠ 0#64 := by
                  cases lsbLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
                  · rw [hzLk] at hva; rw [hlsbLk] at hvb
                    have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                    exact Ne.symm (beq_eq_false_iff_ne.mp hRes.symm)
                  · rw [hlsbLk] at hva; rw [hzLk] at hvb
                    have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                    exact beq_eq_false_iff_ne.mp hRes.symm
                cases hRet with
                | ret hlk hwf hQ =>
                  rw [hInvPre.ha] at hlk
                  exact Or.inl ⟨x, _, hodd, hxO, hlk, hwf, hQ⟩
            | guardNonZero lsbV =>
              simp only [hBr] at hBrOk hEvBr
              obtain ⟨x, hxO, hlsbLk⟩ := hInvPre.hlsb lsbV hBrOk
              cases hEvBr with
              | guardTrue hg hRet =>
                obtain ⟨va, hva, hRes⟩ := inv_guard_nonZero64 hg
                rw [hlsbLk] at hva; cases some_word_inj hva
                cases hRet with
                | ret hlk hwf hQ =>
                  rw [hInvPre.ha] at hlk
                  exact Or.inl ⟨x, _, bne_iff_ne.mp hRes.symm, hxO, hlk, hwf, hQ⟩
              | guardFalse hg hStep =>
                obtain ⟨va, hva, hRes⟩ := inv_guard_nonZero64 hg
                rw [hlsbLk] at hva; cases some_word_inj hva
                exact Or.inr (hDoStep x (bne_eq_false_iff_eq.mp hRes.symm) hxO hStep)

private theorem stepCtzBind_lit_inv {xId accId dst : VarId} {origX origAcc : Option Val}
    {bv : BitVec 64} {st st' : CtzState} {env : VarEnv}
    (hs : stepCtzState xId accId st (.lit64 dst bv) = some st')
    (hInv : CtzStateInv origX origAcc xId accId st env) :
    CtzStateInv origX origAcc xId accId st' (env.bind dst (evalLit (.word .i64 bv))) := by
  simp only [stepCtzState] at hs; split at hs; · cases hs
  rename_i hne; injection hs with hst'; subst hst'
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
  refine ⟨by rw [lookup_ne (Ne.symm hne.1)]; exact hInv.hx,
          by rw [lookup_ne (Ne.symm hne.2)]; exact hInv.ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v bv' hl; rw [lookupLit64_bind] at hl
    by_cases hv : v = dst
    · subst hv; simp at hl; rw [← hl]; simp [lookup_self, evalLit]
    · simp [hv] at hl; dsimp [eraseCtzVar] at hl; rw [lookupLit64_erase] at hl
      simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv' hl
  · intro v hv; dsimp [eraseCtzVar] at hv
    have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
    rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hlsb v hv
  · intro v hv; dsimp [eraseCtzVar] at hv
    have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
    rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hcmp0 v hv
  · intro v hv; dsimp [eraseCtzVar] at hv
    have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
    rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hflg0 v hv
  · intro v hv; dsimp [eraseCtzVar] at hv
    have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
    rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
  · intro v hv; dsimp [eraseCtzVar] at hv
    have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
    rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv

private theorem stepCtzBind_op_inv {xId accId dst : VarId} {origX origAcc : Option Val}
    {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val} {vOut : Val}
    {b : CtzBind} {rest : List CtzBind} {endK k : Code}
    {st st' : CtzState} {env : VarEnv} {h : Heap}
    (hEq : Code.letOp dst ty op args k = rebuildCtzBinds xId accId (b :: rest) endK)
    (hs : stepCtzState xId accId st b = some st')
    (hInv : CtzStateInv origX origAcc xId accId st env)
    (hm : args.mapM env.lookup? = some argVals)
    (hop : evalPrimOp op argVals h = some vOut) :
    k = rebuildCtzBinds xId accId rest endK ∧
    CtzStateInv origX origAcc xId accId st' (env.bind dst vOut) := by
  -- Use `rebuildCtzBinds_inv` with a postcondition on `Code.unreachable`? No, `.ret 0` doesn't force `env' = env.bind dst vOut`,
  -- UNLESS we notice `rebuildCtzBinds xId accId [b] .unreachable`? No, `.unreachable` has no OmniEval!
  -- Instead, inspect `b` directly in 5 short cases where `b`'s name is explicit!
  have hErase : ∀ (hnx : dst ≠ xId) (hna : dst ≠ accId),
      let e' := env.bind dst vOut
      let s0 := eraseCtzVar st dst
      e'.lookup? xId = origX ∧ e'.lookup? accId = origAcc ∧
      (∀ v bv, lookupLit64? s0.lits v = some bv → e'.lookup? v = some (.word .i64 bv)) ∧
      (∀ v, s0.lsbVars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i64 (x &&& 1#64))) ∧
      (∀ v, s0.cmp0Vars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i1 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))) ∧
      (∀ v, s0.flg0Vars.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i8 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64))) ∧
      (∀ v, s0.xNexts.contains v = true → ∃ x, origX = some (.word .i64 x) ∧ e'.lookup? v = some (.word .i64 (x >>> 1))) ∧
      (∀ v, s0.accNexts.contains v = true → ∃ acc, origAcc = some (.word .i64 acc) ∧ e'.lookup? v = some (.word .i64 (acc + 1#64))) := by
    intro hnx hna
    refine ⟨by rw [lookup_ne (Ne.symm hnx)]; exact hInv.hx,
            by rw [lookup_ne (Ne.symm hna)]; exact hInv.ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v bv hl; dsimp [eraseCtzVar] at hl; rw [lookupLit64_erase] at hl
      by_cases hv : v = dst; · simp [hv] at hl
      · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v bv hl
    · intro v hv; dsimp [eraseCtzVar] at hv
      have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
      rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hlsb v hv
    · intro v hv; dsimp [eraseCtzVar] at hv
      have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
      rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hcmp0 v hv
    · intro v hv; dsimp [eraseCtzVar] at hv
      have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
      rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hflg0 v hv
    · intro v hv; dsimp [eraseCtzVar] at hv
      have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
      rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxn v hv
    · intro v hv; dsimp [eraseCtzVar] at hv
      have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
      rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.han v hv
  cases b with
  | lit64 _ _ => dsimp [rebuildCtzBinds] at hEq; cases hEq
  | bandLsb bDst oneV xLeft =>
    dsimp [rebuildCtzBinds] at hEq; injection hEq with e1 e2 e3 e4 e5; subst e1 e2 e3 e4
    simp only [stepCtzState] at hs; split at hs; · cases hs
    rename_i hc; injection hs with hst'; subst hst'
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
    rcases hc with ⟨⟨hnx, hna⟩, hone⟩
    obtain ⟨e1, e2, e3, e4, e5', e6, e7, e8⟩ := hErase hnx hna
    obtain ⟨x, hxO, hout⟩ : ∃ x, origX = some (.word .i64 x) ∧ vOut = .word .i64 (x &&& 1#64) := by
      cases xLeft
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hInv.hlits oneV 1#64 hone] at hv1; cases hv1
        obtain ⟨_, x, h1, h2, hout⟩ := inv_band_s hop; cases word_val_inj h1; subst h2
        rw [clamp64, BitVec.and_comm] at hout; exact ⟨x, hInv.hx.symm.trans hv2, hout⟩
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
        obtain ⟨x, _, h1, h2, hout⟩ := inv_band_s hop; subst h1; cases word_val_inj h2
        rw [clamp64] at hout; exact ⟨x, hInv.hx.symm.trans hv1, hout⟩
    refine ⟨e5, e1, e2, e3, ?_, e5', e6, e7, e8⟩
    intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
    rcases hv with rfl | ⟨hv', hvne⟩
    · rw [hout]; exact ⟨x, hxO, lookup_self ..⟩
    · exact e4 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
  | eqLsb0 bDst lsbV zeroV lsbLeft =>
    dsimp [rebuildCtzBinds] at hEq; injection hEq with e1 e2 e3 e4 e5; subst e1 e2 e3 e4
    simp only [stepCtzState] at hs; split at hs; · cases hs
    rename_i hc; injection hs with hst'; subst hst'
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
    rcases hc with ⟨⟨⟨hnx, hna⟩, hlsbB⟩, hzero⟩
    obtain ⟨x, hxO, hlsbLk⟩ := hInv.hlsb lsbV (bool_true_of_not_false hlsbB)
    obtain ⟨e1, e2, e3, e4, e5', e6, e7, e8⟩ := hErase hnx hna
    have hout : vOut = .word .i1 (if (x &&& 1#64) == 0#64 then 1#64 else 0#64) := by
      cases lsbLeft
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hInv.hlits zeroV 0#64 hzero] at hv1; rw [hlsbLk] at hv2; cases hv1; cases hv2
        obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
        cases word_val_inj h1; cases word_val_inj h2; simp only [clamp64] at hout
        have hcomm : (0#64 == (x &&& 1#64)) = ((x &&& 1#64) == 0#64) := by
          cases hb : ((x &&& 1#64) == 0#64)
          · exact beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hb))
          · exact beq_iff_eq.mpr (beq_iff_eq.mp hb).symm
        rwa [hcomm] at hout
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hlsbLk] at hv1; rw [hInv.hlits zeroV 0#64 hzero] at hv2; cases hv1; cases hv2
        obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
        cases word_val_inj h1; cases word_val_inj h2; simpa only [clamp64] using hout
    refine ⟨e5, e1, e2, e3, e4, ?_, e6, e7, e8⟩
    intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
    rcases hv with rfl | ⟨hv', hvne⟩
    · rw [hout]; exact ⟨x, hxO, lookup_self ..⟩
    · exact e5' v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
  | zextFlag bDst cmpV =>
    dsimp [rebuildCtzBinds] at hEq; injection hEq with e1 e2 e3 e4 e5; subst e1 e2 e3 e4
    simp only [stepCtzState] at hs; split at hs; · cases hs
    rename_i hc; injection hs with hst'; subst hst'
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc
    rcases hc with ⟨⟨hnx, hna⟩, hcmpB⟩
    obtain ⟨x, hxO, hcmpLk⟩ := hInv.hcmp0 cmpV (bool_true_of_not_false hcmpB)
    obtain ⟨e1, e2, e3, e4, e5', e6, e7, e8⟩ := hErase hnx hna
    obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm
    rw [hcmpLk] at hvc; cases hvc
    obtain ⟨_, h1, hout⟩ := inv_zext_i1_i8 hop; cases word_val_inj h1
    rw [clamp_i1_bool] at hout
    refine ⟨e5, e1, e2, e3, e4, e5', ?_, e7, e8⟩
    intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
    rcases hv with rfl | ⟨hv', hvne⟩
    · rw [hout]; exact ⟨x, hxO, lookup_self ..⟩
    · exact e6 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
  | lshrX1 bDst oneV =>
    dsimp [rebuildCtzBinds] at hEq; injection hEq with e1 e2 e3 e4 e5; subst e1 e2 e3 e4
    simp only [stepCtzState] at hs; split at hs; · cases hs
    rename_i hc; injection hs with hst'; subst hst'
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
    rcases hc with ⟨⟨hnx, hna⟩, hone⟩
    obtain ⟨e1, e2, e3, e4, e5', e6, e7, e8⟩ := hErase hnx hna
    obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
    rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
    obtain ⟨x, _, h1, h2, hout⟩ := inv_lshr_s hop; subst h1; cases word_val_inj h2
    simp only [clamp64, show (1#64 &&& ScalarTy.i64.shiftMask64) = 1#64 by decide,
      BitVec.ushiftRight_eq'] at hout
    have hsh1 : x >>> (1#64 : BitVec 64).toNat = x >>> 1 := rfl
    rw [hsh1] at hout
    have hxO : origX = some (.word .i64 x) := hInv.hx.symm.trans hv1
    refine ⟨e5, e1, e2, e3, e4, e5', e6, ?_, e8⟩
    intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
    rcases hv with rfl | ⟨hv', hvne⟩
    · rw [hout]; exact ⟨x, hxO, lookup_self ..⟩
    · exact e7 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')
  | addAcc1 bDst oneV accLeft =>
    dsimp [rebuildCtzBinds] at hEq; injection hEq with e1 e2 e3 e4 e5; subst e1 e2 e3 e4
    simp only [stepCtzState] at hs; split at hs; · cases hs
    rename_i hc; injection hs with hst'; subst hst'
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
    rcases hc with ⟨⟨hnx, hna⟩, hone⟩
    obtain ⟨e1, e2, e3, e4, e5', e6, e7, e8⟩ := hErase hnx hna
    obtain ⟨acc, haO, hout⟩ : ∃ acc, origAcc = some (.word .i64 acc) ∧ vOut = .word .i64 (acc + 1#64) := by
      cases accLeft
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hInv.hlits oneV 1#64 hone] at hv1; cases hv1
        obtain ⟨_, acc, h1, h2, hout⟩ := inv_add64 hop; cases word_val_inj h1; subst h2
        rw [BitVec.add_comm 1#64 acc] at hout; exact ⟨acc, hInv.ha.symm.trans hv2, hout⟩
      · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
        rw [hInv.hlits oneV 1#64 hone] at hv2; cases hv2
        obtain ⟨acc, _, h1, h2, hout⟩ := inv_add64 hop; subst h1; cases word_val_inj h2
        exact ⟨acc, hInv.ha.symm.trans hv1, hout⟩
    refine ⟨e5, e1, e2, e3, e4, e5', e6, e7, ?_⟩
    intro v hv; dsimp [eraseCtzVar] at hv ⊢; rw [contains_cons_filter] at hv
    rcases hv with rfl | ⟨hv', hvne⟩
    · rw [hout]; exact ⟨acc, haO, lookup_self ..⟩
    · exact e8 v (by dsimp [eraseCtzVar]; rw [contains_filter_ne hvne]; exact hv')

/-- Predicate characterizing every reachable `Code` node along the diverging `x = 0#64` trace of
`rebuildCtzBody d.name cert`. -/
private def ZeroCtzNode (d : Decl) (cert : CtzShiftCert) (env : VarEnv) (c : Code) : Prop :=
  let callArgs := if cert.xFirst then [cert.xNext, cert.accNext] else [cert.accNext, cert.xNext]
  let callCode := Code.call cert.callDst (.scalar .i64) d.name callArgs (.ret cert.callDst)
  let stepCode := rebuildCtzBinds cert.xId cert.accId cert.stepBinds callCode
  let brCode :=
    match cert.branch with
    | .casesFlag flagV retOnZero =>
      let alt0 : Alt Code := .litAlt (.word .i8 0) (if retOnZero then .ret cert.accId else stepCode)
      let alt1 : Alt Code := .litAlt (.word .i8 1) (if retOnZero then stepCode else .ret cert.accId)
      .cases flagV (if retOnZero then [alt0, alt1] else [alt1, alt0]) none
    | .guardEqZero lsbV zeroV lsbLeft =>
      .guard (.wordEq .i64 (if lsbLeft then lsbV else zeroV) (if lsbLeft then zeroV else lsbV))
        stepCode (.ret cert.accId)
    | .guardNonZero lsbV =>
      .guard (.nonZero .i64 lsbV) (.ret cert.accId) stepCode
  (∃ (origAcc : Option Val) (st stPre : CtzState) (bnds : List CtzBind),
    c = rebuildCtzBinds cert.xId cert.accId bnds brCode ∧
    validateCtzBinds cert.xId cert.accId st bnds = some stPre ∧
    CtzStateInv (some (.word .i64 0#64)) origAcc cert.xId cert.accId st env ∧
    (match cert.branch with
     | .casesFlag flagV true => stPre.flg0Vars.contains flagV
     | .casesFlag _ false => false
     | .guardEqZero lsbV zeroV _ => stPre.lsbVars.contains lsbV && lookupLit64? stPre.lits zeroV == some 0#64
     | .guardNonZero lsbV => stPre.lsbVars.contains lsbV) = true ∧
    (validateCtzBinds cert.xId cert.accId stPre cert.stepBinds).isSome = true ∧
    ∀ stEnd, validateCtzBinds cert.xId cert.accId stPre cert.stepBinds = some stEnd →
      stEnd.xNexts.contains cert.xNext = true) ∨
  (∃ (origAcc : Option Val) (st stEnd : CtzState) (bnds : List CtzBind),
    c = rebuildCtzBinds cert.xId cert.accId bnds callCode ∧
    validateCtzBinds cert.xId cert.accId st bnds = some stEnd ∧
    CtzStateInv (some (.word .i64 0#64)) origAcc cert.xId cert.accId st env ∧
    stEnd.xNexts.contains cert.xNext = true)

private theorem ctz_zero_no_omniEval {progR : ProgEnv} {d : Decl} {cert : CtzShiftCert}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validCtzCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildCtzBody d.name cert)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hER : OmniEval progR env jps h c Q) :
    ¬ ZeroCtzNode d cert env c := by
  have hParamsInfo : ∃ p0 p1 : Param,
      d.params = [p0, p1] ∧ p0.id ≠ p1.id ∧
      (if cert.xFirst then cert.xId = p0.id ∧ cert.accId = p1.id
       else cert.xId = p1.id ∧ cert.accId = p0.id) ∧
      ∃ stPre stEnd,
        validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds = some stPre ∧
        (match cert.branch with
         | .casesFlag flagV true => stPre.flg0Vars.contains flagV
         | .casesFlag _ false => false
         | .guardEqZero lsbV zeroV _ => stPre.lsbVars.contains lsbV && lookupLit64? stPre.lits zeroV == some 0#64
         | .guardNonZero lsbV => stPre.lsbVars.contains lsbV) = true ∧
        validateCtzBinds cert.xId cert.accId stPre cert.stepBinds = some stEnd ∧
        stEnd.xNexts.contains cert.xNext = true := by
    unfold validCtzCert at hValid; split at hValid; · cases hValid
    cases hp : d.params with
    | nil => simp [hp] at hValid
    | cons p0 ps =>
      cases ps with
      | nil => simp [hp] at hValid
      | cons p1 ps2 =>
        cases ps2 with
        | cons _ _ => simp [hp] at hValid
        | nil =>
          simp only [hp] at hValid
          try dsimp only at hValid
          split at hValid; · cases hValid
          rename_i hpOk; simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or] at hpOk
          have hpm : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                      else cert.xId == p1.id && cert.accId == p0.id) = true := by
            cases hb : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                        else cert.xId == p1.id && cert.accId == p0.id)
            · simp [hb] at hValid
            · rfl
          simp only [hpm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
          cases h1 : validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds with
          | none => simp [h1] at hValid
          | some stPre =>
            rw [h1] at hValid; dsimp only at hValid
            have hUnpackIf : ∀ {b r : Bool}, (if !b then false else r) = true → b = true ∧ r = true := by
              intro b r h; cases b <;> cases r <;> cases h; exact ⟨rfl, rfl⟩
            obtain ⟨hbr, hValid⟩ := hUnpackIf hValid
            cases h2 : validateCtzBinds cert.xId cert.accId stPre cert.stepBinds with
            | none => simp [h2] at hValid
            | some stEnd =>
              rw [h2] at hValid; simp only [Bool.and_eq_true] at hValid
              refine ⟨p0, p1, rfl, hpOk.2, ?_, stPre, stEnd, rfl, hbr, h2, hValid.1⟩
              cases hf : cert.xFirst <;>
                simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpm ⊢ <;>
                exact hpm
  obtain ⟨p0, p1, hParams, hpNe, hpm, stPre0, stEnd0, hVP0, hBr0, hVS0, hXN0⟩ := hParamsInfo
  induction hER with
  | @letLit env jps h dst ty lit k Q hk ih =>
    rintro (⟨oA, st, stPre, bnds, hEq, hVal, hInv, hBr, hSome, hEnd⟩ | ⟨oA, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; split at hEq <;> cases hEq
      | cons b rest =>
        cases b with
        | lit64 bDst bv =>
          dsimp [rebuildCtzBinds] at hEq
          injection hEq with hdEq _ hLit hkEq; subst hdEq hLit
          simp only [validateCtzBinds, Option.bind_eq_bind] at hVal
          cases hs : stepCtzState cert.xId cert.accId st (.lit64 dst bv) with
          | none => simp [hs] at hVal
          | some st' =>
            simp only [hs, Option.bind_some] at hVal
            exact ih (Or.inl ⟨oA, st', stPre, rest, hkEq, hVal, stepCtzBind_lit_inv hs hInv, hBr, hSome, hEnd⟩)
        | _ => dsimp [rebuildCtzBinds] at hEq; cases hEq
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; cases hEq
      | cons b rest =>
        cases b with
        | lit64 bDst bv =>
          dsimp [rebuildCtzBinds] at hEq
          injection hEq with hdEq _ hLit hkEq; subst hdEq hLit
          simp only [validateCtzBinds, Option.bind_eq_bind] at hVal
          cases hs : stepCtzState cert.xId cert.accId st (.lit64 dst bv) with
          | none => simp [hs] at hVal
          | some st' =>
            simp only [hs, Option.bind_some] at hVal
            exact ih (Or.inr ⟨oA, st', stEnd, rest, hkEq, hVal, stepCtzBind_lit_inv hs hInv, hXN⟩)
        | _ => dsimp [rebuildCtzBinds] at hEq; cases hEq
  | @letOp env jps h dst ty op args argVals v k Q hm hop hk ih =>
    rintro (⟨oA, st, stPre, bnds, hEq, hVal, hInv, hBr, hSome, hEnd⟩ | ⟨oA, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; split at hEq <;> cases hEq
      | cons b rest =>
        simp only [validateCtzBinds, Option.bind_eq_bind] at hVal
        cases hs : stepCtzState cert.xId cert.accId st b with
        | none => simp [hs] at hVal
        | some st' =>
          simp only [hs, Option.bind_some] at hVal
          obtain ⟨hkEq, hInv'⟩ := stepCtzBind_op_inv hEq hs hInv hm hop
          exact ih (Or.inl ⟨oA, st', stPre, rest, hkEq, hVal, hInv', hBr, hSome, hEnd⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; cases hEq
      | cons b rest =>
        simp only [validateCtzBinds, Option.bind_eq_bind] at hVal
        cases hs : stepCtzState cert.xId cert.accId st b with
        | none => simp [hs] at hVal
        | some st' =>
          simp only [hs, Option.bind_some] at hVal
          obtain ⟨hkEq, hInv'⟩ := stepCtzBind_op_inv hEq hs hInv hm hop
          exact ih (Or.inr ⟨oA, st', stEnd, rest, hkEq, hVal, hInv', hXN⟩)
  | @cases env jps h scrut scrutVal alts def? env' branch Q hsc hmc hbr ih =>
    rintro (⟨oA, st, stPre, bnds, hEq, hVal, hInv, hBr, hSome, hEnd⟩ | ⟨oA, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
      | nil =>
        simp only [validateCtzBinds, Option.some.injEq] at hVal; subst hVal
        cases hcb : cert.branch with
        | guardEqZero _ _ _ => simp [rebuildCtzBinds, hcb] at hEq
        | guardNonZero _ => simp [rebuildCtzBinds, hcb] at hEq
        | casesFlag flagV retOnZero =>
          cases retOnZero; · simp [hcb] at hBr
          simp only [hcb] at hBr hEq
          injection hEq with e1 e2 e3; subst e1 e2 e3
          obtain ⟨x, hx0, hflg⟩ := hInv.hflg0 _ hBr
          have hx0' := some_word_inj hx0; subst hx0'
          rw [hflg] at hsc; injection hsc with hsc'; subst hsc'
          simp only [show (((0#64 : BitVec 64) &&& 1#64) == 0#64) = true by decide, ↓reduceIte,
            matchCases, Lit.normalized, evalLit] at hmc
          try simp only [Bool.false_eq_true, ↓reduceIte] at hmc
          injection hmc with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
          cases hVS : validateCtzBinds cert.xId cert.accId st cert.stepBinds with
          | none => simp [hVS] at hSome
          | some stEnd =>
            exact ih (Or.inr ⟨oA, st, stEnd, cert.stepBinds, rfl, hVS, hInv, hEnd stEnd hVS⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; cases hEq
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
  | @guardTrue env jps h cond fast ref Q hg hfast ih =>
    rintro (⟨oA, st, stPre, bnds, hEq, hVal, hInv, hBr, hSome, hEnd⟩ | ⟨oA, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
      | nil =>
        simp only [validateCtzBinds, Option.some.injEq] at hVal; subst hVal
        cases hcb : cert.branch with
        | casesFlag _ _ => simp [rebuildCtzBinds, hcb] at hEq
        | guardEqZero lsbV zeroV lsbLeft =>
          simp only [rebuildCtzBinds, hcb] at hEq; injection hEq with e1 e2 e3; subst e1 e2 e3
          cases hVS : validateCtzBinds cert.xId cert.accId st cert.stepBinds with
          | none => simp [hVS] at hSome
          | some stEnd =>
            exact ih (Or.inr ⟨oA, st, stEnd, cert.stepBinds, rfl, hVS, hInv, hEnd stEnd hVS⟩)
        | guardNonZero lsbV =>
          simp only [rebuildCtzBinds, hcb] at hBr hEq; injection hEq with e1 e2 e3; subst e1 e2 e3
          obtain ⟨x, hx0, hlsb⟩ := hInv.hlsb lsbV hBr
          have hx0' := some_word_inj hx0; subst hx0'
          obtain ⟨va, hva, hRes⟩ := inv_guard_nonZero64 hg
          rw [hlsb] at hva; have hva' := some_word_inj hva; subst hva'; simp at hRes
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; cases hEq
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
  | @guardFalse env jps h cond fast ref Q hg href ih =>
    rintro (⟨oA, st, stPre, bnds, hEq, hVal, hInv, hBr, hSome, hEnd⟩ | ⟨oA, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
      | nil =>
        simp only [validateCtzBinds, Option.some.injEq] at hVal; subst hVal
        cases hcb : cert.branch with
        | casesFlag _ _ => simp [rebuildCtzBinds, hcb] at hEq
        | guardEqZero lsbV zeroV lsbLeft =>
          simp only [rebuildCtzBinds, hcb, Bool.and_eq_true, beq_iff_eq] at hBr hEq
          injection hEq with e1 e2 e3; subst e1 e2 e3
          obtain ⟨x, hx0, hlsb⟩ := hInv.hlsb lsbV hBr.1
          have hx0' := some_word_inj hx0; subst hx0'
          have hz := hInv.hlits zeroV 0#64 hBr.2
          obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
          cases lsbLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
          · rw [hz] at hva; rw [hlsb] at hvb
            have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2; simp at hRes
          · rw [hlsb] at hva; rw [hz] at hvb
            have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2; simp at hRes
        | guardNonZero lsbV =>
          simp only [rebuildCtzBinds, hcb] at hEq; injection hEq with e1 e2 e3; subst e1 e2 e3
          cases hVS : validateCtzBinds cert.xId cert.accId st cert.stepBinds with
          | none => simp [hVS] at hSome
          | some stEnd =>
            exact ih (Or.inr ⟨oA, st, stEnd, cert.stepBinds, rfl, hVS, hInv, hEnd stEnd hVS⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; cases hEq
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
  | @callInternal env jps h dst ty fn args argVals d' calleeEnv k Q Qmid hargs hfind hbind hCallee _ ihCallee _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, st, stEnd, bnds, hEq, hVal, hInv, hXN⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; split at hEq <;> cases hEq
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
    · cases bnds with
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
      | nil =>
        simp only [validateCtzBinds, Option.some.injEq] at hVal; subst hVal
        dsimp [rebuildCtzBinds] at hEq
        injection hEq with _ _ eFn eArgs _; subst eFn eArgs
        rw [hfindD] at hfind; injection hfind with hdEq; subst hdEq
        obtain ⟨x, hx0, hxnLk⟩ := hInv.hxn cert.xNext hXN
        have hx0' := some_word_inj hx0; subst hx0'
        have h0sh : (0#64 : BitVec 64) >>> 1 = 0#64 := rfl
        rw [h0sh] at hxnLk
        have hcX0 : calleeEnv.lookup? cert.xId = some (.word .i64 0#64) := by
          rw [hParams] at hbind
          cases hf : cert.xFirst <;>
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpm hargs
          · obtain ⟨v1, v2, _, hv2, rfl⟩ := inv_mapM2 hargs
            rw [hxnLk] at hv2; cases hv2
            simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
            rw [hpm.1]; exact lookup_self ..
          · obtain ⟨v1, v2, hv1, _, rfl⟩ := inv_mapM2 hargs
            rw [hxnLk] at hv1; cases hv1
            simp only [bindParamList, Option.some.injEq] at hbind; subst hbind
            rw [hpm.1, lookup_ne hpNe]; exact lookup_self ..
        have hCalNode : ZeroCtzNode d cert calleeEnv d.body := by
          refine Or.inl ⟨calleeEnv.lookup? cert.accId, ⟨[], [], [], [], [], []⟩, stPre0, cert.preBinds, hBody, hVP0, ?_, hBr0,
            by simp [hVS0], fun sE hsE => by rw [hVS0] at hsE; cases hsE; exact hXN0⟩
          exact ⟨hcX0, rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
                 (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        exact ihCallee hCalNode
  | @callExtern env jps h dst ty fn args argVals k Q Qmid _ hnone _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩)
    · cases bnds with
      | nil => dsimp [rebuildCtzBinds] at hEq; split at hEq <;> cases hEq
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
    · cases bnds with
      | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq
      | nil =>
        dsimp [rebuildCtzBinds] at hEq; injection hEq with _ _ eFn _ _; subst eFn
        rw [hfindD] at hnone; cases hnone
  | ret _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | alloc _ _ _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | reuse _ _ _ _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | rcInc _ _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | rcDec _ _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | jp _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)
  | jmp _ _ _ _ _ =>
    rintro (⟨_, _, _, bnds, hEq, _, _, _, _, _⟩ | ⟨_, _, _, bnds, hEq, _, _, _⟩) <;>
      (cases bnds with
       | nil => dsimp [rebuildCtzBinds] at hEq; try (split at hEq <;> cases hEq); try cases hEq
       | cons b _ => cases b <;> dsimp [rebuildCtzBinds] at hEq <;> cases hEq)

private theorem ctz_zero_impossible {progR : ProgEnv} {d : Decl} {cert : CtzShiftCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validCtzCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildCtzBody d.name cert)
    (hx0 : env.lookup? cert.xId = some (.word .i64 0#64))
    (hER : OmniEval progR env jps h d.body Q) : False := by
  have hSub : ∃ stPre stEnd,
      validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds = some stPre ∧
      (match cert.branch with
       | .casesFlag flagV true => stPre.flg0Vars.contains flagV
       | .casesFlag _ false => false
       | .guardEqZero lsbV zeroV _ => stPre.lsbVars.contains lsbV && lookupLit64? stPre.lits zeroV == some 0#64
       | .guardNonZero lsbV => stPre.lsbVars.contains lsbV) = true ∧
      validateCtzBinds cert.xId cert.accId stPre cert.stepBinds = some stEnd ∧
      stEnd.xNexts.contains cert.xNext = true := by
    unfold validCtzCert at hValid; split at hValid; · cases hValid
    cases hp : d.params with
    | nil => simp [hp] at hValid
    | cons p0 ps =>
      cases ps with
      | nil => simp [hp] at hValid
      | cons p1 ps2 =>
        cases ps2 with
        | cons _ _ => simp [hp] at hValid
        | nil =>
          simp only [hp] at hValid
          try dsimp only at hValid
          split at hValid; · cases hValid
          have hpmB : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                       else cert.xId == p1.id && cert.accId == p0.id) = true := by
            cases hb : (if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
                        else cert.xId == p1.id && cert.accId == p0.id)
            · simp [hb] at hValid
            · rfl
          simp only [hpmB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
          cases h1 : validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds with
          | none => simp [h1] at hValid
          | some stPre =>
            rw [h1] at hValid; dsimp only at hValid
            have hUnpackIf : ∀ {b r : Bool}, (if !b then false else r) = true → b = true ∧ r = true := by
              intro b r h; cases b <;> cases r <;> cases h; exact ⟨rfl, rfl⟩
            obtain ⟨hbr, hValid⟩ := hUnpackIf hValid
            cases h2 : validateCtzBinds cert.xId cert.accId stPre cert.stepBinds with
            | none => simp [h2] at hValid
            | some stEnd =>
              rw [h2] at hValid; simp only [Bool.and_eq_true] at hValid
              exact ⟨stPre, stEnd, rfl, hbr, h2, hValid.1⟩
  obtain ⟨stPre, stEnd, hVP, hBr, hVS, hXN⟩ := hSub
  refine ctz_zero_no_omniEval hfindD hValid hBody hER (Or.inl ⟨env.lookup? cert.accId, ⟨[], [], [], [], [], []⟩, stPre, cert.preBinds,
    hBody, hVP, ?_, hBr, by simp [hVS], fun sE hsE => by rw [hVS] at hsE; cases hsE; exact hXN⟩)
  exact ⟨hx0, rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
         (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private def ctzMeasure (x : BitVec 64) : Nat :=
  popSum64 (((~~~x) &&& (x - 1#64)).toNat)

private theorem ctz_eval_word {progR : ProgEnv} {d : Decl} {cert : CtzShiftCert} {h : Heap}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hValid : validCtzCert d (d.maxVar + 1) cert = true)
    (hBody : d.body = rebuildCtzBody d.name cert) :
    ∀ (n : Nat) {env : VarEnv} {jps : JPEnv} {Q : Val → Heap → Prop} (x acc : BitVec 64),
      ctzMeasure x ≤ n →
      env.lookup? cert.xId = some (.word .i64 x) →
      env.lookup? cert.accId = some (.word .i64 acc) →
      OmniEval progR env jps h d.body Q →
      Q (.word .i64 (acc + ctzSwar64 x)) h
  | 0, env, jps, Q, x, acc, hle, hx, ha, hER => by
    obtain ⟨_, hCases⟩ := ctz_peel hfindD hValid hBody hER
    rcases hCases with ⟨x', accVal, hodd, hx', ha', _, hQ⟩ | ⟨x', acc', cEnv, Qm, hev, hx', _, hcX, _, hCal, _⟩
    · rw [hx] at hx'; cases some_word_inj hx'
      rw [ha] at ha'; injection ha' with haEq; subst haEq
      rw [ctzSwar64_odd_zero hodd, BitVec.add_zero]; exact hQ
    · rw [hx] at hx'; cases some_word_inj hx'
      have hxNe : x ≠ 0#64 := fun h0 => by subst h0; exact ctz_zero_impossible hfindD hValid hBody hx hER
      obtain ⟨_, hDec, _⟩ := ctzSwar64_even_step hxNe hev
      change ctzMeasure (x >>> 1) + 1 = ctzMeasure x at hDec
      omega
  | n + 1, env, jps, Q, x, acc, hle, hx, ha, hER => by
    obtain ⟨_, hCases⟩ := ctz_peel hfindD hValid hBody hER
    rcases hCases with ⟨x', accVal, hodd, hx', ha', _, hQ⟩ | ⟨x', acc', cEnv, Qm, hev, hx', ha', hcX, hcA, hCal, hK⟩
    · rw [hx] at hx'; cases some_word_inj hx'
      rw [ha] at ha'; injection ha' with haEq; subst haEq
      rw [ctzSwar64_odd_zero hodd, BitVec.add_zero]; exact hQ
    · rw [hx] at hx'; cases some_word_inj hx'
      rw [ha] at ha'; cases some_word_inj ha'
      have hxNe : x ≠ 0#64 := fun h0 => by subst h0; exact ctz_zero_impossible hfindD hValid hBody hx hER
      obtain ⟨_, hDec, hStep⟩ := ctzSwar64_even_step hxNe hev
      change ctzMeasure (x >>> 1) + 1 = ctzMeasure x at hDec
      have hSub := ctz_eval_word hfindD hValid hBody n (x >>> 1) (acc + 1#64)
        (by omega) hcX hcA hCal
      have hAdd : (acc + 1#64) + ctzSwar64 (x >>> 1) = acc + ctzSwar64 x := by
        rw [BitVec.add_assoc, BitVec.add_comm 1#64 _, hStep]
      rw [hAdd] at hSub
      exact hK _ hSub

/-- **`OmniEval` Refinement for `matchCtzDecl?`**:
replaces any certified self-tail-recursive trailing-zeros declaration with `x != 0`-guarded
branchless 64-bit SWAR `popcount(~x & (x - 1))` (`0` recursive calls, preserving `x = 0` divergence). -/
theorem ctzDecl_refine {progR progO : ProgEnv} {d : Decl} {cert : CtzShiftCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hm : matchCtzDecl? d = some cert)
    (hER : OmniEval progR env jps h d.body Q) :
    OmniEval progO env jps h (buildSwarCtz64Body (d.maxVar + 1) (d.body.maxJp + 1) cert.xId cert.accId) Q := by
  unfold matchCtzDecl? at hm
  cases hex : extractCtzCert? d with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    have hBody := Code.exactEq_sound _ _ hOk.2
    obtain ⟨⟨hxLt, haLt⟩, hCases⟩ := ctz_peel hfindD hOk.1 hBody hER
    rcases hCases with ⟨x, accVal, hodd, hx, ha, hwf, hQ⟩ | ⟨x, acc, _, _, hev, hx, ha, _, _, _, _⟩
    · exact buildSwarCtz64Body_odd hxLt haLt hx hodd ha hwf hQ
    · have hxNe : x ≠ 0#64 := fun h0 => by subst h0; exact ctz_zero_impossible hfindD hOk.1 hBody hx hER
      have hQ := ctz_eval_word hfindD hOk.1 hBody (ctzMeasure x) x acc (Nat.le_refl _) hx ha hER
      exact buildSwarCtz64Body_even hxLt haLt hx hxNe hev ha hQ

private theorem jmp_stall_diverges {prog : ProgEnv} {nj0 : JoinPointId}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env jps h c Q) :
    c = .jmp nj0 [] →
    ∀ capEnv capJps,
      jps.find? (fun e => e.id == nj0) =
        some (JPEntry.mk nj0 [] capEnv capJps (.jmp nj0 [])) → False := by
  induction hEv with
  | jmp _ hfind _ _ ih =>
    intro hc capEnv capJps hf
    injection hc with hid _
    subst hid
    rw [hf] at hfind
    injection hfind with he
    injection he with _ h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ih rfl capEnv capJps (by simp [List.find?, JPEntry.id])
  | _ => intro hc; nomatch hc

/-- Optimized `buildSwarCtz64Body` preserves exact `OmniEval` divergence on `x = 0` (`¬ OmniEval ...`). -/
theorem ctzOpt_zero_diverges {prog : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {xId accId : VarId} {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hx0 : env.lookup? xId = some (.word .i64 0#64)) :
    ¬ OmniEval prog env jps h (buildSwarCtz64Body nv0 nj0 xId accId) Q := by
  intro hEv
  unfold buildSwarCtz64Body at hEv
  cases hEv with
  | guardTrue hg _ => simp [evalGuard, hx0] at hg
  | guardFalse _ hJp =>
    cases hJp with
    | jp hJmp =>
      exact jmp_stall_diverges hJmp rfl env jps (by simp [List.find?, JPEntry.id])

/-- Representative self-tail-recursive trailing-zeros declaration `ctz(x, acc)` without an `x == 0` guard. -/
def ctzSampleDecl : Decl :=
  { name := "ctz_loop"
  , params := [⟨0, "x", .scalar .i64, false⟩, ⟨1, "acc", .scalar .i64, false⟩]
  , retTy := .scalar .i64
  , body :=
      .letLit 2 (.scalar .i64) (.word .i64 1#64) <|
      .letOp 3 (.scalar .i64) (.band .i64) [0, 2] <|
      .guard (.nonZero .i64 3)
        (.ret 1)
        (.letOp 4 (.scalar .i64) (.lshr .i64) [0, 2] <|
         .letOp 5 (.scalar .i64) (.add .i64) [1, 2] <|
         .call 6 (.scalar .i64) "ctz_loop" [4, 5] (.ret 6)) }

/-- Certificate witnessing `ctzSampleDecl` under `validCtzCert` + `rebuildCtzBody`. -/
def ctzSampleCert : CtzShiftCert :=
  { xId := 0
  , accId := 1
  , xFirst := true
  , preBinds := [.lit64 2 1#64, .bandLsb 3 2 true]
  , branch := .guardNonZero 3
  , stepBinds := [.lshrX1 4 2, .addAcc1 5 2 true]
  , xNext := 4
  , accNext := 5
  , callDst := 6 }

/-- **Two-Sided `FALSE_GOAL` Regression**: both unguarded `ctz_loop(0, acc)` self-recursion AND
its `x != 0`-guarded `buildSwarCtz64Body` replacement have **zero** terminating `OmniEval`
derivations at `x = 0` (`¬ OmniEval ...`), while on nonzero `x = 8#64` (`acc = 10#64`)
`buildSwarCtz64Body` evaluates straight-line to `13#64`. -/
theorem false_goal_ctz_zero_diverges :
    validCtzCert ctzSampleDecl (ctzSampleDecl.maxVar + 1) ctzSampleCert = true ∧
    ctzSampleDecl.body = rebuildCtzBody ctzSampleDecl.name ctzSampleCert ∧
    (∀ (h : Heap) (Q : Val → Heap → Prop),
      ¬ OmniEval { decls := [ctzSampleDecl] } [(0, .word .i64 0#64), (1, .word .i64 10#64)] [] h
          ctzSampleDecl.body Q) ∧
    (∀ (h : Heap) (Q : Val → Heap → Prop),
      ¬ OmniEval {} [(0, .word .i64 0#64), (1, .word .i64 10#64)] [] h
          (buildSwarCtz64Body (ctzSampleDecl.maxVar + 1) (ctzSampleDecl.body.maxJp + 1)
            ctzSampleCert.xId ctzSampleCert.accId) Q) ∧
    OmniEval {} [(0, .word .i64 8#64), (1, .word .i64 10#64)] [] {}
      (buildSwarCtz64Body (ctzSampleDecl.maxVar + 1) (ctzSampleDecl.body.maxJp + 1)
        ctzSampleCert.xId ctzSampleCert.accId)
      (fun v _ => v = .word .i64 13#64) := by
  refine ⟨rfl, rfl, fun h Q hEv => ?_, fun _ _ => ctzOpt_zero_diverges rfl, ?_⟩
  · exact ctz_zero_impossible (d := ctzSampleDecl) (cert := ctzSampleCert) rfl rfl rfl rfl hEv
  · exact buildSwarCtz64Body_even (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide)

/-! ## 4. Recognizer C2 Soundness (`f2ShiftXor4_refine` + `walkF2Code_refine`) -/

private theorem applyF2PreLits_inv {prog : ProgEnv} {sId remId : VarId}
    {lits : List (VarId × ScalarTy × BitVec 64)} {m mOut : TypedLitMap} {afterPre : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hApp : applyF2PreLits sId remId m lits = some mOut)
    (hLits : ∀ v s bv, lookupTypedLit? m v = some (s, bv) → env.lookup? v = some (.word s bv))
    (hEv : OmniEval prog env jps h (wrapF2PreLits lits afterPre) Q) :
    ∃ envPre,
      envPre.lookup? sId = env.lookup? sId ∧
      envPre.lookup? remId = env.lookup? remId ∧
      (∀ v s bv, lookupTypedLit? mOut v = some (s, bv) → envPre.lookup? v = some (.word s bv)) ∧
      OmniEval prog envPre jps h afterPre Q := by
  induction lits generalizing m env with
  | nil =>
    simp only [applyF2PreLits, Option.some.injEq] at hApp; subst hApp
    exact ⟨env, rfl, rfl, hLits, hEv⟩
  | cons hd tl ih =>
    rcases hd with ⟨dst, s, bv⟩
    simp only [applyF2PreLits] at hApp
    split at hApp; · cases hApp
    rename_i hne; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    cases hEv with
    | letLit hk =>
      have hLits' : ∀ v s' bv', lookupTypedLit? (bindTypedLit m dst s bv) v = some (s', bv') →
          (env.bind dst (evalLit (.word s bv))).lookup? v = some (.word s' bv') := by
        intro v s' bv' hl
        rw [lookupTypedLit_bind] at hl; rw [lookup_bind]
        by_cases hv : v = dst
        · simp [hv] at hl ⊢; rcases hl with ⟨rfl, rfl⟩; simp [evalLit]
        · simp [hv] at hl ⊢; exact hLits v s' bv' hl
      obtain ⟨envPre, hsE, hrE, hLO, hEO⟩ := ih hApp hLits' hk
      exact ⟨envPre, hsE.trans (lookup_ne (Ne.symm hne.1)), hrE.trans (lookup_ne (Ne.symm hne.2)), hLO, hEO⟩

private structure F2StateInv (sTy : ScalarTy) (poly : BitVec 64) (origS : Option Val) (rem : BitVec 64)
    (sId remId : VarId) (st : F2SymState) (env : VarEnv) : Prop where
  hs : env.lookup? sId = origS
  hr : env.lookup? remId = some (.word .i64 rem)
  hlits : ∀ v s bv, lookupTypedLit? st.lits v = some (s, bv) → env.lookup? v = some (.word s bv)
  hremN : ∀ v, st.remNexts.contains v = true → env.lookup? v = some (.word .i64 (rem - 1#64))
  hlsbs : ∀ v, st.lsbs.contains v = true →
    ∃ s0, origS = some (.word sTy s0) ∧ env.lookup? v = some (.word sTy (sTy.clamp (s0 &&& 1#64)))
  hcmps : ∀ v, st.cmpLsbs.contains v = true →
    ∃ s0, origS = some (.word sTy s0) ∧
      env.lookup? v = some (.word .i1 (if (sTy.clamp s0 &&& 1#64) == 1#64 then 1#64 else 0#64))
  hflgs : ∀ v, st.flagLsbs.contains v = true →
    ∃ s0, origS = some (.word sTy s0) ∧
      env.lookup? v = some (.word .i8 (if (sTy.clamp s0 &&& 1#64) == 1#64 then 1#64 else 0#64))
  hshrs : ∀ v, st.shrs.contains v = true →
    ∃ s0, origS = some (.word sTy s0) ∧ env.lookup? v = some (.word sTy (sTy.clamp ((sTy.clamp s0) >>> 1)))
  hxors : ∀ v, st.xoreds.contains v = true →
    ∃ s0, origS = some (.word sTy s0) ∧
      env.lookup? v = some (.word sTy (sTy.clamp (sTy.clamp ((sTy.clamp s0) >>> 1) ^^^ sTy.clamp poly)))

private theorem clamp_and_1 (sTy : ScalarTy) (s0 : BitVec 64)
    (hTy : sTy = .i32 ∨ sTy = .i64) :
    sTy.clamp (sTy.clamp (s0 &&& 1#64)) = sTy.clamp s0 &&& 1#64 := by
  rcases hTy with rfl | rfl
  · unfold ScalarTy.clamp ScalarTy.mask64
    simp only [BitVec.and_assoc]
    rfl
  · simp only [clamp64]

private theorem shiftMask_1 (sTy : ScalarTy) (hTy : sTy = .i32 ∨ sTy = .i64) :
    (1#64 &&& sTy.shiftMask64) = 1#64 := by
  rcases hTy with rfl | rfl <;> decide

private theorem clamp_one_sTy (sTy : ScalarTy) (hTy : sTy = .i32 ∨ sTy = .i64) :
    sTy.clamp 1#64 = 1#64 := by
  rcases hTy with rfl | rfl <;> decide

private theorem rebuildF2Binds_inv {prog : ProgEnv} {sTy : ScalarTy} {poly : BitVec 64}
    {sId remId : VarId} {origS : Option Val} {rem : BitVec 64}
    {bnds : List F2Bind} {st stEnd : F2SymState} {k : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hTy : sTy = .i32 ∨ sTy = .i64)
    (hVal : validateF2Binds sTy poly sId remId st bnds = some stEnd)
    (hInv : F2StateInv sTy poly origS rem sId remId st env)
    (hEv : OmniEval prog env jps h (rebuildF2Binds sTy sId remId bnds k) Q) :
    ∃ envEnd, F2StateInv sTy poly origS rem sId remId stEnd envEnd ∧ OmniEval prog envEnd jps h k Q := by
  induction bnds generalizing st env with
  | nil =>
    simp only [validateF2Binds, Option.some.injEq] at hVal; subst hVal
    exact ⟨env, hInv, hEv⟩
  | cons b rest ih =>
    simp only [validateF2Binds, Option.bind_eq_bind] at hVal
    cases hStep : stepF2SymState sTy poly sId remId st b with
    | none => simp [hStep] at hVal
    | some st' =>
      simp only [hStep, Option.bind_some] at hVal
      have hErase : ∀ (dst : VarId) (vVal : Val),
          dst ≠ sId → dst ≠ remId →
          let e' := env.bind dst vVal
          let s0 := eraseF2Var st dst
          F2StateInv sTy poly origS rem sId remId s0 e' := by
        intro dst vVal hns hnr
        refine ⟨by rw [lookup_ne (Ne.symm hns)]; exact hInv.hs,
                by rw [lookup_ne (Ne.symm hnr)]; exact hInv.hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v s bv hl; dsimp [eraseF2Var] at hl; rw [lookupTypedLit_erase] at hl
          by_cases hv : v = dst; · simp [hv] at hl
          · simp [hv] at hl; rw [lookup_ne hv]; exact hInv.hlits v s bv hl
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hremN v hv
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hlsbs v hv
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hcmps v hv
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hflgs v hv
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hshrs v hv
        · intro v hv; dsimp [eraseF2Var] at hv
          have hvne : v ≠ dst := by intro he; subst he; simp [List.contains_eq_mem, List.mem_filter] at hv
          rw [lookup_ne hvne]; rw [contains_filter_ne hvne] at hv; exact hInv.hxors v hv
      cases b with
      | lit dst ty bv =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hne; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
        cases hEv with
        | letLit hk =>
          have hE := hErase dst (evalLit (.word ty bv)) hne.1 hne.2
          refine ih hVal { hE with hlits := ?_ } hk
          intro v s' bv' hl; rw [lookupTypedLit_bind] at hl
          by_cases hv : v = dst
          · subst hv; simp at hl; rcases hl with ⟨rfl, rfl⟩; simp [lookup_self, evalLit]
          · simp [hv] at hl; exact hE.hlits v s' bv' hl
      | subRem1 dst one64 =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hns, hnr⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
          rw [hInv.hr] at hv1; rw [hInv.hlits one64 .i64 1#64 hone] at hv2; cases hv1; cases hv2
          obtain ⟨_, _, h1, h2, rfl⟩ := inv_sub64 hop
          cases word_val_inj h1; cases word_val_inj h2
          have hE := hErase dst (.word .i64 (rem - 1#64)) hns hnr
          refine ih hVal { hE with hremN := ?_ } hk
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact lookup_self ..
          · exact hE.hremN v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')
      | bandLsb dst oneS sLeft =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hns, hnr⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨s0, hsO, hk'⟩ : ∃ s0, origS = some (.word sTy s0) ∧
              OmniEval prog (env.bind dst (.word sTy (sTy.clamp (s0 &&& 1#64)))) jps h
                (rebuildF2Binds sTy sId remId rest k) Q := by
            cases sLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneS sTy 1#64 hone] at hv1; cases hv1
              obtain ⟨_, s0, h1, h2, hout⟩ := inv_band_s hop; subst h2
              cases word_val_inj h1
              rw [BitVec.and_comm] at hout; rw [hout] at hk
              exact ⟨s0, hInv.hs.symm.trans hv2, hk⟩
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneS sTy 1#64 hone] at hv2; cases hv2
              obtain ⟨s0, _, h1, h2, hout⟩ := inv_band_s hop; subst h1
              cases word_val_inj h2
              rw [hout] at hk
              exact ⟨s0, hInv.hs.symm.trans hv1, hk⟩
          have hE := hErase dst (.word sTy (sTy.clamp (s0 &&& 1#64))) hns hnr
          refine ih hVal { hE with hlsbs := ?_ } hk'
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨s0, hsO, lookup_self ..⟩
          · exact hE.hlsbs v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')
      | eqLsb1 dst lsbV oneS lsbLeft =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨⟨hns, hnr⟩, hlsbB⟩, hone⟩
        obtain ⟨s0, hsO, hlsbLk⟩ := hInv.hlsbs lsbV (bool_true_of_not_false hlsbB)
        cases hEv with
        | letOp hm hop hk =>
          have hk' : OmniEval prog (env.bind dst (.word .i1 (if (sTy.clamp s0 &&& 1#64) == 1#64 then 1#64 else 0#64))) jps h
              (rebuildF2Binds sTy sId remId rest k) Q := by
            cases lsbLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hInv.hlits oneS sTy 1#64 hone] at hv1; rw [hlsbLk] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
              cases word_val_inj h1; cases word_val_inj h2
              rw [clamp_one_sTy sTy hTy, clamp_and_1 sTy s0 hTy] at hout
              have hcomm : (1#64 == (sTy.clamp s0 &&& 1#64)) = ((sTy.clamp s0 &&& 1#64) == 1#64) := by
                cases hb : ((sTy.clamp s0 &&& 1#64) == 1#64)
                · exact beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hb))
                · exact beq_iff_eq.mpr (beq_iff_eq.mp hb).symm
              rw [hcomm] at hout; rwa [hout] at hk
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hlsbLk] at hv1; rw [hInv.hlits oneS sTy 1#64 hone] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_eq_prim hop
              cases word_val_inj h1; cases word_val_inj h2
              rw [clamp_one_sTy sTy hTy, clamp_and_1 sTy s0 hTy] at hout; rwa [hout] at hk
          have hE := hErase dst (.word .i1 (if (sTy.clamp s0 &&& 1#64) == 1#64 then 1#64 else 0#64)) hns hnr
          refine ih hVal { hE with hcmps := ?_ } hk'
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨s0, hsO, lookup_self ..⟩
          · exact hE.hcmps v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')
      | zextFlag dst cmpV =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc
        rcases hc with ⟨⟨hns, hnr⟩, hcmpB⟩
        obtain ⟨s0, hsO, hcmpLk⟩ := hInv.hcmps cmpV (bool_true_of_not_false hcmpB)
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm
          rw [hcmpLk] at hvc; cases hvc
          obtain ⟨_, h1, hout⟩ := inv_zext_i1_i8 hop
          cases word_val_inj h1
          rw [clamp_i1_bool] at hout; rw [hout] at hk
          have hE := hErase dst (.word .i8 (if (sTy.clamp s0 &&& 1#64) == 1#64 then 1#64 else 0#64)) hns hnr
          refine ih hVal { hE with hflgs := ?_ } hk
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨s0, hsO, lookup_self ..⟩
          · exact hE.hflgs v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')
      | lshrS1 dst oneS =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨hns, hnr⟩, hone⟩
        cases hEv with
        | letOp hm hop hk =>
          obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
          rw [hInv.hlits oneS sTy 1#64 hone] at hv2; cases hv2
          obtain ⟨s0, _, h1, h2, hout⟩ := inv_lshr_s hop; subst h1
          cases word_val_inj h2
          rw [shiftMask_1 sTy hTy, BitVec.ushiftRight_eq'] at hout
          have h1 : (sTy.clamp s0) >>> (1#64 : BitVec 64).toNat = (sTy.clamp s0) >>> 1 := rfl
          rw [h1] at hout; rw [hout] at hk
          have hsO : origS = some (.word sTy s0) := hInv.hs.symm.trans hv1
          have hE := hErase dst (.word sTy (sTy.clamp ((sTy.clamp s0) >>> 1))) hns hnr
          refine ih hVal { hE with hshrs := ?_ } hk
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨s0, hsO, lookup_self ..⟩
          · exact hE.hshrs v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')
      | bxorPoly dst shrV polyV shrLeft =>
        simp only [stepF2SymState] at hStep; split at hStep; · cases hStep
        rename_i hc; injection hStep with hst'; subst hst'
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hc
        rcases hc with ⟨⟨⟨hns, hnr⟩, hshrB⟩, hpoly⟩
        obtain ⟨s0, hsO, hshrLk⟩ := hInv.hshrs shrV (bool_true_of_not_false hshrB)
        have hpolyLk := hInv.hlits polyV sTy (sTy.clamp poly) hpoly
        cases hEv with
        | letOp hm hop hk =>
          have hk' : OmniEval prog (env.bind dst (.word sTy (sTy.clamp (sTy.clamp ((sTy.clamp s0) >>> 1) ^^^ sTy.clamp poly)))) jps h
              (rebuildF2Binds sTy sId remId rest k) Q := by
            cases shrLeft
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hpolyLk] at hv1; rw [hshrLk] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_bxor_s hop
              cases word_val_inj h1; cases word_val_inj h2
              rw [BitVec.xor_comm] at hout; rwa [hout] at hk
            · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm
              rw [hshrLk] at hv1; rw [hpolyLk] at hv2; cases hv1; cases hv2
              obtain ⟨_, _, h1, h2, hout⟩ := inv_bxor_s hop
              cases word_val_inj h1; cases word_val_inj h2
              rwa [hout] at hk
          have hE := hErase dst (.word sTy (sTy.clamp (sTy.clamp ((sTy.clamp s0) >>> 1) ^^^ sTy.clamp poly))) hns hnr
          refine ih hVal { hE with hxors := ?_ } hk'
          intro v hv; dsimp [eraseF2Var] at hv ⊢; rw [contains_cons_filter] at hv
          rcases hv with rfl | ⟨hv', hvne⟩
          · exact ⟨s0, hsO, lookup_self ..⟩
          · exact hE.hxors v (by dsimp [eraseF2Var]; rw [contains_filter_ne hvne]; exact hv')

private def bindF2Env (cert : F2ShiftXorCert) (p0 p1 : Param) (capEnv : VarEnv)
    (vS vR : Val) : VarEnv :=
  if cert.sFirst then (capEnv.bind p0.id vS).bind p1.id vR
  else (capEnv.bind p0.id vR).bind p1.id vS

private theorem bindF2Env_lookup {cert : F2ShiftXorCert} {p0 p1 : Param}
    (hpNe : p0.id ≠ p1.id) (capEnv : VarEnv) (vS vR : Val) :
    (bindF2Env cert p0 p1 capEnv vS vR).lookup? (if cert.sFirst then p0 else p1).id = some vS ∧
    (bindF2Env cert p0 p1 capEnv vS vR).lookup? (if cert.sFirst then p1 else p0).id = some vR := by
  unfold bindF2Env
  cases cert.sFirst <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨lookup_self _ _ _, by rw [lookup_ne hpNe]; exact lookup_self _ _ _⟩
  · exact ⟨by rw [lookup_ne hpNe]; exact lookup_self _ _ _, lookup_self _ _ _⟩

private theorem f2_entry_rem {progO : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {cert : F2ShiftXorCert} {p0 p1 : Param} {capEnv : VarEnv} {capJps : JPEnv}
    {vS vR : Val} {h : Heap} {Q : Val → Heap → Prop}
    (hValid : validF2Cert nv0 nj0 cert = true)
    (hParams : cert.params = [p0, p1])
    (hEv : OmniEval progO (bindF2Env cert p0 p1 capEnv vS vR)
      (JPEntry.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert) ::
        capJps.filter (·.id != cert.jId)) h (rebuildF2LoopBody cert) Q) :
    ∃ rem0 : BitVec 64, vR = .word .i64 rem0 := by
  unfold validF2Cert at hValid
  dsimp only at hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  cases hIA : cert.initArgs with
  | nil => simp [hParams, hIA] at hValid
  | cons i0 ias =>
    cases ias with
    | nil => simp [hParams, hIA] at hValid
    | cons i1 ias2 =>
      cases ias2 with
      | cons _ _ => simp [hParams, hIA] at hValid
      | nil =>
        simp only [hParams, hIA] at hValid
        split at hValid; · cases hValid
        rename_i hpNeB; have hpNe : p0.id ≠ p1.id := by simpa [beq_iff_eq] using hpNeB
        let sId := (if cert.sFirst then p0 else p1).id
        let remId := (if cert.sFirst then p1 else p0).id
        have hsIdEq : sId = (if cert.sFirst then (p0.id, p1.id) else (p1.id, p0.id)).1 := by
          dsimp only [sId]; cases cert.sFirst <;> rfl
        have hrIdEq : remId = (if cert.sFirst then (p0.id, p1.id) else (p1.id, p0.id)).2 := by
          dsimp only [remId]; cases cert.sFirst <;> rfl
        have hValidAfterTy :
            (match applyF2PreLits sId remId [] cert.preLits with
             | none => false
             | some preMap =>
               let hdrMap? : Option TypedLitMap :=
                 match cert.header with
                 | .casesEqZero cmpV flagV zV _ _ =>
                   if cmpV != sId && cmpV != remId &&
                      flagV != sId && flagV != remId &&
                      cmpV != flagV && lookupTypedLit? preMap zV == some (.i64, 0#64) then
                     some (eraseTypedLit (eraseTypedLit preMap cmpV) flagV)
                   else none
                 | .guardEqZero zV _ =>
                   if lookupTypedLit? preMap zV == some (.i64, 0#64) then some preMap else none
                 | .guardNonZero => some preMap
               match hdrMap? >>= fun hm =>
                 validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
               | none => false
               | some stPre =>
                 if !stPre.flagLsbs.contains cert.flagVar then false
                 else
                   match validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm0Binds,
                         validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm1Binds with
                   | some st0, some st1 =>
                     st0.shrs.contains cert.shr0Var &&
                     st0.remNexts.contains cert.remNext0 &&
                     st1.xoreds.contains cert.xor1Var &&
                     st1.remNexts.contains cert.remNext1
                   | _, _ => false) = true := by
          cases hf : cert.sFirst
          · simp only [sId, remId, hf, Bool.false_eq_true, ↓reduceIte] at hValid ⊢
            have hTyOk : ((p1.ty != .scalar cert.sTy) || (p0.ty != .scalar .i64)) = false := by
              cases hb : ((p1.ty != .scalar cert.sTy) || (p0.ty != .scalar .i64))
              · rfl
              · rw [hb] at hValid; simp at hValid
            simp only [hTyOk, Bool.false_eq_true, ↓reduceIte] at hValid; exact hValid
          · simp only [sId, remId, hf, ↓reduceIte] at hValid ⊢
            have hTyOk : ((p0.ty != .scalar cert.sTy) || (p1.ty != .scalar .i64)) = false := by
              cases hb : ((p0.ty != .scalar cert.sTy) || (p1.ty != .scalar .i64))
              · rfl
              · rw [hb] at hValid; simp at hValid
            simp only [hTyOk, Bool.false_eq_true, ↓reduceIte] at hValid; exact hValid
        clear hValid; have hValid := hValidAfterTy; clear hValidAfterTy
        have hLk0 := bindF2Env_lookup (cert := cert) hpNe capEnv vS vR
        cases hApp : applyF2PreLits sId remId [] cert.preLits with
        | none => simp [hApp] at hValid
        | some preMap =>
          unfold rebuildF2LoopBody at hEv
          simp only [hParams] at hEv
          obtain ⟨envPre, _, hrPre0, _, hAfter⟩ :=
            applyF2PreLits_inv (sId := sId) (remId := remId) hApp
              (fun _ _ _ h => by simp [lookupTypedLit?] at h) hEv
          have hrPre : envPre.lookup? remId = some vR := by
            try rw [← hrIdEq] at hrPre0
            exact hrPre0.trans hLk0.2
          cases hHdr : cert.header with
          | guardNonZero =>
            rw [hHdr] at hAfter
            cases hAfter with
            | guardTrue hg _ | guardFalse hg _ =>
              obtain ⟨va, hva, _⟩ := inv_guard_nonZero64 hg
              rw [← hrIdEq, hrPre] at hva; injection hva with he; exact ⟨va, he⟩
          | guardEqZero zV remLeft =>
            rw [hHdr] at hAfter
            cases hAfter with
            | guardTrue hg _ | guardFalse hg _ =>
              obtain ⟨va, vb, hva, hvb, _⟩ := inv_guard_wordEq64 hg
              cases remLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
              · rw [← hrIdEq, hrPre] at hvb; injection hvb with he; exact ⟨vb, he⟩
              · rw [← hrIdEq, hrPre] at hva; injection hva with he; exact ⟨va, he⟩
          | casesEqZero cmpV flagV zV remLeft exitFirst =>
            rw [hHdr] at hAfter
            cases hAfter with
            | letOp hm hop _ =>
              cases remLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
              · obtain ⟨v1, v2, _, hv2, rfl⟩ := inv_mapM2 hm
                obtain ⟨a, b, rfl, rfl, _⟩ := inv_eq_prim hop
                rw [← hrIdEq, hrPre] at hv2; injection hv2 with he; exact ⟨b, he⟩
              · obtain ⟨v1, v2, hv1, _, rfl⟩ := inv_mapM2 hm
                obtain ⟨a, b, rfl, rfl, _⟩ := inv_eq_prim hop
                rw [← hrIdEq, hrPre] at hv1; injection hv1 with he; exact ⟨a, he⟩

private theorem f2_one_step_peel {progO : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {cert : F2ShiftXorCert} {p0 p1 : Param} {capEnv : VarEnv} {capJps : JPEnv}
    {vS : Val} {rem : BitVec 64} {h : Heap} {Q : Val → Heap → Prop}
    (hValid : validF2Cert nv0 nj0 cert = true)
    (hParams : cert.params = [p0, p1])
    (hRemNe : rem ≠ 0#64)
    (hEv : OmniEval progO (bindF2Env cert p0 p1 capEnv vS (.word .i64 rem))
      (JPEntry.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert) ::
        capJps.filter (·.id != cert.jId)) h (rebuildF2LoopBody cert) Q) :
    ∃ s0 : BitVec 64,
      vS = .word cert.sTy s0 ∧
      OmniEval progO
        (bindF2Env cert p0 p1 capEnv
          (.word cert.sTy (f2ShiftXorStep cert.sTy cert.polyBits s0))
          (.word .i64 (rem - 1#64)))
        (JPEntry.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert) ::
          capJps.filter (·.id != cert.jId)) h (rebuildF2LoopBody cert) Q := by
  unfold validF2Cert at hValid
  dsimp only at hValid
  split at hValid; · cases hValid
  split at hValid; · cases hValid
  rename_i hTyB
  have hTy : cert.sTy = .i32 ∨ cert.sTy = .i64 := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hTyB; exact hTyB
  split at hValid; · cases hValid
  cases hIA : cert.initArgs with
  | nil => simp [hParams, hIA] at hValid
  | cons i0 ias =>
    cases ias with
    | nil => simp [hParams, hIA] at hValid
    | cons i1 ias2 =>
      cases ias2 with
      | cons _ _ => simp [hParams, hIA] at hValid
      | nil =>
        simp only [hParams, hIA] at hValid
        split at hValid; · cases hValid
        rename_i hpNeB; have hpNe : p0.id ≠ p1.id := by simpa [beq_iff_eq] using hpNeB
        let sId := (if cert.sFirst then p0 else p1).id
        let remId := (if cert.sFirst then p1 else p0).id
        have hValidAfterTy :
            (match applyF2PreLits sId remId [] cert.preLits with
             | none => false
             | some preMap =>
               let hdrMap? : Option TypedLitMap :=
                 match cert.header with
                 | .casesEqZero cmpV flagV zV _ _ =>
                   if cmpV != sId && cmpV != remId &&
                      flagV != sId && flagV != remId &&
                      cmpV != flagV && lookupTypedLit? preMap zV == some (.i64, 0#64) then
                     some (eraseTypedLit (eraseTypedLit preMap cmpV) flagV)
                   else none
                 | .guardEqZero zV _ =>
                   if lookupTypedLit? preMap zV == some (.i64, 0#64) then some preMap else none
                 | .guardNonZero => some preMap
               match hdrMap? >>= fun hm =>
                 validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
               | none => false
               | some stPre =>
                 if !stPre.flagLsbs.contains cert.flagVar then false
                 else
                   match validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm0Binds,
                         validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm1Binds with
                   | some st0, some st1 =>
                     st0.shrs.contains cert.shr0Var &&
                     st0.remNexts.contains cert.remNext0 &&
                     st1.xoreds.contains cert.xor1Var &&
                     st1.remNexts.contains cert.remNext1
                   | _, _ => false) = true := by
          cases hf : cert.sFirst
          · simp only [sId, remId, hf, Bool.false_eq_true, ↓reduceIte] at hValid ⊢
            have hTyOk : ((p1.ty != .scalar cert.sTy) || (p0.ty != .scalar .i64)) = false := by
              cases hb : ((p1.ty != .scalar cert.sTy) || (p0.ty != .scalar .i64))
              · rfl
              · rw [hb] at hValid; simp at hValid
            simp only [hTyOk, Bool.false_eq_true, ↓reduceIte] at hValid; exact hValid
          · simp only [sId, remId, hf, ↓reduceIte] at hValid ⊢
            have hTyOk : ((p0.ty != .scalar cert.sTy) || (p1.ty != .scalar .i64)) = false := by
              cases hb : ((p0.ty != .scalar cert.sTy) || (p1.ty != .scalar .i64))
              · rfl
              · rw [hb] at hValid; simp at hValid
            simp only [hTyOk, Bool.false_eq_true, ↓reduceIte] at hValid; exact hValid
        clear hValid; have hValid := hValidAfterTy; clear hValidAfterTy
        have hsIdEq : sId = (if cert.sFirst then (p0.id, p1.id) else (p1.id, p0.id)).1 := by
          dsimp only [sId]; cases cert.sFirst <;> rfl
        have hrIdEq : remId = (if cert.sFirst then (p0.id, p1.id) else (p1.id, p0.id)).2 := by
          dsimp only [remId]; cases cert.sFirst <;> rfl
        have hLk0 := bindF2Env_lookup (cert := cert) hpNe capEnv vS (.word .i64 rem)
        cases hApp : applyF2PreLits sId remId [] cert.preLits with
        | none => simp [hApp] at hValid
        | some preMap =>
          simp only [hApp] at hValid
          try dsimp only at hValid
          let jps1 := JPEntry.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert) ::
            capJps.filter (·.id != cert.jId)
          change OmniEval progO (bindF2Env cert p0 p1 capEnv vS (.word .i64 rem)) jps1 h (rebuildF2LoopBody cert) Q at hEv
          generalize hjps1 : jps1 = jpsOpaque at hEv
          unfold rebuildF2LoopBody at hEv
          simp only [hParams] at hEv
          obtain ⟨envPre, hsPre0, hrPre0, hLPre, hAfter⟩ :=
            applyF2PreLits_inv (sId := sId) (remId := remId) hApp
              (fun _ _ _ h => by simp [lookupTypedLit?] at h) hEv
          have hsPre : envPre.lookup? sId = some vS := by
            try rw [← hsIdEq] at hsPre0
            exact hsPre0.trans hLk0.1
          have hrPre : envPre.lookup? remId = some (.word .i64 rem) := by
            try rw [← hrIdEq] at hrPre0
            exact hrPre0.trans hLk0.2
          let arm0Code := rebuildF2Binds cert.sTy sId remId cert.arm0Binds
            (.jmp cert.jId (f2PairArgs cert.sFirst cert.shr0Var cert.remNext0))
          let arm1Code := rebuildF2Binds cert.sTy sId remId cert.arm1Binds
            (.jmp cert.jId (f2PairArgs cert.sFirst cert.xor1Var cert.remNext1))
          let alt0 : Alt Code := .litAlt (.word .i8 0) arm0Code
          let alt1 : Alt Code := .litAlt (.word .i8 1) arm1Code
          let stepCode := rebuildF2Binds cert.sTy sId remId cert.preBinds
            (.cases cert.flagVar (if cert.zeroFirst then [alt0, alt1] else [alt1, alt0]) none)
          have hFromHdr : ∃ hm envHdr,
              validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds ≠ none ∧
              (match validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
               | none => false
               | some stPre =>
                 if !stPre.flagLsbs.contains cert.flagVar then false
                 else match validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm0Binds,
                            validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm1Binds with
                   | some st0, some st1 =>
                     st0.shrs.contains cert.shr0Var && st0.remNexts.contains cert.remNext0 &&
                     st1.xoreds.contains cert.xor1Var && st1.remNexts.contains cert.remNext1
                   | _, _ => false) = true ∧
              F2StateInv cert.sTy cert.polyBits (some vS) rem sId remId ⟨hm, [], [], [], [], [], []⟩ envHdr ∧
              OmniEval progO envHdr jpsOpaque h stepCode Q := by
            cases hHdr : cert.header with
            | guardNonZero =>
              simp only [hHdr, Option.bind_eq_bind, Option.bind_some] at hValid hAfter
              cases hAfter with
              | guardFalse hg _ =>
                obtain ⟨va, hva, hRes⟩ := inv_guard_nonZero64 hg
                rw [← hrIdEq, hrPre] at hva; cases hva
                exact absurd (bne_eq_false_iff_eq.mp hRes.symm) hRemNe
              | guardTrue _ hStep =>
                cases hVP : validateF2Binds cert.sTy cert.polyBits sId remId ⟨preMap, [], [], [], [], [], []⟩ cert.preBinds with
                | none => simp [sId, remId, hVP] at hValid
                | some stPre =>
                  refine ⟨preMap, envPre, by simp [hVP], by simpa [sId, remId] using hValid, ?_, ?_⟩
                  · exact ⟨hsPre, hrPre, hLPre, (fun _ h => nomatch h), (fun _ h => nomatch h),
                           (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                  · rw [← hsIdEq, ← hrIdEq] at hStep; exact hStep
            | guardEqZero zV remLeft =>
              simp only [hHdr, Option.bind_eq_bind] at hValid hAfter
              cases hz0B : (lookupTypedLit? preMap zV == some (.i64, 0#64))
              · simp [hz0B] at hValid
              simp only [hz0B, ↓reduceIte, Option.bind_some] at hValid
              have hz0 : lookupTypedLit? preMap zV = some (.i64, 0#64) := beq_iff_eq.mp hz0B
              have hzPre := hLPre zV .i64 0#64 hz0
              cases hAfter with
              | guardTrue hg _ =>
                obtain ⟨va, vb, hva, hvb, hRes⟩ := inv_guard_wordEq64 hg
                cases remLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hva hvb
                · rw [hzPre] at hva; rw [← hrIdEq, hrPre] at hvb
                  have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                  exact absurd (beq_iff_eq.mp hRes.symm).symm hRemNe
                · rw [← hrIdEq, hrPre] at hva; rw [hzPre] at hvb
                  have e1 := some_word_inj hva; have e2 := some_word_inj hvb; subst e1 e2
                  exact absurd (beq_iff_eq.mp hRes.symm) hRemNe
              | guardFalse _ hStep =>
                cases hVP : validateF2Binds cert.sTy cert.polyBits sId remId ⟨preMap, [], [], [], [], [], []⟩ cert.preBinds with
                | none => simp [sId, remId, hVP] at hValid
                | some stPre =>
                  refine ⟨preMap, envPre, by simp [hVP], by simpa [sId, remId] using hValid, ?_, ?_⟩
                  · exact ⟨hsPre, hrPre, hLPre, (fun _ h => nomatch h), (fun _ h => nomatch h),
                           (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                  · rw [← hsIdEq, ← hrIdEq] at hStep; exact hStep
            | casesEqZero cmpV flagV zV remLeft exitFirst =>
              simp only [hHdr, Option.bind_eq_bind] at hValid hAfter
              cases hhcB : (cmpV != sId && cmpV != remId &&
                            flagV != sId && flagV != remId &&
                            cmpV != flagV && lookupTypedLit? preMap zV == some (.i64, 0#64))
              · simp [hhcB] at hValid
              simp only [hhcB, ↓reduceIte, Option.bind_some] at hValid
              have hhc := hhcB
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hhc
              rcases hhc with ⟨⟨⟨⟨⟨hcs, hcr⟩, hfs⟩, hfr⟩, hcf⟩, hz0⟩
              have hzPre := hLPre zV .i64 0#64 hz0
              cases hAfter with
              | @letOp _ _ _ _ _ _ _ _ vCmp _ _ hm1 hop1 hk1 =>
                have hvCmp : vCmp = .word .i1 0#64 := by
                  cases remLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                    obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim hop1
                    rw [hzPre] at hv1; rw [← hrIdEq, hrPre] at hv2
                    have e1' := some_word_inj hv1; have e2' := some_word_inj hv2; subst e1' e2'
                    simp only [clamp64, beq_eq_false_iff_ne.mpr (Ne.symm hRemNe), Bool.false_eq_true, ↓reduceIte]
                  · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hm1
                    obtain ⟨a, b, rfl, rfl, rfl⟩ := inv_eq_prim hop1
                    rw [← hrIdEq, hrPre] at hv1; rw [hzPre] at hv2
                    have e1' := some_word_inj hv1; have e2' := some_word_inj hv2; subst e1' e2'
                    simp only [clamp64, beq_eq_false_iff_ne.mpr hRemNe, Bool.false_eq_true, ↓reduceIte]
                rw [hvCmp] at hk1
                cases hk1 with
                | letOp hm2 hop2 hk2 =>
                  obtain ⟨vc, hvc, rfl⟩ := inv_mapM1 hm2
                  rw [lookup_self] at hvc; cases hvc
                  obtain ⟨_, h1, rfl⟩ := inv_zext_i1_i8 hop2; cases word_val_inj h1
                  have hcl0 : ScalarTy.i1.clamp 0#64 = 0#64 := by decide
                  rw [hcl0] at hk2
                  cases hk2 with
                  | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                    rw [lookup_self] at hsc; injection hsc with hsc'; subst hsc'
                    let envHdr := (envPre.bind cmpV (.word .i1 0#64)).bind flagV (.word .i8 0#64)
                    have hmcEq : env' = envHdr ∧ branch = stepCode := by
                      rw [← hsIdEq, ← hrIdEq] at hmc
                      have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                      have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                      have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
                      have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
                      cases exitFirst <;>
                        simp [matchCases, Lit.normalized, evalLit, hcl0, hcl1, he00, he10] at hmc <;>
                        exact ⟨hmc.1.symm, hmc.2.symm⟩
                    rcases hmcEq with ⟨rfl, rfl⟩
                    let hm := eraseTypedLit (eraseTypedLit preMap cmpV) flagV
                    cases hVP : validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
                    | none => simp [sId, remId, hm, hVP] at hValid
                    | some stPre =>
                      refine ⟨hm, envHdr, by simp [hVP], by simpa [sId, remId, hm] using hValid, ?_, ?_⟩
                      · refine ⟨?_, ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                               (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                        · dsimp [envHdr]; rw [lookup_ne (Ne.symm hfs), lookup_ne (Ne.symm hcs)]; exact hsPre
                        · dsimp [envHdr]; rw [lookup_ne (Ne.symm hfr), lookup_ne (Ne.symm hcr)]; exact hrPre
                        · intro v s bv hll; dsimp [hm] at hll
                          rw [lookupTypedLit_erase, lookupTypedLit_erase] at hll
                          by_cases hvf : v = flagV; · simp [hvf] at hll
                          by_cases hvc : v = cmpV; · simp [hvc] at hll
                          simp only [hvf, hvc, ↓reduceIte] at hll
                          dsimp [envHdr]; rw [lookup_ne hvf, lookup_ne hvc]; exact hLPre v s bv hll
                      · exact hbr
          obtain ⟨hm, envHdr, _, hRestOk, hInvHdr, hEvStep⟩ := hFromHdr
          rw [← hjps1] at hEvStep
          cases hVP : validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
          | none => simp [hVP] at hRestOk
          | some stPre =>
            simp only [hVP] at hRestOk
            split at hRestOk; · cases hRestOk
            rename_i hFlgB
            have hFlg : stPre.flagLsbs.contains cert.flagVar = true :=
              bool_true_of_not_false (by simpa using hFlgB)
            cases hV0 : validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm0Binds with
            | none => simp [hV0] at hRestOk
            | some st0 =>
              cases hV1 : validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm1Binds with
              | none => simp [hV0, hV1] at hRestOk
              | some st1 =>
                simp only [hV0, hV1, Bool.and_eq_true] at hRestOk
                rcases hRestOk with ⟨⟨⟨hShr0, hRem0⟩, hXor1⟩, hRem1⟩
                obtain ⟨envMid, hInvMid, hEvCases⟩ := rebuildF2Binds_inv hTy hVP hInvHdr hEvStep
                obtain ⟨s0, hs0Eq, hFlgLk⟩ := hInvMid.hflgs cert.flagVar hFlg
                injection hs0Eq with hvSEq
                refine ⟨s0, hvSEq, ?_⟩
                cases hEvCases with
                | @cases _ _ _ _ _ _ _ env' branch _ hsc hmc hbr =>
                  rw [hFlgLk] at hsc; injection hsc with hsc'; subst hsc'
                  by_cases hBit : (cert.sTy.clamp s0 &&& 1#64) == 1#64
                  · simp only [hBit, ↓reduceIte] at hmc
                    have hmcEq : env' = envMid ∧ branch = arm1Code := by
                      have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                      have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                      have he11 : (Val.word .i8 1#64 == Val.word .i8 1#64) = true := by decide
                      have he01 : (Val.word .i8 0#64 == Val.word .i8 1#64) = false := by decide
                      cases hzf : cert.zeroFirst <;>
                        simp [hzf, alt0, alt1, matchCases, Lit.normalized, evalLit, hcl0, hcl1, he11, he01] at hmc <;>
                        exact ⟨hmc.1.symm, hmc.2.symm⟩
                    rcases hmcEq with ⟨rfl, rfl⟩
                    obtain ⟨envA1, hInvA1, hJmp1⟩ := rebuildF2Binds_inv hTy hV1 hInvMid hbr
                    obtain ⟨s1, hs1Eq, hXorLk⟩ := hInvA1.hxors cert.xor1Var hXor1
                    rw [hvSEq] at hs1Eq; cases some_word_inj hs1Eq
                    have hRemLk := hInvA1.hremN cert.remNext1 hRem1
                    have hStepVal : f2ShiftXorStep cert.sTy cert.polyBits s0 =
                        cert.sTy.clamp (cert.sTy.clamp ((cert.sTy.clamp s0) >>> 1) ^^^ cert.sTy.clamp cert.polyBits) := by
                      unfold f2ShiftXorStep; simp [hBit]
                    cases hJmp1 with
                    | @jmp _ _ _ _ _ _ _ _ _ _ env'1 _ hjm hjf hjb hNext =>
                      have hjf0 : jps1.find? (·.id == cert.jId) =
                          some (.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert)) := by
                        simp [jps1, List.find?, JPEntry.id]
                      rw [hjf0] at hjf
                      injection (Option.some.inj hjf) with _ e2 e3 e4 e5; subst e2 e3 e4 e5
                      rw [← hStepVal] at hXorLk
                      have hEnvEq : env'1 = bindF2Env cert p0 p1 capEnv
                          (.word cert.sTy (f2ShiftXorStep cert.sTy cert.polyBits s0))
                          (.word .i64 (rem - 1#64)) := by
                        unfold bindF2Env
                        rw [hParams] at hjb
                        cases hf : cert.sFirst <;>
                          simp only [hf, Bool.false_eq_true, ↓reduceIte, f2PairArgs] at hjm ⊢
                        · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hjm
                          rw [hRemLk] at hv1; rw [hXorLk] at hv2; cases hv1; cases hv2
                          simp only [bindParamList, Option.some.injEq] at hjb; exact hjb.symm
                        · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hjm
                          rw [hXorLk] at hv1; rw [hRemLk] at hv2; cases hv1; cases hv2
                          simp only [bindParamList, Option.some.injEq] at hjb; exact hjb.symm
                      rw [hEnvEq] at hNext; exact hNext
                  · simp only [hBit, Bool.false_eq_true, ↓reduceIte] at hmc
                    have hmcEq : env' = envMid ∧ branch = arm0Code := by
                      have hcl0 : ScalarTy.i8.clamp 0#64 = 0#64 := by decide
                      have hcl1 : ScalarTy.i8.clamp 1#64 = 1#64 := by decide
                      have he00 : (Val.word .i8 0#64 == Val.word .i8 0#64) = true := by decide
                      have he10 : (Val.word .i8 1#64 == Val.word .i8 0#64) = false := by decide
                      cases hzf : cert.zeroFirst <;>
                        simp [hzf, alt0, alt1, matchCases, Lit.normalized, evalLit, hcl0, hcl1, he00, he10] at hmc <;>
                        exact ⟨hmc.1.symm, hmc.2.symm⟩
                    rcases hmcEq with ⟨rfl, rfl⟩
                    obtain ⟨envA0, hInvA0, hJmp0⟩ := rebuildF2Binds_inv hTy hV0 hInvMid hbr
                    obtain ⟨s1, hs1Eq, hShrLk⟩ := hInvA0.hshrs cert.shr0Var hShr0
                    rw [hvSEq] at hs1Eq; cases some_word_inj hs1Eq
                    have hRemLk := hInvA0.hremN cert.remNext0 hRem0
                    have hStepVal : f2ShiftXorStep cert.sTy cert.polyBits s0 =
                        cert.sTy.clamp ((cert.sTy.clamp s0) >>> 1) := by
                      unfold f2ShiftXorStep; simp [hBit]
                    cases hJmp0 with
                    | @jmp _ _ _ _ _ _ _ _ _ _ env'0 _ hjm hjf hjb hNext =>
                      have hjf0 : jps1.find? (·.id == cert.jId) =
                          some (.mk cert.jId cert.params capEnv capJps (rebuildF2LoopBody cert)) := by
                        simp [jps1, List.find?, JPEntry.id]
                      rw [hjf0] at hjf
                      injection (Option.some.inj hjf) with _ e2 e3 e4 e5; subst e2 e3 e4 e5
                      rw [← hStepVal] at hShrLk
                      have hEnvEq : env'0 = bindF2Env cert p0 p1 capEnv
                          (.word cert.sTy (f2ShiftXorStep cert.sTy cert.polyBits s0))
                          (.word .i64 (rem - 1#64)) := by
                        unfold bindF2Env
                        rw [hParams] at hjb
                        cases hf : cert.sFirst <;>
                          simp only [hf, Bool.false_eq_true, ↓reduceIte, f2PairArgs] at hjm ⊢
                        · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hjm
                          rw [hRemLk] at hv1; rw [hShrLk] at hv2; cases hv1; cases hv2
                          simp only [bindParamList, Option.some.injEq] at hjb; exact hjb.symm
                        · obtain ⟨v1, v2, hv1, hv2, rfl⟩ := inv_mapM2 hjm
                          rw [hShrLk] at hv1; rw [hRemLk] at hv2; cases hv1; cases hv2
                          simp only [bindParamList, Option.some.injEq] at hjb; exact hjb.symm
                      rw [hEnvEq] at hNext; exact hNext

private theorem bv64_sub4_chain {rem : BitVec 64} (h4 : 4 ≤ rem.toNat) :
    rem ≠ 0#64 ∧ (rem - 1#64) ≠ 0#64 ∧ ((rem - 1#64) - 1#64) ≠ 0#64 ∧
    (((rem - 1#64) - 1#64) - 1#64) ≠ 0#64 ∧
    ((((rem - 1#64) - 1#64) - 1#64) - 1#64) = rem - 4#64 ∧
    (rem - 4#64).toNat = rem.toNat - 4 := by
  have toN : ∀ (w : BitVec 64) (k : Nat), k ≤ w.toNat → k < 2 ^ 64 →
      (w - BitVec.ofNat 64 k).toNat = w.toNat - k := fun w k hk hk64 => by
    have hle : BitVec.ofNat 64 k ≤ w := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hk
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have n1 := toN rem 1 (by omega) (by decide)
  have n2 := toN (rem - 1#64) 1 (by omega) (by decide)
  have n3 := toN ((rem - 1#64) - 1#64) 1 (by omega) (by decide)
  have n4 := toN (((rem - 1#64) - 1#64) - 1#64) 1 (by omega) (by decide)
  have m4 := toN rem 4 h4 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, m4⟩
  · intro h0; rw [h0] at h4; simp at h4
  · intro h0; rw [h0] at n1; simp at n1; omega
  · intro h0; rw [h0] at n2; simp at n2; omega
  · intro h0; rw [h0] at n3; simp at n3; omega
  · apply BitVec.eq_of_toNat_eq; omega

private theorem shiftMask_small (sTy : ScalarTy) (k : BitVec 64)
    (hTy : sTy = .i32 ∨ sTy = .i64) (hk : k = 1#64 ∨ k = 2#64 ∨ k = 3#64 ∨ k = 4#64) :
    (sTy.clamp k &&& sTy.shiftMask64) = k := by
  rcases hTy with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> decide

private theorem f2_fastBody_loop {progO : ProgEnv} {nv0 : Nat} {nj0 : JoinPointId}
    {cert : F2ShiftXorCert} {p0 p1 : Param} {capEnv : VarEnv} {capJps : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop}
    (hValid : validF2Cert nv0 nj0 cert = true)
    (hParams : cert.params = [p0, p1])
    (hTy : cert.sTy = .i32 ∨ cert.sTy = .i64)
    (hPolyCl : cert.sTy.clamp cert.polyBits = cert.polyBits)
    (hJNe : cert.jId ≠ nj0) :
    let origBody := rebuildF2LoopBody cert
    let jps1 := JPEntry.mk cert.jId cert.params capEnv capJps origBody ::
      capJps.filter (·.id != cert.jId)
    let capFast := capEnv.bind nv0 (.word .i64 4#64)
    let sTy := cert.sTy
    let poly := sTy.clamp cert.polyBits
    let fastParams : List Param := [⟨nv0 + 1, "s", .scalar sTy, false⟩, ⟨nv0 + 2, "r", .scalar .i64, false⟩]
    let c0 := f2ShiftXorStep4 sTy poly 1#64
    let c1 := f2ShiftXorStep4 sTy poly 2#64
    let c2 := f2ShiftXorStep4 sTy poly 4#64
    let c3 := f2ShiftXorStep4 sTy poly 8#64
    let fastBody : Code :=
      .letLit (nv0 + 3) (.scalar sTy) (.word sTy 1#64) <|
      .letLit (nv0 + 4) (.scalar sTy) (.word sTy 2#64) <|
      .letLit (nv0 + 5) (.scalar sTy) (.word sTy 3#64) <|
      .letLit (nv0 + 6) (.scalar sTy) (.word sTy 4#64) <|
      .letLit (nv0 + 7) (.scalar sTy) (.word sTy 1#64) <|
      .letLit (nv0 + 8) (.scalar sTy) (.word sTy c0) <|
      .letLit (nv0 + 9) (.scalar sTy) (.word sTy c1) <|
      .letLit (nv0 + 10) (.scalar sTy) (.word sTy c2) <|
      .letLit (nv0 + 11) (.scalar sTy) (.word sTy c3) <|
      .letOp (nv0 + 12) (.scalar sTy) (.lshr sTy) [nv0 + 1, nv0 + 6] <|
      .letOp (nv0 + 13) (.scalar sTy) (.lshr sTy) [nv0 + 1, nv0 + 3] <|
      .letOp (nv0 + 14) (.scalar sTy) (.lshr sTy) [nv0 + 1, nv0 + 4] <|
      .letOp (nv0 + 15) (.scalar sTy) (.lshr sTy) [nv0 + 1, nv0 + 5] <|
      .letOp (nv0 + 16) (.scalar sTy) (.band sTy) [nv0 + 1, nv0 + 7] <|
      .letOp (nv0 + 17) (.scalar sTy) (.band sTy) [nv0 + 13, nv0 + 7] <|
      .letOp (nv0 + 18) (.scalar sTy) (.band sTy) [nv0 + 14, nv0 + 7] <|
      .letOp (nv0 + 19) (.scalar sTy) (.band sTy) [nv0 + 15, nv0 + 7] <|
      .letOp (nv0 + 20) (.scalar sTy) (.neg sTy) [nv0 + 16] <|
      .letOp (nv0 + 21) (.scalar sTy) (.neg sTy) [nv0 + 17] <|
      .letOp (nv0 + 22) (.scalar sTy) (.neg sTy) [nv0 + 18] <|
      .letOp (nv0 + 23) (.scalar sTy) (.neg sTy) [nv0 + 19] <|
      .letOp (nv0 + 24) (.scalar sTy) (.band sTy) [nv0 + 20, nv0 + 8] <|
      .letOp (nv0 + 25) (.scalar sTy) (.band sTy) [nv0 + 21, nv0 + 9] <|
      .letOp (nv0 + 26) (.scalar sTy) (.band sTy) [nv0 + 22, nv0 + 10] <|
      .letOp (nv0 + 27) (.scalar sTy) (.band sTy) [nv0 + 23, nv0 + 11] <|
      .letOp (nv0 + 28) (.scalar sTy) (.bxor sTy) [nv0 + 24, nv0 + 25] <|
      .letOp (nv0 + 29) (.scalar sTy) (.bxor sTy) [nv0 + 26, nv0 + 27] <|
      .letOp (nv0 + 30) (.scalar sTy) (.bxor sTy) [nv0 + 28, nv0 + 29] <|
      .letOp (nv0 + 31) (.scalar sTy) (.bxor sTy) [nv0 + 12, nv0 + 30] <|
      .letOp (nv0 + 32) (.scalar .i64) (.sub .i64) [nv0 + 2, nv0] <|
      .guard (.wordUlt .i64 (nv0 + 32) nv0)
        (.jmp cert.jId (f2PairArgs cert.sFirst (nv0 + 31) (nv0 + 32)))
        (.jmp nj0 [nv0 + 31, nv0 + 32])
    let jpsFast := JPEntry.mk nj0 fastParams capFast jps1 fastBody :: jps1.filter (·.id != nj0)
    ∀ (fuel : Nat) (s : BitVec 64) (rem : BitVec 64),
      rem.toNat / 4 ≤ fuel →
      4 ≤ rem.toNat →
      OmniEval progO (bindF2Env cert p0 p1 capEnv (.word sTy s) (.word .i64 rem)) jps1 h origBody Q →
      OmniEval progO ((capFast.bind (nv0 + 1) (.word sTy s)).bind (nv0 + 2) (.word .i64 rem))
        jpsFast h fastBody Q := by
  intro origBody jps1 capFast sTy poly fastParams c0 c1 c2 c3 fastBody jpsFast
  intro fuel
  induction fuel with
  | zero =>
    intro s rem hle h4 _; omega
  | succ fuel' ih =>
    intro s rem hle h4 hEv0
    obtain ⟨hr0, hr1, hr2, hr3, hSub4Eq, hSub4Nat⟩ := bv64_sub4_chain h4
    obtain ⟨s0', hs0Eq, hEv1⟩ := f2_one_step_peel hValid hParams hr0 hEv0
    injection hs0Eq with _ hs0'; subst hs0'
    obtain ⟨s1', hs1Eq, hEv2⟩ := f2_one_step_peel hValid hParams hr1 hEv1
    injection hs1Eq with _ hs1'; subst hs1'
    obtain ⟨s2', hs2Eq, hEv3⟩ := f2_one_step_peel hValid hParams hr2 hEv2
    injection hs2Eq with _ hs2'; subst hs2'
    obtain ⟨s3', hs3Eq, hEv4⟩ := f2_one_step_peel hValid hParams hr3 hEv3
    injection hs3Eq with _ hs3'; subst hs3'
    rw [hSub4Eq] at hEv4
    change OmniEval progO
      (bindF2Env cert p0 p1 capEnv (.word sTy (f2ShiftXorStep4 sTy cert.polyBits s)) (.word .i64 (rem - 4#64)))
      jps1 h origBody Q at hEv4
    -- Now step straight-line through `fastBody` in 3 generalized blocks!
    dsimp only [fastBody]
    refine .letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit (.letLit ?_))))))))
    let env0 := (capFast.bind (nv0 + 1) (.word sTy s)).bind (nv0 + 2) (.word .i64 rem)
    generalize heL :
      (((((((((env0.bind (nv0 + 3) (evalLit (.word sTy 1#64))).bind
        (nv0 + 4) (evalLit (.word sTy 2#64))).bind
        (nv0 + 5) (evalLit (.word sTy 3#64))).bind
        (nv0 + 6) (evalLit (.word sTy 4#64))).bind
        (nv0 + 7) (evalLit (.word sTy 1#64))).bind
        (nv0 + 8) (evalLit (.word sTy c0))).bind
        (nv0 + 9) (evalLit (.word sTy c1))).bind
        (nv0 + 10) (evalLit (.word sTy c2))).bind
        (nv0 + 11) (evalLit (.word sTy c3))) = eL
    have hLkL :
        eL.lookup? nv0 = some (.word .i64 4#64) ∧
        eL.lookup? (nv0 + 1) = some (.word sTy s) ∧
        eL.lookup? (nv0 + 2) = some (.word .i64 rem) ∧
        eL.lookup? (nv0 + 3) = some (.word sTy (sTy.clamp 1#64)) ∧
        eL.lookup? (nv0 + 4) = some (.word sTy (sTy.clamp 2#64)) ∧
        eL.lookup? (nv0 + 5) = some (.word sTy (sTy.clamp 3#64)) ∧
        eL.lookup? (nv0 + 6) = some (.word sTy (sTy.clamp 4#64)) ∧
        eL.lookup? (nv0 + 7) = some (.word sTy (sTy.clamp 1#64)) ∧
        eL.lookup? (nv0 + 8) = some (.word sTy (sTy.clamp c0)) ∧
        eL.lookup? (nv0 + 9) = some (.word sTy (sTy.clamp c1)) ∧
        eL.lookup? (nv0 + 10) = some (.word sTy (sTy.clamp c2)) ∧
        eL.lookup? (nv0 + 11) = some (.word sTy (sTy.clamp c3)) := by
      rw [← heL]; clear heL
      repeat' apply And.intro
      all_goals { dsimp only [env0, capFast, evalLit]; peel_lk; exact lookup_self _ _ _ }
    rcases hLkL with ⟨hl4_64, hlS, hlR, hlk1, hlk2, hlk3, hlk4, hl1S, hlc0, hlc1, hlc2, hlc3⟩
    let sc := sTy.clamp s
    let vhi := sTy.clamp (sc >>> 4)
    let vsh1 := sTy.clamp (sc >>> 1)
    let vsh2 := sTy.clamp (sc >>> 2)
    let vsh3 := sTy.clamp (sc >>> 3)
    let vb0 := sTy.clamp (s &&& sTy.clamp 1#64)
    let vb1 := sTy.clamp (vsh1 &&& sTy.clamp 1#64)
    let vb2 := sTy.clamp (vsh2 &&& sTy.clamp 1#64)
    let vb3 := sTy.clamp (vsh3 &&& sTy.clamp 1#64)
    have hsm1 := shiftMask_small sTy 1#64 hTy (Or.inl rfl)
    have hsm2 := shiftMask_small sTy 2#64 hTy (Or.inr (Or.inl rfl))
    have hsm3 := shiftMask_small sTy 3#64 hTy (Or.inr (Or.inr (Or.inl rfl)))
    have hsm4 := shiftMask_small sTy 4#64 hTy (Or.inr (Or.inr (Or.inr rfl)))
    have hop12 : evalPrimOp (.lshr sTy) [.word sTy s, .word sTy (sTy.clamp 4#64)] h = some (.word sTy vhi) := by
      simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsm4]; rfl
    have hop13 : evalPrimOp (.lshr sTy) [.word sTy s, .word sTy (sTy.clamp 1#64)] h = some (.word sTy vsh1) := by
      simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsm1]; rfl
    have hop14 : evalPrimOp (.lshr sTy) [.word sTy s, .word sTy (sTy.clamp 2#64)] h = some (.word sTy vsh2) := by
      simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsm2]; rfl
    have hop15 : evalPrimOp (.lshr sTy) [.word sTy s, .word sTy (sTy.clamp 3#64)] h = some (.word sTy vsh3) := by
      simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsm3]; rfl
    have hop16 : evalPrimOp (.band sTy) [.word sTy s, .word sTy (sTy.clamp 1#64)] h = some (.word sTy vb0) := by
      simp [evalPrimOp, vb0]
    have hop17 : evalPrimOp (.band sTy) [.word sTy vsh1, .word sTy (sTy.clamp 1#64)] h = some (.word sTy vb1) := by
      simp [evalPrimOp, vb1]
    have hop18 : evalPrimOp (.band sTy) [.word sTy vsh2, .word sTy (sTy.clamp 1#64)] h = some (.word sTy vb2) := by
      simp [evalPrimOp, vb2]
    have hop19 : evalPrimOp (.band sTy) [.word sTy vsh3, .word sTy (sTy.clamp 1#64)] h = some (.word sTy vb3) := by
      simp [evalPrimOp, vb3]
    refine .letOp (mapM2 hlS hlk4) hop12 ?_
    refine .letOp (mapM2 (by peel_lk; exact hlS) (by peel_lk; exact hlk1)) hop13 ?_
    refine .letOp (mapM2 (by peel_lk; exact hlS)
      (by peel_lk; exact hlk2)) hop14 ?_
    refine .letOp (mapM2 (by peel_lk; exact hlS)
      (by peel_lk; exact hlk3)) hop15 ?_
    refine .letOp (mapM2 (by peel_lk; exact hlS)
      (by peel_lk; exact hl1S)) hop16 ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hl1S)) hop17 ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hl1S)) hop18 ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hl1S)) hop19 ?_
    generalize heM :
      ((((((((eL.bind (nv0 + 12) (.word sTy vhi)).bind (nv0 + 13) (.word sTy vsh1)).bind
        (nv0 + 14) (.word sTy vsh2)).bind (nv0 + 15) (.word sTy vsh3)).bind
        (nv0 + 16) (.word sTy vb0)).bind (nv0 + 17) (.word sTy vb1)).bind
        (nv0 + 18) (.word sTy vb2)).bind (nv0 + 19) (.word sTy vb3)) = eM
    have hLkM :
        eM.lookup? nv0 = some (.word .i64 4#64) ∧
        eM.lookup? (nv0 + 2) = some (.word .i64 rem) ∧
        eM.lookup? (nv0 + 8) = some (.word sTy (sTy.clamp c0)) ∧
        eM.lookup? (nv0 + 9) = some (.word sTy (sTy.clamp c1)) ∧
        eM.lookup? (nv0 + 10) = some (.word sTy (sTy.clamp c2)) ∧
        eM.lookup? (nv0 + 11) = some (.word sTy (sTy.clamp c3)) ∧
        eM.lookup? (nv0 + 12) = some (.word sTy vhi) ∧
        eM.lookup? (nv0 + 16) = some (.word sTy vb0) ∧
        eM.lookup? (nv0 + 17) = some (.word sTy vb1) ∧
        eM.lookup? (nv0 + 18) = some (.word sTy vb2) ∧
        eM.lookup? (nv0 + 19) = some (.word sTy vb3) := by
      rw [← heM]; clear heM
      repeat' apply And.intro
      all_goals { peel_lk; first | exact lookup_self _ _ _ | exact hl4_64 | exact hlR | exact hlc0 | exact hlc1 | exact hlc2 | exact hlc3 }
    rcases hLkM with ⟨hm4_64, hmR, hmc0, hmc1, hmc2, hmc3, hmhi, hmb0, hmb1, hmb2, hmb3⟩
    let vm0 := sTy.clamp (-vb0)
    let vm1 := sTy.clamp (-vb1)
    let vm2 := sTy.clamp (-vb2)
    let vm3 := sTy.clamp (-vb3)
    let vt0 := sTy.clamp (vm0 &&& sTy.clamp c0)
    let vt1 := sTy.clamp (vm1 &&& sTy.clamp c1)
    let vt2 := sTy.clamp (vm2 &&& sTy.clamp c2)
    let vt3 := sTy.clamp (vm3 &&& sTy.clamp c3)
    refine .letOp (mapM1 hmb0) (by simp only [evalPrimOp, beq_self_eq_true, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM1 (by peel_lk; exact hmb1)) (by simp only [evalPrimOp, beq_self_eq_true, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM1 (by peel_lk; exact hmb2)) (by simp only [evalPrimOp, beq_self_eq_true, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM1 (by peel_lk; exact hmb3)) (by simp only [evalPrimOp, beq_self_eq_true, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hmc0)) (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hmc1)) (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hmc2)) (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..)
      (by peel_lk; exact hmc3)) (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    generalize heN :
      ((((((((eM.bind (nv0 + 20) (.word sTy vm0)).bind (nv0 + 21) (.word sTy vm1)).bind
        (nv0 + 22) (.word sTy vm2)).bind (nv0 + 23) (.word sTy vm3)).bind
        (nv0 + 24) (.word sTy vt0)).bind (nv0 + 25) (.word sTy vt1)).bind
        (nv0 + 26) (.word sTy vt2)).bind (nv0 + 27) (.word sTy vt3)) = eN
    have hLkN :
        eN.lookup? nv0 = some (.word .i64 4#64) ∧
        eN.lookup? (nv0 + 2) = some (.word .i64 rem) ∧
        eN.lookup? (nv0 + 12) = some (.word sTy vhi) ∧
        eN.lookup? (nv0 + 24) = some (.word sTy vt0) ∧
        eN.lookup? (nv0 + 25) = some (.word sTy vt1) ∧
        eN.lookup? (nv0 + 26) = some (.word sTy vt2) ∧
        eN.lookup? (nv0 + 27) = some (.word sTy vt3) := by
      rw [← heN]; clear heN
      repeat' apply And.intro
      all_goals { peel_lk; first | exact lookup_self _ _ _ | exact hm4_64 | exact hmR | exact hmhi }
    rcases hLkN with ⟨hn4_64, hnR, hnhi, hnt0, hnt1, hnt2, hnt3⟩
    let vx01 := sTy.clamp (vt0 ^^^ vt1)
    let vx23 := sTy.clamp (vt2 ^^^ vt3)
    let vxAll := sTy.clamp (vx01 ^^^ vx23)
    let vsNext := sTy.clamp (vhi ^^^ vxAll)
    refine .letOp (mapM2 hnt0 hnt1) (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact hnt2) (by peel_lk; exact hnt3))
      (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact lookup_self ..) (lookup_self ..))
      (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact hnhi) (lookup_self ..))
      (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl) ?_
    refine .letOp (mapM2 (by peel_lk; exact hnR)
      (by peel_lk; exact hn4_64))
      (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, clamp64]; rfl) ?_
    -- Prove `vsNext = f2ShiftXorStep4 sTy cert.polyBits s` using `f2ShiftXorStep4_basis`!
    have hvsNextEq : vsNext = f2ShiftXorStep4 sTy cert.polyBits s := by
      have hb0Eq : vb0 = sTy.clamp (sc &&& 1#64) := by
        dsimp [vb0, sc]; rw [clamp_one_sTy sTy hTy]
        apply BitVec.eq_of_getLsbD_eq; intro i _
        unfold ScalarTy.clamp; simp only [BitVec.getLsbD_and]
        cases s.getLsbD i <;> cases (1#64 : BitVec 64).getLsbD i <;> cases sTy.mask64.getLsbD i <;> rfl
      have h1Cl : sTy.clamp 1#64 = 1#64 := clamp_one_sTy sTy hTy
      have hBasis := f2ShiftXorStep4_basis sTy poly s hTy
      dsimp only at hBasis
      have hSimp : vsNext = sTy.clamp (vhi ^^^ ((vt0 ^^^ vt1) ^^^ (vt2 ^^^ vt3))) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        dsimp only [vsNext, vxAll, vx01, vx23]
        unfold ScalarTy.clamp
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
        cases vhi.getLsbD i <;> cases vt0.getLsbD i <;> cases vt1.getLsbD i <;>
          cases vt2.getLsbD i <;> cases vt3.getLsbD i <;> cases sTy.mask64.getLsbD i <;> rfl
      rw [hSimp]
      dsimp [vt0, vt1, vt2, vt3, vm0, vm1, vm2, vm3, vb1, vb2, vb3, vsh1, vsh2, vsh3, vhi, c0, c1, c2, c3]
      rw [hb0Eq, h1Cl]
      rw [hBasis]
      dsimp [poly, sc]
      rw [hPolyCl]
      unfold f2ShiftXorStep4
      rw [f2ShiftXorStep_clamp]
    let eEnd := (((((eN.bind (nv0 + 28) (.word sTy vx01)).bind (nv0 + 29) (.word sTy vx23)).bind
      (nv0 + 30) (.word sTy vxAll)).bind (nv0 + 31) (.word sTy vsNext)).bind
      (nv0 + 32) (.word .i64 (rem - 4#64)))
    change OmniEval progO eEnd jpsFast h _ Q
    have hEnd32 : eEnd.lookup? (nv0 + 32) = some (.word .i64 (rem - 4#64)) := lookup_self ..
    have hEnd31 : eEnd.lookup? (nv0 + 31) = some (.word sTy (f2ShiftXorStep4 sTy cert.polyBits s)) := by
      rw [← hvsNextEq]; dsimp [eEnd]; peel_lk; exact lookup_self ..
    have hEnd4 : eEnd.lookup? nv0 = some (.word .i64 4#64) := by
      dsimp [eEnd]; peel_lk; exact hn4_64
    by_cases hUlt : (rem - 4#64).ult 4#64 = true
    · refine .guardTrue (by simp [evalGuard, hEnd32, hEnd4, hUlt]) ?_
      have hjfOrig : jpsFast.find? (·.id == cert.jId) =
          some (.mk cert.jId cert.params capEnv capJps origBody) := by
        have hne1 : (nj0 == cert.jId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hJNe)
        have hne2 : (cert.jId != nj0) = true := bne_iff_ne.mpr hJNe
        simp [jpsFast, jps1, List.find?, JPEntry.id, List.filter, hne1, hne2]
      cases hf : cert.sFirst <;> simp only [Bool.false_eq_true, ↓reduceIte, f2PairArgs]
      · refine .jmp (mapM2 hEnd32 hEnd31) hjfOrig (by rw [hParams]; rfl) ?_
        simpa [bindF2Env, hf] using hEv4
      · refine .jmp (mapM2 hEnd31 hEnd32) hjfOrig (by rw [hParams]; rfl) ?_
        simpa [bindF2Env, hf] using hEv4
    · have hUltF : (rem - 4#64).ult 4#64 = false := Bool.eq_false_of_ne_true hUlt
      have hGe4 : 4 ≤ (rem - 4#64).toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hUltF
        change ¬ ((rem - 4#64).toNat < 4) at hUltF; omega
      have hFuel' : (rem - 4#64).toNat / 4 ≤ fuel' := by rw [hSub4Nat]; omega
      refine .guardFalse (by simp [evalGuard, hEnd32, hEnd4, hUltF]) ?_
      have hjfFast : jpsFast.find? (·.id == nj0) =
          some (.mk nj0 fastParams capFast jps1 fastBody) := by
        simp [jpsFast, List.find?, JPEntry.id]
      refine .jmp (mapM2 hEnd31 hEnd32) hjfFast rfl ?_
      exact ih (f2ShiftXorStep4 sTy cert.polyBits s) (rem - 4#64) hFuel' hGe4 hEv4

/-- **`OmniEval` Refinement for `matchF2ShiftXor?`**:
every certified cyclic-`.jp` `𝔽₂`-linear shift-XOR countdown loop is refined by
`buildF2ShiftXor4Loop nv0 nj0 cert` (4-bit parallel `𝔽₂`-basis loop + `< 4`-trip `.jp` epilogue). -/
theorem f2ShiftXor4_refine {progO : ProgEnv} {nv0 : VarId} {nj0 : JoinPointId}
    {c : Code} {cert : F2ShiftXorCert}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hm : matchF2ShiftXor? nv0 nj0 c = some cert)
    (hEO : OmniEval progO env jps h c Q) :
    OmniEval progO env jps h (buildF2ShiftXor4Loop nv0 nj0 cert) Q := by
  unfold matchF2ShiftXor? at hm
  cases hex : extractF2ShiftXorCert? c with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hValid, hEqC⟩
    rw [Code.exactEq_sound _ _ hEqC] at hEO
    have hVCopy := hValid
    unfold validF2Cert at hVCopy
    dsimp only at hVCopy
    split at hVCopy; · cases hVCopy
    rename_i hMaxB
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hMaxB
    rcases hMaxB with ⟨hMaxVar, hMaxJp⟩
    split at hVCopy; · cases hVCopy
    rename_i hTyB
    have hTy : cert.sTy = .i32 ∨ cert.sTy = .i64 := by
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hTyB; exact hTyB
    split at hVCopy; · cases hVCopy
    rename_i hPolyB
    have hPolyCl : cert.sTy.clamp cert.polyBits = cert.polyBits := by
      simp only [bne_iff_ne, Classical.not_not] at hPolyB; exact hPolyB.symm
    cases hParams : cert.params with
    | nil => simp [hParams] at hVCopy
    | cons p0 ps =>
      cases ps with
      | nil => simp [hParams] at hVCopy
      | cons p1 ps2 =>
        cases ps2 with
        | cons _ _ => simp [hParams] at hVCopy
        | nil =>
          cases hIA : cert.initArgs with
          | nil => simp [hParams, hIA] at hVCopy
          | cons i0 ias =>
            cases ias with
            | nil => simp [hParams, hIA] at hVCopy
            | cons i1 ias2 =>
              cases ias2 with
              | cons _ _ => simp [hParams, hIA] at hVCopy
              | nil =>
                have hiBounds : (i0 : Nat) < nv0 ∧ (i1 : Nat) < nv0 ∧ cert.jId ≠ nj0 := by
                  unfold rebuildF2ShiftXorLoop at hMaxVar hMaxJp
                  rw [hParams, hIA] at hMaxVar hMaxJp
                  dsimp [Code.maxVar, Code.maxJp, List.foldl] at hMaxVar hMaxJp
                  have hi0Le : (i0 : Nat) ≤ max (max 0 i0) i1 :=
                    Nat.le_trans (Nat.le_max_right 0 i0) (Nat.le_max_left _ i1)
                  have hi1Le : (i1 : Nat) ≤ max (max 0 i0) i1 :=
                    Nat.le_max_right (max 0 i0) i1
                  have hInitLe : max (max 0 i0) i1 ≤
                      max (max (max 0 p0.id) p1.id) (max (rebuildF2LoopBody cert).maxVar (max (max 0 i0) i1)) :=
                    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
                  have hjLe : (cert.jId : Nat) ≤ max cert.jId (max (rebuildF2LoopBody cert).maxJp cert.jId) :=
                    Nat.le_max_left _ _
                  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans hi0Le hInitLe) hMaxVar,
                         Nat.lt_of_le_of_lt (Nat.le_trans hi1Le hInitLe) hMaxVar,
                         Nat.ne_of_lt (Nat.lt_of_le_of_lt hjLe hMaxJp)⟩
                rcases hiBounds with ⟨hi0Lt, hi1Lt, hJNe⟩
                unfold rebuildF2ShiftXorLoop at hEO
                cases hEO with
                | jp hJmp0 =>
                  let origBody := rebuildF2LoopBody cert
                  let jps1 := JPEntry.mk cert.jId cert.params env jps origBody ::
                    jps.filter (·.id != cert.jId)
                  cases hJmp0 with
                  | jmp hjm hjf hjb hBody0 =>
                    have hjf0 : jps1.find? (·.id == cert.jId) =
                        some (.mk cert.jId cert.params env jps origBody) := by
                      simp [jps1, List.find?, JPEntry.id]
                    rw [hjf0] at hjf
                    injection (Option.some.inj hjf) with _ ep ec ej eb; subst ep ec ej eb
                    rw [hIA] at hjm
                    obtain ⟨v0, v1, hv0, hv1, rfl⟩ := inv_mapM2 hjm
                    rw [hParams] at hjb
                    simp only [bindParamList, Option.some.injEq] at hjb; subst hjb
                    let vS := if cert.sFirst then v0 else v1
                    let vR := if cert.sFirst then v1 else v0
                    have hBindEq : ((env.bind p0.id v0).bind p1.id v1) =
                        bindF2Env cert p0 p1 env vS vR := by
                      unfold bindF2Env; dsimp only [vS, vR]
                      cases cert.sFirst <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hBindEq] at hBody0
                    obtain ⟨rem0, hRemEq⟩ := f2_entry_rem hValid hParams hBody0
                    rw [hRemEq] at hBody0
                    unfold buildF2ShiftXor4Loop
                    simp only [hIA]
                    refine .jp (.letLit ?_)
                    have hLit4 : evalLit (.word .i64 4#64) = .word .i64 4#64 := by decide
                    rw [hLit4]
                    let capFast := env.bind nv0 (.word .i64 4#64)
                    change OmniEval progO capFast _ h _ Q
                    have hCap4 : capFast.lookup? nv0 = some (.word .i64 4#64) := lookup_self ..
                    have hCapI0 : capFast.lookup? i0 = some v0 := by
                      dsimp [capFast]; rw [lookup_ne (Nat.ne_of_lt hi0Lt)]; exact hv0
                    have hCapI1 : capFast.lookup? i1 = some v1 := by
                      dsimp [capFast]; rw [lookup_ne (Nat.ne_of_lt hi1Lt)]; exact hv1
                    have hInitRemLk : capFast.lookup? (if cert.sFirst then (i0, i1) else (i1, i0)).2 =
                        some (.word .i64 rem0) := by
                      change (if cert.sFirst then v1 else v0) = _ at hRemEq
                      cases hf : cert.sFirst <;>
                        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hRemEq ⊢ <;>
                        rw [← hRemEq] <;>
                        first | exact hCapI0 | exact hCapI1
                    by_cases hUlt : rem0.ult 4#64 = true
                    · refine .guardTrue (by simp [evalGuard, hInitRemLk, hCap4, hUlt]) ?_
                      refine .jmp (mapM2 hCapI0 hCapI1) hjf0 (by rw [hParams]; rfl) ?_
                      rw [hBindEq, hRemEq]; exact hBody0
                    · have hUltF : rem0.ult 4#64 = false := Bool.eq_false_of_ne_true hUlt
                      have hGe4 : 4 ≤ rem0.toNat := by
                        simp only [BitVec.ult, decide_eq_false_iff_not] at hUltF
                        change ¬ (rem0.toNat < 4) at hUltF; omega
                      obtain ⟨s0, hs0Eq, _⟩ :=
                        f2_one_step_peel hValid hParams (by intro h0; rw [h0] at hGe4; simp at hGe4) hBody0
                      have hInitSLk : capFast.lookup? (if cert.sFirst then (i0, i1) else (i1, i0)).1 =
                          some (.word cert.sTy s0) := by
                        change (if cert.sFirst then v0 else v1) = _ at hs0Eq
                        cases hf : cert.sFirst <;>
                          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs0Eq ⊢ <;>
                          rw [← hs0Eq] <;>
                          first | exact hCapI0 | exact hCapI1
                      refine .guardFalse (by simp [evalGuard, hInitRemLk, hCap4, hUltF]) ?_
                      refine .jp ?_
                      refine .jmp (mapM2 hInitSLk hInitRemLk)
                        (by simp only [List.find?_cons, JPEntry.id, beq_self_eq_true]; rfl) rfl ?_
                      rw [hs0Eq] at hBody0
                      exact f2_fastBody_loop hValid hParams hTy hPolyCl hJNe
                        (rem0.toNat / 4) s0 rem0 (Nat.le_refl _) hGe4 hBody0

private theorem matchCases_walkF2Alts {scrut : Val} {h : Heap} {env env' : VarEnv}
    {alts : List (Alt Code)} {def? : Option Code} {branch : Code}
    (hm : matchCases scrut h env alts def? = some (env', branch)) (nv : VarId) (nj : JoinPointId) :
    let (alts', nv1, nj1, _) := walkF2Alts nv nj alts
    let (def', _, _, _) := walkF2Opt nv1 nj1 def?
    ∃ nvB njB,
      matchCases scrut h env alts' def' = some (env', (walkF2Code nvB njB branch).1) := by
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
      dsimp only [walkF2Alts, walkF2Alt, matchCases] at hm ⊢
      by_cases hEq : (evalLit l.normalized == scrut) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        exact ih hm (walkF2Code nv nj body).2.1 (walkF2Code nv nj body).2.2.1
    | ctorAlt tag ob sb body =>
      dsimp only [walkF2Alts, walkF2Alt, matchCases] at hm ⊢
      cases scrut with
      | word _ _ | unit => simp at hm
      | imm t =>
        by_cases hTag : (t == tag && ob.isEmpty && sb.isEmpty) = true
        · simp only [hTag, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩; exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
        · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact ih hm (walkF2Code nv nj body).2.1 (walkF2Code nv nj body).2.2.1
      | ptr addr =>
        cases hLk : h.lookup? addr with
        | none => simp [hLk] at hm
        | some o =>
          simp only [hLk] at hm ⊢
          by_cases hTag : (o.tag == tag) = true
          · simp only [hTag, ↓reduceIte] at hm ⊢
            by_cases hEmpty : (ob.isEmpty && sb.isEmpty) = true
            · simp only [hEmpty, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
              rcases hm with ⟨rfl, rfl⟩; exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hm ⊢
              by_cases hLen : (ob.length == o.objs.length) = true
              · simp only [hLen, ↓reduceIte] at hm ⊢
                cases hSc : scalarFields? (sb.map Prod.snd) o.scalars with
                | none => simp [hSc] at hm
                | some scVals =>
                  simp only [hSc, Option.some.injEq, Prod.mk.injEq] at hm ⊢
                  rcases hm with ⟨rfl, rfl⟩; exact ⟨nv, nj, ⟨rfl, rfl⟩⟩
              · simp [hLen] at hm
          · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            exact ih hm (walkF2Code nv nj body).2.1 (walkF2Code nv nj body).2.2.1

private theorem noFreeJmp_wrapF2PreLits (bound : List JoinPointId)
    (lits : List (VarId × ScalarTy × BitVec 64)) (k : Code) :
    noFreeJmp bound (wrapF2PreLits lits k) = noFreeJmp bound k := by
  induction lits with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _, _⟩; dsimp [wrapF2PreLits, noFreeJmp]; exact ih

private theorem noFreeJmp_rebuildF2Binds (bound : List JoinPointId)
    (sTy : ScalarTy) (sId remId : VarId) (bnds : List F2Bind) (k : Code) :
    noFreeJmp bound (rebuildF2Binds sTy sId remId bnds k) = noFreeJmp bound k := by
  induction bnds with
  | nil => rfl
  | cons b rest ih =>
    unfold rebuildF2Binds; dsimp only
    cases b <;> dsimp only [noFreeJmp] <;> exact ih

private theorem noFreeJmp_rebuildF2ShiftXorLoop (cert : F2ShiftXorCert) :
    noFreeJmp [] (rebuildF2ShiftXorLoop cert) = true := by
  have hMemB : ([cert.jId] : List JoinPointId).contains cert.jId = true := by simp
  unfold rebuildF2ShiftXorLoop rebuildF2LoopBody
  simp only [noFreeJmp, hMemB, Bool.and_true, noFreeJmp_wrapF2PreLits]
  cases cert.header with
  | casesEqZero _ _ _ _ ef =>
    cases ef <;> cases cert.zeroFirst <;>
      simp [noFreeJmp, noFreeJmpAlts, noFreeJmpAlt, noFreeJmpOpt, noFreeJmp_rebuildF2Binds]
  | guardEqZero _ _ =>
    cases cert.zeroFirst <;>
      simp [noFreeJmp, noFreeJmpAlts, noFreeJmpAlt, noFreeJmpOpt, noFreeJmp_rebuildF2Binds]
  | guardNonZero =>
    cases cert.zeroFirst <;>
      simp [noFreeJmp, noFreeJmpAlts, noFreeJmpAlt, noFreeJmpOpt, noFreeJmp_rebuildF2Binds]

private theorem matchF2ShiftXor_noFreeJmp {nv : VarId} {nj : JoinPointId} {c : Code}
    {cert : F2ShiftXorCert} (hm : matchF2ShiftXor? nv nj c = some cert) :
    noFreeJmp [] c = true := by
  unfold matchF2ShiftXor? at hm
  cases hex : extractF2ShiftXorCert? c with
  | none => simp [hex] at hm
  | some c0 =>
    simp only [hex] at hm
    split at hm <;> try cases hm
    rename_i hOk; simp only [Bool.and_eq_true] at hOk
    rw [Code.exactEq_sound _ _ hOk.2]
    exact noFreeJmp_rebuildF2ShiftXorLoop _

/-- **`OmniEval` Refinement for `walkF2Code`**:
traverses declarations, branches, and nested `.jp` bodies, refining every matched `F2ShiftXorCert`
site via `f2ShiftXor4_refine`. -/
theorem walkF2Code_refine {progO : ProgEnv}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEO : OmniEval progO env jps h c Q) :
    ∀ {jps' : JPEnv},
      JPEnvRel (fun nv nj b => (walkF2Code nv nj b).1) jps jps' →
      ∀ (nv : VarId) (nj : JoinPointId),
        OmniEval progO env jps' h (walkF2Code nv nj c).1 Q := by
  induction hEO with
  | ret hx hwf hQ => intro _ _ _ _; exact .ret hx hwf hQ
  | letLit _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .letLit (ih hj nv nj)
  | letOp ha ho _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .letOp ha ho (ih hj nv nj)
  | alloc ho hs ha _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .alloc ho hs ha (ih hj nv nj)
  | reuse hsl ho hs hr _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .reuse hsl ho hs hr (ih hj nv nj)
  | rcInc hs hi _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .rcInc hs hi (ih hj nv nj)
  | rcDec hs hd _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .rcDec hs hd (ih hj nv nj)
  | callInternal ha hf hb hc _ _ ihk =>
    intro _ hj nv nj; dsimp [walkF2Code]
    exact .callInternal ha hf hb hc (fun v hm hq => ihk v hm hq hj nv nj)
  | callExtern ha hn he _ ihk =>
    intro _ hj nv nj; dsimp [walkF2Code]
    exact .callExtern ha hn he (fun v hm hq => ihk v hm hq hj nv nj)
  | cases hsc hmc _ ih =>
    intro _ hj nv nj; dsimp [walkF2Code]
    obtain ⟨nvB, njB, hmc'⟩ := matchCases_walkF2Alts hmc nv nj
    exact .cases hsc hmc' (ih hj nvB njB)
  | guardTrue hg _ ih => intro _ hj nv nj; dsimp [walkF2Code]; exact .guardTrue hg (ih hj nv nj)
  | guardFalse hg _ ih =>
    intro _ hj nv nj; dsimp [walkF2Code]
    exact .guardFalse hg (ih hj _ _)
  | jmp ha hf hb _ ihBody =>
    intro _ hj _ _
    obtain ⟨capJps2, nvB, njB, hf2, hCapRel⟩ := jpEnvRel_find hj hf
    exact .jmp ha hf2 hb (ihBody (jpEnvRel_push hCapRel _ _ _ _ nvB njB) nvB njB)
  | @jp env jps h id params body k Q hk ih =>
    intro jps' hj nv nj
    unfold walkF2Code
    dsimp only
    cases hm : matchF2ShiftXor? nv nj (.jp id params body k) with
    | some cert =>
      dsimp only
      have hWhole' := omniEval_noFreeJmp_swap (.jp hk) jps' (matchF2ShiftXor_noFreeJmp hm)
      exact f2ShiftXor4_refine hm hWhole'
    | none =>
      dsimp only
      exact .jp (ih (jpEnvRel_push hj id params env body nv nj)
        (walkF2Code nv nj body).2.1 (walkF2Code nv nj body).2.2.1)

end LeanNative.Proofs.Passes.Wave12SimdOmni
