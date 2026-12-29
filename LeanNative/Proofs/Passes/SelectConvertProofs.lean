import LeanNative.Transform.SelectConvert
import LeanNative.Proofs.Passes.WordPeepholePass

/-!
# Soundness of Branchless `select` Conversion (`LeanNative.Proofs.Passes.SelectConvertProofs`)

Proves `selectConvert_passSound`: `SelectConvert.runModule` is `PassSound` on `wpAdm`
(`EnvNorm env ∧ HeapNorm h`, zero extra admission requirements) for every normalizing external
oracle (`ExtNorm`), enabling direct composition in `Pipeline.defaultPasses` and
`PipelineRefines.optimizeModule_refines`.
-/

namespace LeanNative.Proofs.Passes.SelectConvertProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.SelectConvert
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.WordPeepholePass (wpAdm)
open LeanNative.Proofs.Passes.WordPeepholeSim (
  Agree agree_bind agree_bind_high agree_foldl_bind agree_bindParamList
  agree_mapM agree_scalars agree_evalGuard
  Frame frame_trans frame_mono frame_bind frame_foldl_bind
  le_foldl_max foldl_maxf_ge_init le_foldl_maxf scalars_bound body_lt_maxVar
)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## `TyEnv` lookup, soundness, and variable-bound invariants -/

def TyEnvSound (t : TyEnv) (env : VarEnv) : Prop :=
  ∀ x s, lookupTy? t x = some s → ∃ bv, env.lookup? x = some (.word s bv)

def TyEnvBounded (B : Nat) (t : TyEnv) : Prop :=
  ∀ x s, lookupTy? t x = some s → x < B

theorem lookupTy_erase_self (t : TyEnv) (x : VarId) : lookupTy? (eraseTy t x) x = none := by
  unfold lookupTy? eraseTy
  cases hf : (t.filter (·.1 != x)).find? (·.1 == x) with
  | none => rfl
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    obtain ⟨_, hm2⟩ := List.mem_filter.mp hm
    simp only [bne_iff_ne, ne_eq, beq_iff_eq] at hm2 hp
    exact absurd hp hm2

private theorem find_filter_ne (t : TyEnv) {x y : VarId} (hne : y ≠ x) :
    (t.filter (·.1 != x)).find? (·.1 == y) = t.find? (·.1 == y) := by
  induction t with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨k, s⟩ := p
    by_cases hkx : k = x
    · subst hkx
      have hky : (k == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp only [List.filter_cons, bne_self_eq_false, List.find?_cons, hky]
      exact ih
    · have hkb : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [List.filter_cons, hkb, ↓reduceIte, List.find?_cons]
      cases (k == y)
      · exact ih
      · rfl

theorem lookupTy_erase_ne (t : TyEnv) {x y : VarId} (hne : y ≠ x) :
    lookupTy? (eraseTy t x) y = lookupTy? t y :=
  congrArg (Option.map Prod.snd) (find_filter_ne t hne)

theorem lookupTy_bind (t : TyEnv) (x y : VarId) (s : ScalarTy) :
    lookupTy? (bindTy t x s) y = if y = x then some s else lookupTy? t y := by
  by_cases h : y = x
  · subst h
    simp [bindTy, lookupTy?]
  · have hne : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    have hhead : lookupTy? (bindTy t x s) y = lookupTy? (eraseTy t x) y := by
      simp [bindTy, lookupTy?, hne]
    rw [hhead, lookupTy_erase_ne t h]
    simp [h]

theorem tyEnvSound_nil (env : VarEnv) : TyEnvSound [] env := by
  intro x s h; simp [lookupTy?] at h

theorem tyEnvBounded_nil (B : Nat) : TyEnvBounded B [] := by
  intro x s h; simp [lookupTy?] at h

theorem tyEnvSound_erase_same {t : TyEnv} {env : VarEnv} (x : VarId) (hS : TyEnvSound t env) :
    TyEnvSound (eraseTy t x) env := by
  intro y s hy
  by_cases h : y = x
  · subst h; rw [lookupTy_erase_self] at hy; cases hy
  · rw [lookupTy_erase_ne t h] at hy; exact hS y s hy

theorem tyEnvSound_erase {t : TyEnv} {env : VarEnv} (x : VarId) (v : Val) (hS : TyEnvSound t env) :
    TyEnvSound (eraseTy t x) (env.bind x v) := by
  intro y s hy
  by_cases h : y = x
  · subst h; rw [lookupTy_erase_self] at hy; cases hy
  · rw [lookupTy_erase_ne t h] at hy
    rw [lookup_bind]; simp only [h, ↓reduceIte]
    exact hS y s hy

theorem tyEnvBounded_erase {B : Nat} {t : TyEnv} (x : VarId) (hB : TyEnvBounded B t) :
    TyEnvBounded B (eraseTy t x) := by
  intro y s hy
  by_cases h : y = x
  · subst h; rw [lookupTy_erase_self] at hy; cases hy
  · rw [lookupTy_erase_ne t h] at hy; exact hB y s hy

theorem tyEnvSound_bind_same {t : TyEnv} {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64}
    (hx : env.lookup? x = some (.word s bv)) (hS : TyEnvSound t env) :
    TyEnvSound (bindTy t x s) env := by
  intro y sy hy
  rw [lookupTy_bind] at hy
  by_cases h : y = x
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy; exact ⟨bv, hx⟩
  · simp only [h, ↓reduceIte] at hy; exact hS y sy hy

theorem tyEnvSound_bind {t : TyEnv} {env : VarEnv} (x : VarId) (s : ScalarTy) (bv : BitVec 64)
    (hS : TyEnvSound t env) :
    TyEnvSound (bindTy t x s) (env.bind x (.word s bv)) := by
  intro y sy hy
  rw [lookupTy_bind] at hy
  by_cases h : y = x
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
    exact ⟨bv, by rw [lookup_bind]; simp⟩
  · simp only [h, ↓reduceIte] at hy
    rw [lookup_bind]; simp only [h, ↓reduceIte]
    exact hS y sy hy

theorem tyEnvBounded_bind {B : Nat} {t : TyEnv} {x : VarId} (s : ScalarTy)
    (hx : x < B) (hB : TyEnvBounded B t) :
    TyEnvBounded B (bindTy t x s) := by
  intro y sy hy
  rw [lookupTy_bind] at hy
  by_cases h : y = x
  · subst h; exact hx
  · simp only [h, ↓reduceIte] at hy; exact hB y sy hy

theorem tyEnvSound_foldl_erase_frame :
    ∀ (xs : List VarId) {t : TyEnv} {env env' : VarEnv},
      TyEnvSound t env → Frame xs env env' →
      TyEnvSound (xs.foldl eraseTy t) env'
  | [], _, _, _, hS, hFr => by
    intro y s hy; rw [hFr y (by simp)]; exact hS y s hy
  | x :: rs, t, env, env', hS, hFr => by
    simp only [List.foldl_cons]
    intro y s hy
    have hsub : ∀ (zs : List VarId) (t0 : TyEnv),
        lookupTy? (zs.foldl eraseTy t0) y = some s → y ∉ zs ∧ lookupTy? t0 y = some s := by
      intro zs
      induction zs with
      | nil => intro t0 h0; exact ⟨by simp, h0⟩
      | cons z zs' ih =>
        intro t0 h0
        obtain ⟨h1, h2⟩ := ih (eraseTy t0 z) h0
        by_cases hyz : y = z
        · subst hyz; rw [lookupTy_erase_self] at h2; cases h2
        · rw [lookupTy_erase_ne t0 hyz] at h2
          exact ⟨by simp [hyz, h1], h2⟩
    obtain ⟨hnotin_rs, h0⟩ := hsub rs (eraseTy t x) hy
    by_cases hyx : y = x
    · subst hyx; rw [lookupTy_erase_self] at h0; cases h0
    · rw [lookupTy_erase_ne t hyx] at h0
      rw [hFr y (by simp [hyx, hnotin_rs])]
      exact hS y s h0

theorem tyEnvBounded_foldl_erase :
    ∀ (xs : List VarId) {B : Nat} {t : TyEnv},
      TyEnvBounded B t → TyEnvBounded B (xs.foldl eraseTy t)
  | [], _, _, hB => hB
  | x :: rs, _, _, hB => tyEnvBounded_foldl_erase rs (tyEnvBounded_erase x hB)

theorem tyEnvSound_bind_high {B : Nat} {t : TyEnv} {env : VarEnv} {z : VarId} (v : Val)
    (hB : TyEnvBounded B t) (hz : B ≤ z) (hS : TyEnvSound t env) :
    TyEnvSound t (env.bind z v) := by
  intro x s hx
  have hlt : x < B := hB x s hx
  have hne : x ≠ z := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hz)
  rw [lookup_bind]; simp only [hne, ↓reduceIte]
  exact hS x s hx

theorem sty_eq_of_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem sty_eq_of_not_bne {s t : ScalarTy} (h : ¬(s != t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem optSty_eq_some_of_beq {o : Option ScalarTy} {s : ScalarTy} (h : (o == some s) = true) :
    o = some s := by
  cases o with
  | none => cases h
  | some s' => exact congrArg some (sty_eq_of_beq h)

theorem armTerm_eq_of_beq {a b : ArmTerm} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · rename_i i j
    change (i == j) = true at h
    exact congrArg ArmTerm.jmp (beq_iff_eq.mp h)

@[simp] theorem sty_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem word_beq_same_ty {s : ScalarTy} {a b : BitVec 64}
    (h : (Val.word s a == Val.word s b) = true) : a = b := by
  change (s == s && a == b) = true at h
  simp only [sty_beq_self, Bool.true_and, beq_iff_eq] at h
  exact h

theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by
  cases s <;> decide

theorem clamp_one (s : ScalarTy) : s.clamp 1#64 = 1#64 := by
  cases s <;> decide

theorem i1_clamp_bool_ne_zero (b : Bool) :
    (ScalarTy.i1.clamp (if b then 1#64 else 0#64) != 0#64) = b := by
  cases b <;> decide

/-! ## `stepOpTys` and `learnGuardTys` preserve `TyEnvSound` and `TyEnvBounded` -/

private theorem mapM1_inv {env : VarEnv} {a : VarId} {vs : List Val}
    (h : [a].mapM env.lookup? = some vs) :
    ∃ va, env.lookup? a = some va ∧ vs = [va] := by
  cases ha : env.lookup? a with
  | none => simp [ha] at h
  | some va => simp [ha] at h; exact ⟨va, rfl, h.symm⟩

private theorem mapM2_inv {env : VarEnv} {a b : VarId} {vs : List Val}
    (h : [a, b].mapM env.lookup? = some vs) :
    ∃ va vb, env.lookup? a = some va ∧ env.lookup? b = some vb ∧ vs = [va, vb] := by
  cases ha : env.lookup? a with
  | none => simp [ha] at h
  | some va =>
    cases hb : env.lookup? b with
    | none => simp [ha, hb] at h
    | some vb => simp [ha, hb] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩

private theorem sameWidthBin_word_inputs {op : PrimOp} {s : ScalarTy} {va vb v : Val} {h : Heap}
    (hsw : sameWidthBinTy? op = some s)
    (hE : evalPrimOp op [va, vb] h = some v) :
    (∃ b1, va = .word s b1) ∧ (∃ b2, vb = .word s b2) := by
  cases op <;> try (simp only [sameWidthBinTy?] at hsw; cases hsw; done)
  all_goals (
    simp only [sameWidthBinTy?, Option.some.injEq] at hsw
    subst hsw
    cases va <;> cases vb <;> simp only [evalPrimOp] at hE
    all_goals (try cases hE)
    rename_i s0 s1 b1 s2 b2
    by_cases hc : (s0 == s1 && s0 == s2) = true
    · simp only [Bool.and_eq_true] at hc
      have e1 := sty_eq_of_beq hc.1; have e2 := sty_eq_of_beq hc.2
      subst e1; subst e2; exact ⟨⟨b1, rfl⟩, ⟨b2, rfl⟩⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hE; cases hE)

theorem learnOpInputTys_sound {t : TyEnv} {env : VarEnv} {h : Heap} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val}
    (hS : TyEnvSound t env) (hA : args.mapM env.lookup? = some vs)
    (hE : evalPrimOp op vs h = some v) :
    TyEnvSound (learnOpInputTys t op args) env := by
  unfold learnOpInputTys
  cases hsw : sameWidthBinTy? op with
  | none => exact hS
  | some s =>
    match args with
    | [a, b] =>
      obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2_inv hA
      obtain ⟨⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := sameWidthBin_word_inputs hsw hE
      exact tyEnvSound_bind_same hb (tyEnvSound_bind_same ha hS)
    | [] | [_] | _ :: _ :: _ :: _ => exact hS

theorem learnOpInputTys_bounded {B : Nat} {t : TyEnv} {op : PrimOp} {args : List VarId}
    (hB : TyEnvBounded B t) (hargs : ∀ x ∈ args, x < B) :
    TyEnvBounded B (learnOpInputTys t op args) := by
  unfold learnOpInputTys
  cases sameWidthBinTy? op with
  | none => exact hB
  | some s =>
    match args with
    | [a, b] =>
      exact tyEnvBounded_bind s (hargs b (by simp)) (tyEnvBounded_bind s (hargs a (by simp)) hB)
    | [] | [_] | _ :: _ :: _ :: _ => exact hB

theorem opOutScalar_sound {t1 : TyEnv} {env : VarEnv} {h : Heap} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val} {sOut : ScalarTy}
    (hS : TyEnvSound t1 env) (hA : args.mapM env.lookup? = some vs)
    (hE : evalPrimOp op vs h = some v) (hOut : opOutScalar? t1 op args = some sOut) :
    ∃ bv, v = .word sOut bv := by
  cases op with
  | copy =>
    match args with
    | [src] =>
      simp only [opOutScalar?] at hOut
      obtain ⟨va, hsrc, rfl⟩ := mapM1_inv hA
      obtain ⟨bv, hbv⟩ := hS src sOut hOut
      rw [hbv] at hsrc; cases hsrc
      simp only [evalPrimOp, valWellFormed, ↓reduceIte, Option.some.injEq] at hE
      exact ⟨bv, hE.symm⟩
    | [] | _ :: _ :: _ => simp [opOutScalar?] at hOut
  | box _ | projObj _ | fnAddr _ => simp [opOutScalar?] at hOut
  | projScalar off s =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.ptr a] =>
      simp only [evalPrimOp, Option.bind_eq_bind] at hE
      cases ho : h.lookup? a with
      | none => simp [ho] at hE
      | some o =>
        simp only [ho, Option.bind_some] at hE
        split at hE
        · cases hE
        · cases hl : lookupScalarAtByte? (off - o.objs.length * 8) s o.scalars with
          | none => simp [hl] at hE
          | some bv => simp [hl] at hE; exact ⟨bv, hE.symm⟩
    | [] | [.word ..] | [.imm _] | [.unit] | _ :: _ :: _ => simp [evalPrimOp] at hE
  | ctorTag =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.ptr a] =>
      simp only [evalPrimOp] at hE
      obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp hE
      exact ⟨_, rfl⟩
    | [.imm tag] =>
      simp only [evalPrimOp, Option.some.injEq] at hE
      exact ⟨_, hE.symm⟩
    | [] | [.word ..] | [.unit] | _ :: _ :: _ => simp [evalPrimOp] at hE
  | isShared =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.ptr a] =>
      simp only [evalPrimOp] at hE
      obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp hE
      exact ⟨_, rfl⟩
    | [.imm _] =>
      simp only [evalPrimOp, Option.some.injEq] at hE
      exact ⟨_, hE.symm⟩
    | [] | [.word ..] | [.unit] | _ :: _ :: _ => simp [evalPrimOp] at hE
  | unbox s =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.imm _] =>
      simp only [evalPrimOp] at hE
      split at hE
      · cases hE; exact ⟨_, rfl⟩
      · cases hE
    | [] | [.word ..] | [.ptr _] | [.unit] | _ :: _ :: _ => simp [evalPrimOp] at hE
  | not s | neg s | zext _ s | sext _ s | trunc _ s =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.word _ _] =>
      simp only [evalPrimOp] at hE
      split at hE
      · cases hE; exact ⟨_, rfl⟩
      · cases hE
    | [] | [.ptr _] | [.imm _] | [.unit] | _ :: _ :: _ => simp [evalPrimOp] at hE
  | select s =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.word _ _, .word _ _, .word _ _] =>
      simp only [evalPrimOp] at hE
      split at hE
      · cases hE; exact ⟨_, rfl⟩
      · cases hE
    | [] | [_] | [_, _] | [.ptr _, _, _] | [.imm _, _, _] | [.unit, _, _]
    | [_, .ptr _, _] | [_, .imm _, _] | [_, .unit, _]
    | [_, _, .ptr _] | [_, _, .imm _] | [_, _, .unit]
    | _ :: _ :: _ :: _ :: _ => simp [evalPrimOp] at hE
  | add s | sub s | mul s | band s | bor s | bxor s | shl s | lshr s | ashr s
  | udiv s | urem s | sdiv s | srem s
  | eq s | ne s | ult s | ule s | slt s | sle s =>
    simp only [opOutScalar?, Option.some.injEq] at hOut; subst hOut
    match vs with
    | [.word _ _, .word _ _] =>
      simp only [evalPrimOp] at hE
      split at hE
      · first
        | (cases hE; exact ⟨_, rfl⟩)
        | (split at hE
           · cases hE; exact ⟨_, rfl⟩
           · split at hE <;> (cases hE; exact ⟨_, rfl⟩))
      · cases hE
    | [] | [_] | [.ptr _, _] | [.imm _, _] | [.unit, _]
    | [_, .ptr _] | [_, .imm _] | [_, .unit] | _ :: _ :: _ :: _ => simp [evalPrimOp] at hE

theorem stepOpTys_sound {t : TyEnv} {env : VarEnv} {h : Heap} {dst : VarId} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val}
    (hS : TyEnvSound t env) (hA : args.mapM env.lookup? = some vs)
    (hE : evalPrimOp op vs h = some v) :
    TyEnvSound (stepOpTys t dst op args) (env.bind dst v) := by
  dsimp only [stepOpTys]
  have h1 := learnOpInputTys_sound hS hA hE
  cases hOut : opOutScalar? (learnOpInputTys t op args) op args with
  | none => exact tyEnvSound_erase dst v h1
  | some sOut =>
    obtain ⟨bv, rfl⟩ := opOutScalar_sound h1 hA hE hOut
    exact tyEnvSound_bind dst sOut bv h1

theorem stepOpTys_bounded {B : Nat} {t : TyEnv} {dst : VarId} {op : PrimOp} {args : List VarId}
    (hB : TyEnvBounded B t) (hdst : dst < B) (hargs : ∀ x ∈ args, x < B) :
    TyEnvBounded B (stepOpTys t dst op args) := by
  dsimp only [stepOpTys]
  have h1 := learnOpInputTys_bounded (op := op) hB hargs
  cases opOutScalar? (learnOpInputTys t op args) op args with
  | none => exact tyEnvBounded_erase dst h1
  | some s => exact tyEnvBounded_bind s hdst h1

theorem learnGuardTys_sound {t : TyEnv} {env : VarEnv} {h : Heap} {cond : GuardCond} {b : Bool}
    (hS : TyEnvSound t env) (hG : evalGuard cond env h = some b) :
    TyEnvSound (learnGuardTys t cond) env := by
  induction cond generalizing t b with
  | constBool _ | varTrue _ | hasTag _ _ | isUniqueObj _ | ptrDisjoint _ _ =>
    exact hS
  | wordEq s x y | wordUlt s x y =>
    simp only [learnGuardTys]
    simp only [evalGuard, Option.bind_eq_bind] at hG
    cases hx : env.lookup? x with
    | none => simp [hx] at hG
    | some vx =>
      cases hy : env.lookup? y with
      | none => simp [hx, hy] at hG
      | some vy =>
        cases vx <;> cases vy <;> simp only [hx, hy, Option.bind_some] at hG
        all_goals (try cases hG)
        rename_i s1 b1 s2 b2
        by_cases hc : (s == s1 && s == s2) = true
        · simp only [Bool.and_eq_true] at hc
          have e1 := sty_eq_of_beq hc.1; have e2 := sty_eq_of_beq hc.2
          subst e1; subst e2
          exact tyEnvSound_bind_same hy (tyEnvSound_bind_same hx hS)
        · simp [hc] at hG
  | nonZero s v =>
    simp only [learnGuardTys]
    simp only [evalGuard, Option.bind_eq_bind] at hG
    cases hv : env.lookup? v with
    | none => simp [hv] at hG
    | some vv =>
      cases vv <;> simp only [hv, Option.bind_some] at hG
      all_goals (try cases hG)
      rename_i s1 b1
      by_cases hc : (s == s1) = true
      · have e1 := sty_eq_of_beq hc; subst e1
        exact tyEnvSound_bind_same hv hS
      · simp [hc] at hG
  | conj g1 g2 ih1 ih2 =>
    simp only [learnGuardTys]
    simp only [evalGuard, Option.bind_eq_bind] at hG
    cases h1 : evalGuard g1 env h with
    | none => simp [h1] at hG
    | some b1 =>
      cases h2 : evalGuard g2 env h with
      | none => simp [h1, h2] at hG
      | some b2 => exact ih2 (ih1 hS h1) h2

theorem learnGuardTys_bounded {B : Nat} {t : TyEnv} {cond : GuardCond}
    (hB : TyEnvBounded B t) (hvars : ∀ x ∈ cond.readVars, x < B) :
    TyEnvBounded B (learnGuardTys t cond) := by
  induction cond generalizing t with
  | constBool _ | varTrue _ | hasTag _ _ | isUniqueObj _ | ptrDisjoint _ _ => exact hB
  | wordEq s a b | wordUlt s a b =>
    exact tyEnvBounded_bind s (hvars b (by simp [GuardCond.readVars]))
      (tyEnvBounded_bind s (hvars a (by simp [GuardCond.readVars])) hB)
  | nonZero s v =>
    exact tyEnvBounded_bind s (hvars v (by simp [GuardCond.readVars])) hB
  | conj g1 g2 ih1 ih2 =>
    exact ih2 (ih1 hB fun x hx => hvars x (by simp [GuardCond.readVars, hx]))
      fun x hx => hvars x (by simp [GuardCond.readVars, hx])

/-! ## Fresh-counter monotonicity -/

theorem specOutVar_mono (e : SpecExpr) (nv : VarId) : nv ≤ (specOutVar e nv).2 := by
  cases e <;> simp only [specOutVar] <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

theorem condOutVar_mono (mc : MatCond) (nv : VarId) : nv ≤ (condOutVar mc nv).2 := by
  cases mc <;> simp only [condOutVar] <;>
    first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)

theorem tryGuardSelect_mono (tG : TyEnv) (nv : VarId) (cond : GuardCond) (f' r' : Code)
    {cOut : Code} {nv' : VarId} (h : tryGuardSelect? tG nv cond f' r' = some (cOut, nv')) :
    nv ≤ nv' := by
  unfold tryGuardSelect? at h
  cases h1 : materializeGuardCond? tG cond with
  | none => simp [h1] at h
  | some mc =>
    cases h2 : extractSpecArm? tG f' with
    | none => simp [h1, h2] at h
    | some armT =>
      cases h3 : extractSpecArm? tG r' with
      | none => simp [h1, h2, h3] at h
      | some armF =>
        simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · cases h
          have m1 := specOutVar_mono armT.expr nv
          have m2 := specOutVar_mono armF.expr (specOutVar armT.expr nv).2
          have m3 := condOutVar_mono mc (specOutVar armF.expr (specOutVar armT.expr nv).2).2
          exact Nat.le_succ_of_le (Nat.le_trans m1 (Nat.le_trans m2 m3))
        · cases h

theorem tryCasesSelect_mono (t : TyEnv) (nv : VarId) (scrut : VarId)
    (alts' : List (Alt Code)) (def' : Option Code) {cOut : Code} {nv' : VarId}
    (h : tryCasesSelect? t nv scrut alts' def' = some (cOut, nv')) :
    nv ≤ nv' := by
  unfold tryCasesSelect? at h
  split at h
  · rename_i sc litBv armM armD
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at h
    | some sScrut =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · cases h1 : extractSpecArm? t armM with
        | none => simp [h1] at h
        | some aM =>
          cases h2 : extractSpecArm? t armD with
          | none => simp [h1, h2] at h
          | some aD =>
            simp only [h1, h2, Option.bind_some] at h
            split at h
            · cases h
              have m1 := specOutVar_mono aM.expr nv
              have m2 := specOutVar_mono aD.expr (specOutVar aM.expr nv).2
              exact Nat.le_trans (Nat.le_trans m1 m2) (Nat.le_add_right _ 3)
            · cases h
  · rename_i sc1 b1 arm1 sc2 b2 arm2
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at h
    | some sScrut =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · split at h
        · cases h1 : extractSpecArm? t arm1 with
          | none => simp [h1] at h
          | some a1 =>
            cases h2 : extractSpecArm? t arm2 with
            | none => simp [h1, h2] at h
            | some a0 =>
              simp only [h1, h2, Option.bind_some] at h
              split at h
              · cases h
                exact Nat.le_succ_of_le (Nat.le_trans (specOutVar_mono a1.expr nv)
                  (specOutVar_mono a0.expr (specOutVar a1.expr nv).2))
              · cases h
        · split at h
          · cases h1 : extractSpecArm? t arm1 with
            | none => simp [h1] at h
            | some a0 =>
              cases h2 : extractSpecArm? t arm2 with
              | none => simp [h1, h2] at h
              | some a1 =>
                simp only [h1, h2, Option.bind_some] at h
                split at h
                · cases h
                  exact Nat.le_succ_of_le (Nat.le_trans (specOutVar_mono a1.expr nv)
                    (specOutVar_mono a0.expr (specOutVar a1.expr nv).2))
                · cases h
          · cases h
  · cases h

mutual
theorem convertAlt_mono (t : TyEnv) (nv : VarId) : ∀ a : Alt Code, nv ≤ (convertAlt t nv a).2
  | .ctorAlt _ ob sb body => convertCode_mono ((ob ++ sb.map Prod.fst).foldl eraseTy t) nv body
  | .litAlt _ body => convertCode_mono t nv body

theorem convertAltList_mono (t : TyEnv) (nv : VarId) :
    ∀ alts : List (Alt Code), nv ≤ (convertAltList t nv alts).2
  | [] => Nat.le_refl _
  | a :: rs => Nat.le_trans (convertAlt_mono t nv a) (convertAltList_mono t (convertAlt t nv a).2 rs)

theorem convertOpt_mono (t : TyEnv) (nv : VarId) : ∀ d : Option Code, nv ≤ (convertOpt t nv d).2
  | none => Nat.le_refl _
  | some c => convertCode_mono t nv c

theorem convertCode_mono (t : TyEnv) (nv : VarId) : ∀ c : Code, nv ≤ (convertCode t nv c).2
  | .letLit dst _ (.word s _) k => convertCode_mono (bindTy t dst s) nv k
  | .letLit dst _ (.imm _) k => convertCode_mono (eraseTy t dst) nv k
  | .letLit dst _ .unit k => convertCode_mono (eraseTy t dst) nv k
  | .letOp dst _ op args k => convertCode_mono (stepOpTys t dst op args) nv k
  | .alloc dst _ _ _ k => convertCode_mono (eraseTy t dst) nv k
  | .reuse dst slot _ _ _ k => convertCode_mono (eraseTy (eraseTy t slot) dst) nv k
  | .rcInc _ _ k => convertCode_mono t nv k
  | .rcDec _ _ k => convertCode_mono t nv k
  | .call dst _ _ _ k => convertCode_mono (eraseTy t dst) nv k
  | .cases scrut alts def? => by
    simp only [convertCode]
    have h1 := convertAltList_mono t nv alts
    have h2 := convertOpt_mono t (convertAltList t nv alts).2 def?
    cases h3 : tryCasesSelect? t (convertOpt t (convertAltList t nv alts).2 def?).2
        scrut (convertAltList t nv alts).1 (convertOpt t (convertAltList t nv alts).2 def?).1 with
    | none => exact Nat.le_trans h1 h2
    | some p => exact Nat.le_trans (Nat.le_trans h1 h2) (tryCasesSelect_mono _ _ _ _ _ h3)
  | .jp _ params body k =>
    Nat.le_trans (convertCode_mono (params.foldl (fun acc p => eraseTy acc p.id) t) nv body)
      (convertCode_mono t _ k)
  | .jmp _ _ => Nat.le_refl _
  | .guard cond fast ref => by
    simp only [convertCode]
    let tG := learnGuardTys t cond
    have h1 := convertCode_mono tG nv fast
    have h2 := convertCode_mono tG (convertCode tG nv fast).2 ref
    cases h3 : tryGuardSelect? tG (convertCode tG (convertCode tG nv fast).2 ref).2
        cond (convertCode tG nv fast).1 (convertCode tG (convertCode tG nv fast).2 ref).1 with
    | none => exact Nat.le_trans h1 h2
    | some p => exact Nat.le_trans (Nat.le_trans h1 h2) (tryGuardSelect_mono _ _ _ _ _ h3)
  | .ret _ => Nat.le_refl _
  | .unreachable => Nat.le_refl _
end

/-! ## Join points and fallback `matchCases` relation -/

def jpTys (ps : List Param) (t : TyEnv) : TyEnv :=
  ps.foldl (fun acc p => eraseTy acc p.id) t

theorem jpTys_eq (ps : List Param) (t : TyEnv) :
    jpTys ps t = (ps.map (·.id)).foldl eraseTy t := by
  simp only [jpTys, List.foldl_map]

mutual
def SJPRel : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bodyR, .mk i' ps' capO cjO bodyO =>
    i = i' ∧ ps = ps' ∧ SJpsRel cjR cjO ∧
    ∃ (t : TyEnv) (B nv : Nat), B ≤ nv ∧ bodyR.maxVar < B ∧ Agree B capR capO ∧
      TyEnvSound t capO ∧ TyEnvBounded B t ∧ EnvNorm capO ∧
      bodyO = (convertCode (jpTys ps t) nv bodyR).1

def SJpsRel : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => SJPRel a b ∧ SJpsRel r s
  | _, _ => False
end

theorem sjpRel_id : ∀ {a b : JPEntry}, SJPRel a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [SJPRel] at h; simp [JPEntry.id, h.1]

theorem sjpsRel_filter (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, SJpsRel l1 l2 →
      SJpsRel (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => by simp [SJpsRel]
  | a :: r, b :: s, h => by
    simp only [SJpsRel] at h
    have hid := sjpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, sjpsRel_filter id h.2⟩
    · exact sjpsRel_filter id h.2
  | [], _ :: _, h => by simp [SJpsRel] at h
  | _ :: _, [], h => by simp [SJpsRel] at h

theorem sjpsRel_find (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, SJpsRel l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ SJPRel e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    simp only [SJpsRel] at hR
    have hid := sjpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact sjpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => by simp [SJpsRel] at hR

theorem matchCases_select_sim {B : Nat} {scrut : Val} {h : Heap} {envR envO : VarEnv} {t : TyEnv}
    (hA : Agree B envR envO) (hS : TyEnvSound t envO) (hTB : TyEnvBounded B t) :
    ∀ (alts : List (Alt Code)) (d : Option Code) (nv : Nat) {envR' : VarEnv} {br : Code},
      B ≤ nv → Code.maxVarAltList alts < B → (∀ c, d = some c → c.maxVar < B) →
      matchCases scrut h envR alts d = some (envR', br) →
      ∃ envO' t' nv', matchCases scrut h envO (convertAltList t nv alts).1
          (convertOpt t (convertAltList t nv alts).2 d).1 = some (envO', (convertCode t' nv' br).1) ∧
        Agree B envR' envO' ∧ TyEnvSound t' envO' ∧ TyEnvBounded B t' ∧ B ≤ nv' ∧ br.maxVar < B
  | [], d, nv, envR', br, hnv, _, hd, hM => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨envO, t, nv, by simp [convertAltList, convertOpt, matchCases], hA, hS, hTB, hnv, hd _ rfl⟩
  | .litAlt l body :: rest, d, nv, envR', br, hnv, hB, hd, hM => by
    simp only [Code.maxVarAltList, Code.maxVarAlt] at hB
    simp only [matchCases] at hM
    simp only [convertAltList, convertAlt, matchCases]
    split at hM
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
      simp only [hc, ite_true]
      exact ⟨envO, t, nv, rfl, hA, hS, hTB, hnv, by omega⟩
    · rename_i hc
      simp only [hc]
      exact matchCases_select_sim hA hS hTB rest d _ (Nat.le_trans hnv (convertCode_mono _ _ _)) (by omega) hd hM
  | .ctorAlt tag ob sb body :: rest, d, nv, envR', br, hnv, hB, hd, hM => by
    simp only [Code.maxVarAltList, Code.maxVarAlt] at hB
    simp only [matchCases] at hM
    simp only [convertAltList, convertAlt, matchCases]
    let t' := (ob ++ sb.map Prod.fst).foldl eraseTy t
    have hmono := Nat.le_trans hnv (convertCode_mono t' nv body)
    have hS0 : TyEnvSound t' envO := tyEnvSound_foldl_erase_frame _ hS (fun _ _ => rfl)
    have hTB0 : TyEnvBounded B t' := tyEnvBounded_foldl_erase _ hTB
    split at hM
    · rename_i tg
      split at hM
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
        simp only [hc, ite_true]
        exact ⟨envO, t', nv, rfl, hA, hS0, hTB0, hnv, by omega⟩
      · rename_i hc
        simp only [hc]
        exact matchCases_select_sim hA hS hTB rest d _ hmono (by omega) hd hM
    · rename_i a
      split at hM
      · cases hM
      · rename_i o ho
        split at hM
        · rename_i htag
          simp only [htag, ite_true]
          split at hM
          · rename_i hemp
            simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
            simp only [hemp, ite_true]
            exact ⟨envO, t', nv, rfl, hA, hS0, hTB0, hnv, by omega⟩
          · rename_i hemp
            simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            split at hM
            · rename_i hlen
              simp only [hlen, ite_true]
              split at hM
              · simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
                refine ⟨_, t', nv, rfl, agree_foldl_bind _ (agree_foldl_bind _ hA), ?_, hTB0, hnv, by omega⟩
                refine tyEnvSound_foldl_erase_frame _ hS (frame_trans
                  (frame_mono ?_ (frame_foldl_bind _ envO)) (frame_mono ?_ (frame_foldl_bind _ _)))
                · intro x hx
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                  exact List.mem_append_left _ (List.of_mem_zip hp).1
                · intro x hx
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                  exact List.mem_append_right _ (List.of_mem_zip hp).1
              · cases hM
            · cases hM
        · rename_i htag
          simp only [htag]
          exact matchCases_select_sim hA hS hTB rest d _ hmono (by omega) hd hM
    · cases hM

/-! ## Speculative arm semantics and branchless diamond lemmas -/

def TermStep (prog : ProgEnv) (jps : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (term : ArmTerm) (val : Val) : Prop :=
  match term with
  | .ret => valWellFormed h val = true ∧ Q val h
  | .jmp id =>
    ∃ params capEnv capJps body envJ,
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) ∧
      bindParamList params [val] capEnv = some envJ ∧
      OmniEval prog envJ (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q

theorem term_emit_of_step {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {term : ArmTerm} {x : VarId} {val : Val}
    (hx : env.lookup? x = some val) (hT : TermStep prog jps h Q term val) :
    OmniEval prog env jps h (term.emit x) Q := by
  cases term with
  | ret => exact .ret hx hT.1 hT.2
  | jmp id =>
    obtain ⟨params, capEnv, capJps, body, envJ, hfind, hbind, hbody⟩ := hT
    exact .jmp (by simp [hx]) hfind hbind hbody

theorem extractTerm_taken {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {k : Code} {term : ArmTerm} {outV : VarId} {val : Val}
    (hTerm : extractTerm? k = some (term, outV))
    (hV : env.lookup? outV = some val)
    (hEv : OmniEval prog env jps h k Q) :
    TermStep prog jps h Q term val := by
  cases k <;> simp only [extractTerm?] at hTerm
  case ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hTerm
    obtain ⟨rfl, rfl⟩ := hTerm
    cases hEv with
    | ret hx hwf hQ =>
      rw [hV] at hx; cases hx
      exact ⟨hwf, hQ⟩
  case jmp id args =>
    match args with
    | [v] =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hTerm
      obtain ⟨rfl, rfl⟩ := hTerm
      cases hEv with
      | jmp hargs hfind hbind hbody =>
        obtain ⟨va, hva, rfl⟩ := mapM1_inv hargs
        rw [hV] at hva; cases hva
        exact ⟨_, _, _, _, _, hfind, hbind, hbody⟩
    | [] | _ :: _ :: _ => simp at hTerm
  all_goals cases hTerm

def evalTotalBin (op : TotalBinOp) (s : ScalarTy) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add  => s.clamp (a + b)
  | .sub  => s.clamp (a - b)
  | .mul  => s.clamp (a * b)
  | .band => s.clamp (a &&& b)
  | .bor  => s.clamp (a ||| b)
  | .bxor => s.clamp (a ^^^ b)
  | .shl  => s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64))
  | .lshr => s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64))
  | .ashr => s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64))

def evalTotalUna (op : TotalUnaOp) (s : ScalarTy) (a : BitVec 64) : BitVec 64 :=
  match op with
  | .copy => s.clamp a
  | .not  => s.clamp (~~~a)
  | .neg  => s.clamp (-a)

theorem evalTotalBin_prim (op : TotalBinOp) (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (op.toPrim s) [.word s a, .word s b] h = some (.word s (evalTotalBin op s a b)) := by
  cases op <;> simp [TotalBinOp.toPrim, evalPrimOp, evalTotalBin]

theorem evalTotalBin_clamp (op : TotalBinOp) (s : ScalarTy) (a b : BitVec 64) :
    s.clamp (evalTotalBin op s a b) = evalTotalBin op s a b := by
  cases op <;> simp [evalTotalBin, clamp_clamp]

theorem evalTotalUna_prim (op : TotalUnaOp) (s : ScalarTy) (a : BitVec 64) (h : Heap)
    (hna : s.clamp a = a) :
    evalPrimOp (op.toPrim s) [.word s a] h = some (.word s (evalTotalUna op s a)) := by
  cases op <;> simp [TotalUnaOp.toPrim, evalPrimOp, evalTotalUna, valWellFormed, hna]

theorem evalTotalUna_clamp (op : TotalUnaOp) (s : ScalarTy) (a : BitVec 64) :
    s.clamp (evalTotalUna op s a) = evalTotalUna op s a := by
  cases op <;> simp [evalTotalUna, clamp_clamp]

theorem matchTotalBin_inv {op : PrimOp} {bop : TotalBinOp} {sb : ScalarTy}
    (h : matchTotalBin? op = some (bop, sb)) : op = bop.toPrim sb := by
  cases op <;> simp only [matchTotalBin?] at h <;> cases h <;> rfl

def evalSpecExpr (env : VarEnv) (s : ScalarTy) : SpecExpr → Option (BitVec 64)
  | .var v => do
    match ← env.lookup? v with
    | .word s' bv => if s == s' then some (s.clamp bv) else none
    | _ => none
  | .lit bv => some (s.clamp bv)
  | .bin bop a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb =>
      if s == s1 && s == s2 then some (evalTotalBin bop s va vb) else none
    | _, _ => none
  | .una uop a => do
    match ← env.lookup? a with
    | .word s1 va =>
      if s == s1 then some (evalTotalUna uop s va) else none
    | _ => none

theorem extractOpExpr_valid {t : TyEnv} {s : ScalarTy} {op : PrimOp} {args : List VarId} {e : SpecExpr}
    (hEx : extractOpExpr? t s op args = some e) :
    match e with
    | .var _ | .lit _ => False
    | .bin bop a b => op = bop.toPrim s ∧ args = [a, b] ∧ lookupTy? t a = some s ∧ lookupTy? t b = some s
    | .una uop a => op = uop.toPrim s ∧ args = [a] ∧ lookupTy? t a = some s := by
  unfold extractOpExpr? at hEx
  cases hmb : matchTotalBin? op with
  | some bp =>
    obtain ⟨bop, sb⟩ := bp
    match args with
    | [a, b] =>
      simp only [hmb] at hEx
      split at hEx
      · rename_i hc
        obtain rfl := Option.some.inj hEx
        simp only [Bool.and_eq_true] at hc
        have es := sty_eq_of_beq hc.1.1; subst es
        exact ⟨matchTotalBin_inv hmb, rfl, optSty_eq_some_of_beq hc.1.2, optSty_eq_some_of_beq hc.2⟩
      · cases hEx
    | [] | [_] | _ :: _ :: _ :: _ => simp [hmb] at hEx
  | none =>
    match args with
    | [a] =>
      simp only [hmb] at hEx
      cases op <;> try (cases hEx; done)
      · -- copy
        dsimp only at hEx
        split at hEx
        · rename_i hc
          obtain rfl := Option.some.inj hEx
          exact ⟨rfl, rfl, optSty_eq_some_of_beq hc⟩
        · cases hEx
      · -- not
        rename_i su
        dsimp only at hEx
        split at hEx
        · rename_i hc
          obtain rfl := Option.some.inj hEx
          simp only [Bool.and_eq_true] at hc
          have es := sty_eq_of_beq hc.1; subst es
          exact ⟨rfl, rfl, optSty_eq_some_of_beq hc.2⟩
        · cases hEx
      · -- neg
        rename_i su
        dsimp only at hEx
        split at hEx
        · rename_i hc
          obtain rfl := Option.some.inj hEx
          simp only [Bool.and_eq_true] at hc
          have es := sty_eq_of_beq hc.1; subst es
          exact ⟨rfl, rfl, optSty_eq_some_of_beq hc.2⟩
        · cases hEx
    | [] | _ :: _ :: _ => simp [hmb] at hEx

theorem extractSpecArm_valid {t : TyEnv} {c : Code} {arm : SpecArm}
    (hEx : extractSpecArm? t c = some arm) :
    match arm.expr with
    | .var v => lookupTy? t v = some arm.ty
    | .lit bv => arm.ty.clamp bv = bv
    | .bin _ a b => lookupTy? t a = some arm.ty ∧ lookupTy? t b = some arm.ty
    | .una _ a => lookupTy? t a = some arm.ty := by
  cases c <;> simp only [extractSpecArm?] at hEx
  case ret v =>
    cases hv : lookupTy? t v with
    | none => simp [hv] at hEx
    | some s =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
      subst hEx; exact hv
  case jmp id args =>
    match args with
    | [v] =>
      cases hv : lookupTy? t v with
      | none => simp [hv] at hEx
      | some s =>
        simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
        subst hEx; exact hv
    | [] | _ :: _ :: _ => simp at hEx
  case letLit dst ty lit k =>
    match ty, lit with
    | .scalar s, .word s' bv =>
      cases hk : extractTerm? k with
      | none => simp [hk] at hEx
      | some p =>
        obtain ⟨term, outV⟩ := p
        simp only [hk, Option.bind_eq_bind, Option.bind_some] at hEx
        split at hEx
        · obtain rfl := Option.some.inj hEx; exact clamp_clamp s bv
        · cases hEx
    | .obj, _ | .unit, _ | .scalar _, .imm _ | .scalar _, .unit => simp at hEx
  case letOp dst ty op args k =>
    match ty with
    | .scalar s =>
      cases hk : extractTerm? k with
      | none => simp [hk] at hEx
      | some p =>
        obtain ⟨term, outV⟩ := p
        simp only [hk, Option.bind_eq_bind, Option.bind_some] at hEx
        split at hEx
        · cases hEx
        · cases he : extractOpExpr? t s op args with
          | none => simp [he] at hEx
          | some expr =>
            simp only [he, Option.bind_some, Option.some.injEq] at hEx
            subst hEx
            have hOp := extractOpExpr_valid he
            cases expr <;> simp only at hOp ⊢
            · exact ⟨hOp.2.2.1, hOp.2.2.2⟩
            · exact hOp.2.2
    | .obj | .unit => simp at hEx
  all_goals cases hEx

theorem extractSpecArm_taken {prog : ProgEnv} {t : TyEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {c : Code} {arm : SpecArm} {bv : BitVec 64}
    (hEx : extractSpecArm? t c = some arm)
    (hN : EnvNorm env)
    (hVal : evalSpecExpr env arm.ty arm.expr = some bv)
    (hEv : OmniEval prog env jps h c Q) :
    TermStep prog jps h Q arm.term (.word arm.ty bv) := by
  cases c <;> simp only [extractSpecArm?] at hEx
  case ret v =>
    cases hv : lookupTy? t v with
    | none => simp [hv] at hEx
    | some s =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
      subst hEx
      cases hEv with
      | @ret _ _ _ _ v0 _ hx hwf hQ =>
        cases v0 with
        | word s1 bv1 =>
          simp only [evalSpecExpr, hx, Option.bind_eq_bind, Option.bind_some] at hVal
          by_cases hs : (s == s1) = true
          · simp only [hs, ↓reduceIte, Option.some.injEq] at hVal
            have es := sty_eq_of_beq hs; subst es
            have hn : s.clamp bv1 = bv1 := lookup_norm hN hx
            rw [← hVal, hn]
            exact ⟨hwf, hQ⟩
          · simp [hs] at hVal
        | ptr _ | imm _ | unit => simp [evalSpecExpr, hx] at hVal
  case jmp id args =>
    match args with
    | [v] =>
      cases hv : lookupTy? t v with
      | none => simp [hv] at hEx
      | some s =>
        simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
        subst hEx
        cases hEv with
        | jmp hargs hfind hbind hbody =>
          obtain ⟨va, hva, rfl⟩ := mapM1_inv hargs
          cases va with
          | word s1 bv1 =>
            simp only [evalSpecExpr, hva, Option.bind_eq_bind, Option.bind_some] at hVal
            by_cases hs : (s == s1) = true
            · simp only [hs, ↓reduceIte, Option.some.injEq] at hVal
              have es := sty_eq_of_beq hs; subst es
              have hn : s.clamp bv1 = bv1 := lookup_norm hN hva
              rw [← hVal, hn]
              exact ⟨_, _, _, _, _, hfind, hbind, hbody⟩
            · simp [hs] at hVal
          | ptr _ | imm _ | unit => simp [evalSpecExpr, hva] at hVal
    | [] | _ :: _ :: _ => simp at hEx
  case letLit dst ty lit k =>
    match ty, lit with
    | .scalar s, .word s' bv0 =>
      cases hk : extractTerm? k with
      | none => simp [hk] at hEx
      | some p =>
        obtain ⟨term, outV⟩ := p
        simp only [hk, Option.bind_eq_bind, Option.bind_some] at hEx
        split at hEx
        · rename_i hc
          cases hEx
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hs, hout⟩ := hc
          simp only [beq_iff_eq] at hout
          subst hout
          have es := sty_eq_of_beq hs; subst es
          simp only [evalSpecExpr, clamp_clamp, Option.some.injEq] at hVal
          subst hVal
          cases hEv with
          | letLit hkEv =>
            refine extractTerm_taken hk ?_ hkEv
            rw [lookup_bind]; simp [evalLit]
        · cases hEx
    | .obj, _ | .unit, _ | .scalar _, .imm _ | .scalar _, .unit => simp at hEx
  case letOp dst ty op args k =>
    match ty with
    | .scalar s =>
      cases hk : extractTerm? k with
      | none => simp [hk] at hEx
      | some p =>
        obtain ⟨term, outV⟩ := p
        simp only [hk, Option.bind_eq_bind, Option.bind_some] at hEx
        split at hEx
        · cases hEx
        · rename_i hout
          simp only [bne_iff_ne, ne_eq, Classical.not_not] at hout
          subst hout
          cases he : extractOpExpr? t s op args with
          | none => simp [he] at hEx
          | some expr =>
            simp only [he, Option.bind_some, Option.some.injEq] at hEx
            subst hEx
            have hOp := extractOpExpr_valid he
            cases hEv with
            | letOp hargs hop hkEv =>
              cases expr with
              | var _ => exact False.elim hOp
              | lit _ => exact False.elim hOp
              | bin bop a b =>
                obtain ⟨rfl, rfl, -, -⟩ := hOp
                obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2_inv hargs
                cases va <;> cases vb <;>
                  simp only [evalSpecExpr, ha, hb, Option.bind_eq_bind, Option.bind_some] at hVal
                all_goals (try cases hVal)
                rename_i s1 b1 s2 b2
                by_cases hs12 : (s == s1 && s == s2) = true
                · simp only [hs12, ↓reduceIte, Option.some.injEq] at hVal
                  simp only [Bool.and_eq_true] at hs12
                  have e1 := sty_eq_of_beq hs12.1; have e2 := sty_eq_of_beq hs12.2
                  subst e1; subst e2
                  rw [evalTotalBin_prim] at hop
                  cases hop; subst hVal
                  exact extractTerm_taken hk (by rw [lookup_bind]; simp) hkEv
                · simp [hs12] at hVal
              | una uop a =>
                obtain ⟨rfl, rfl, -⟩ := hOp
                obtain ⟨va, ha, rfl⟩ := mapM1_inv hargs
                cases va <;>
                  simp only [evalSpecExpr, ha, Option.bind_eq_bind, Option.bind_some] at hVal
                all_goals (try cases hVal)
                rename_i s1 b1
                by_cases hs1 : (s == s1) = true
                · simp only [hs1, ↓reduceIte, Option.some.injEq] at hVal
                  have e1 := sty_eq_of_beq hs1; subst e1
                  have hna : s.clamp b1 = b1 := lookup_norm hN ha
                  rw [evalTotalUna_prim uop s b1 h hna] at hop
                  cases hop; subst hVal
                  exact extractTerm_taken hk (by rw [lookup_bind]; simp) hkEv
                · simp [hs1] at hVal
    | .obj | .unit => simp at hEx
  all_goals cases hEx

theorem wrapSpecExpr_total {B : Nat} {prog : ProgEnv} {t : TyEnv} {envO envCur : VarEnv}
    {jps : JPEnv} {h : Heap} {c : Code} {arm : SpecArm} (nv : VarId)
    (hEx : extractSpecArm? t c = some arm)
    (hS : TyEnvSound t envO) (hSCur : TyEnvSound t envCur)
    (hTB : TyEnvBounded B t) (hA : Agree B envO envCur)
    (hNCur : EnvNorm envCur) (hBnv : B ≤ nv) :
    ∃ bv envNext,
      evalSpecExpr envO arm.ty arm.expr = some bv ∧
      arm.ty.clamp bv = bv ∧
      (specOutVar arm.expr nv).1 < (specOutVar arm.expr nv).2 ∧
      nv ≤ (specOutVar arm.expr nv).2 ∧
      Agree nv envCur envNext ∧
      Agree B envO envNext ∧
      TyEnvSound t envNext ∧
      EnvNorm envNext ∧
      envNext.lookup? (specOutVar arm.expr nv).1 = some (.word arm.ty bv) ∧
      ∀ k Q, OmniEval prog envNext jps h k Q →
        OmniEval prog envCur jps h (wrapSpecExpr arm.ty arm.expr nv k) Q := by
  have hV := extractSpecArm_valid hEx
  cases he : arm.expr with
  | var v =>
    rw [he] at hV
    obtain ⟨bv0, hbv0⟩ := hS v arm.ty hV
    have hvB : v < B := hTB v arm.ty hV
    have hcur : envCur.lookup? v = some (.word arm.ty bv0) := (hA v hvB).trans hbv0
    have hn0 : arm.ty.clamp bv0 = bv0 := lookup_norm hNCur hcur
    refine ⟨bv0, envCur, ?_, hn0, Nat.lt_of_lt_of_le hvB hBnv, Nat.le_refl _,
      fun _ _ => rfl, hA, hSCur, hNCur, hcur, fun _ _ hk => hk⟩
    simp [evalSpecExpr, hbv0, hn0]
  | lit bv0 =>
    rw [he] at hV
    let bv := arm.ty.clamp bv0
    let envNext := envCur.bind nv (evalLit (.word arm.ty bv))
    have hAgrNv : Agree nv envCur envNext := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
    have hAgrB : Agree B envO envNext := fun x hx =>
      (hAgrNv x (Nat.lt_of_lt_of_le hx hBnv)).trans (hA x hx)
    refine ⟨bv, envNext, rfl, clamp_clamp _ _, Nat.lt_succ_self _, Nat.le_succ _,
      hAgrNv, hAgrB, tyEnvSound_bind_high _ hTB hBnv hSCur,
      bind_norm hNCur (evalLit_norm _), ?_, fun _ _ hk => .letLit hk⟩
    dsimp only [envNext, specOutVar]
    rw [lookup_bind]; simp [evalLit, bv, clamp_clamp]
  | bin bop a b =>
    rw [he] at hV
    obtain ⟨bvA, ha⟩ := hS a arm.ty hV.1
    obtain ⟨bvB, hb⟩ := hS b arm.ty hV.2
    have ha' : envCur.lookup? a = some (.word arm.ty bvA) := (hA a (hTB a arm.ty hV.1)).trans ha
    have hb' : envCur.lookup? b = some (.word arm.ty bvB) := (hA b (hTB b arm.ty hV.2)).trans hb
    let bv := evalTotalBin bop arm.ty bvA bvB
    let envNext := envCur.bind nv (.word arm.ty bv)
    have hAgrNv : Agree nv envCur envNext := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
    have hAgrB : Agree B envO envNext := fun x hx =>
      (hAgrNv x (Nat.lt_of_lt_of_le hx hBnv)).trans (hA x hx)
    have hvN : ValNorm (.word arm.ty bv) := evalTotalBin_clamp bop arm.ty bvA bvB
    refine ⟨bv, envNext, ?_, hvN, Nat.lt_succ_self _, Nat.le_succ _,
      hAgrNv, hAgrB, tyEnvSound_bind_high _ hTB hBnv hSCur,
      bind_norm hNCur hvN, ?_, fun _ _ hk => ?_⟩
    · simp [evalSpecExpr, ha, hb, bv]
    · dsimp only [envNext, specOutVar]; rw [lookup_bind]; simp
    · exact .letOp (by simp [ha', hb']) (evalTotalBin_prim bop arm.ty bvA bvB h) hk
  | una uop a =>
    rw [he] at hV
    obtain ⟨bvA, ha⟩ := hS a arm.ty hV
    have ha' : envCur.lookup? a = some (.word arm.ty bvA) := (hA a (hTB a arm.ty hV)).trans ha
    have hna : arm.ty.clamp bvA = bvA := lookup_norm hNCur ha'
    let bv := evalTotalUna uop arm.ty bvA
    let envNext := envCur.bind nv (.word arm.ty bv)
    have hAgrNv : Agree nv envCur envNext := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
    have hAgrB : Agree B envO envNext := fun x hx =>
      (hAgrNv x (Nat.lt_of_lt_of_le hx hBnv)).trans (hA x hx)
    have hvN : ValNorm (.word arm.ty bv) := evalTotalUna_clamp uop arm.ty bvA
    refine ⟨bv, envNext, ?_, hvN, Nat.lt_succ_self _, Nat.le_succ _,
      hAgrNv, hAgrB, tyEnvSound_bind_high _ hTB hBnv hSCur,
      bind_norm hNCur hvN, ?_, fun _ _ hk => ?_⟩
    · simp [evalSpecExpr, ha, bv]
    · dsimp only [envNext, specOutVar]; rw [lookup_bind]; simp
    · exact .letOp (by simp [ha']) (evalTotalUna_prim uop arm.ty bvA h hna) hk

theorem wrapMatCond_sound {B : Nat} {prog : ProgEnv} {tG : TyEnv} {envO envCur : VarEnv}
    {jps : JPEnv} {h : Heap} {cond : GuardCond} {mc : MatCond} {b : Bool} (nv : VarId)
    (hMc : materializeGuardCond? tG cond = some mc)
    (hG : evalGuard cond envO h = some b)
    (hvars : ∀ x ∈ cond.readVars, x < B)
    (hSCur : TyEnvSound tG envCur) (hTB : TyEnvBounded B tG)
    (hA : Agree B envO envCur) (hNCur : EnvNorm envCur) (hBnv : B ≤ nv) :
    ∃ sc cBits envNext,
      (sc.clamp cBits != 0#64) = b ∧
      (condOutVar mc nv).1 < (condOutVar mc nv).2 ∧
      nv ≤ (condOutVar mc nv).2 ∧
      Agree nv envCur envNext ∧
      EnvNorm envNext ∧
      envNext.lookup? (condOutVar mc nv).1 = some (.word sc cBits) ∧
      ∀ k Q, OmniEval prog envNext jps h k Q →
        OmniEval prog envCur jps h (wrapMatCond mc nv k) Q := by
  have hGCur : evalGuard cond envCur h = some b := (agree_evalGuard hA cond hvars).trans hG
  cases cond <;> simp only [materializeGuardCond?] at hMc
  case constBool b0 =>
    simp only [Option.some.injEq] at hMc; subst hMc
    simp only [evalGuard, Option.some.injEq] at hGCur; subst hGCur
    let cBits : BitVec 64 := if b0 then 1#64 else 0#64
    let envNext := envCur.bind nv (evalLit (.word .i1 cBits))
    refine ⟨.i1, ScalarTy.i1.clamp cBits, envNext, ?_, Nat.lt_succ_self _, Nat.le_succ _,
      agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl),
      bind_norm hNCur (evalLit_norm _), ?_, fun _ _ hk => .letLit hk⟩
    · rw [clamp_clamp]; exact i1_clamp_bool_ne_zero b0
    · dsimp only [envNext, condOutVar]; rw [lookup_bind]; simp [evalLit]
  case varTrue v =>
    split at hMc
    · rename_i his
      cases hMc
      cases hty : lookupTy? tG v with
      | none => rw [hty] at his; simp at his
      | some sc =>
        obtain ⟨cBits, hv⟩ := hSCur v sc hty
        have hvB : v < B := hTB v sc hty
        simp only [evalGuard, hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hGCur
        exact ⟨sc, cBits, envCur, hGCur, Nat.lt_of_lt_of_le hvB hBnv, Nat.le_refl _,
          fun _ _ => rfl, hNCur, hv, fun _ _ hk => hk⟩
    · cases hMc
  case wordEq s a bArg =>
    simp only [Option.some.injEq] at hMc; subst hMc
    simp only [evalGuard, Option.bind_eq_bind] at hGCur
    cases ha : envCur.lookup? a with
    | none => simp [ha] at hGCur
    | some va =>
      cases hb : envCur.lookup? bArg with
      | none => simp [ha, hb] at hGCur
      | some vb =>
        cases va <;> cases vb <;> simp only [ha, hb, Option.bind_some] at hGCur
        all_goals (try cases hGCur)
        rename_i s1 b1 s2 b2
        by_cases hs : (s == s1 && s == s2) = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hGCur
          subst hGCur
          simp only [Bool.and_eq_true] at hs
          have e1 := sty_eq_of_beq hs.1; have e2 := sty_eq_of_beq hs.2
          subst e1; subst e2
          let cBits : BitVec 64 := if (s.clamp b1 == s.clamp b2) then 1#64 else 0#64
          let envNext := envCur.bind nv (.word .i1 cBits)
          have hvN : ValNorm (.word .i1 cBits) := by
            show ScalarTy.i1.clamp cBits = cBits
            dsimp only [cBits]; split <;> decide
          refine ⟨.i1, cBits, envNext, i1_clamp_bool_ne_zero _, Nat.lt_succ_self _, Nat.le_succ _,
            agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl),
            bind_norm hNCur hvN, ?_, fun _ _ hk => ?_⟩
          · dsimp only [envNext, condOutVar]; rw [lookup_bind]; simp
          · dsimp only [wrapMatCond]
            exact .letOp (argVals := [.word s b1, .word s b2]) (v := .word .i1 cBits)
              (by simp [ha, hb]) (by simp [evalPrimOp, cBits]) hk
        · simp [hs] at hGCur
  case wordUlt s a bArg =>
    simp only [Option.some.injEq] at hMc; subst hMc
    simp only [evalGuard, Option.bind_eq_bind] at hGCur
    cases ha : envCur.lookup? a with
    | none => simp [ha] at hGCur
    | some va =>
      cases hb : envCur.lookup? bArg with
      | none => simp [ha, hb] at hGCur
      | some vb =>
        cases va <;> cases vb <;> simp only [ha, hb, Option.bind_some] at hGCur
        all_goals (try cases hGCur)
        rename_i s1 b1 s2 b2
        by_cases hs : (s == s1 && s == s2) = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hGCur
          subst hGCur
          simp only [Bool.and_eq_true] at hs
          have e1 := sty_eq_of_beq hs.1; have e2 := sty_eq_of_beq hs.2
          subst e1; subst e2
          let cBits : BitVec 64 := if (s.clamp b1).ult (s.clamp b2) then 1#64 else 0#64
          let envNext := envCur.bind nv (.word .i1 cBits)
          have hvN : ValNorm (.word .i1 cBits) := by
            show ScalarTy.i1.clamp cBits = cBits
            dsimp only [cBits]; split <;> decide
          refine ⟨.i1, cBits, envNext, i1_clamp_bool_ne_zero _, Nat.lt_succ_self _, Nat.le_succ _,
            agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl),
            bind_norm hNCur hvN, ?_, fun _ _ hk => ?_⟩
          · dsimp only [envNext, condOutVar]; rw [lookup_bind]; simp
          · dsimp only [wrapMatCond]
            exact .letOp (argVals := [.word s b1, .word s b2]) (v := .word .i1 cBits)
              (by simp [ha, hb]) (by simp [evalPrimOp, cBits]) hk
        · simp [hs] at hGCur
  case nonZero s v =>
    simp only [Option.some.injEq] at hMc; subst hMc
    simp only [evalGuard, Option.bind_eq_bind] at hGCur
    cases hv : envCur.lookup? v with
    | none => simp [hv] at hGCur
    | some vv =>
      cases vv <;> simp only [hv, Option.bind_some] at hGCur
      all_goals (try cases hGCur)
      rename_i s1 b1
      by_cases hs : (s == s1) = true
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hGCur
        have es := sty_eq_of_beq hs; subst es; subst hGCur
        have hvB : v < B := hvars v (by simp [GuardCond.readVars])
        have hne_v : v ≠ nv := Nat.ne_of_lt (Nat.lt_of_lt_of_le hvB hBnv)
        let envZ := envCur.bind nv (evalLit (.word s 0#64))
        let cBits : BitVec 64 := if (s.clamp b1 != 0#64) then 1#64 else 0#64
        let envNext := envZ.bind (nv + 1) (.word .i1 cBits)
        have hAgr1 : Agree nv envCur envZ := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
        have hAgr2 : Agree nv envCur envNext := fun x hx =>
          (agree_bind_high _ (Nat.le_succ nv) (fun _ _ => rfl) x hx).trans (hAgr1 x hx)
        have hvN : ValNorm (.word .i1 cBits) := by
          show ScalarTy.i1.clamp cBits = cBits
          dsimp only [cBits]; split <;> decide
        refine ⟨.i1, cBits, envNext, i1_clamp_bool_ne_zero _, Nat.lt_succ_self _,
          Nat.le_trans (Nat.le_succ nv) (Nat.le_succ (nv + 1)),
          hAgr2, bind_norm (bind_norm hNCur (evalLit_norm _)) hvN,
          ?_, fun _ _ hk => ?_⟩
        · dsimp only [envNext, condOutVar]; rw [lookup_bind]; simp
        · dsimp only [wrapMatCond]
          refine .letLit (.letOp (argVals := [.word s b1, .word s 0#64]) ?_ ?_ hk)
          · have hvZ : (envCur.bind nv (evalLit (.word s 0#64))).lookup? v = some (.word s b1) := by
              rw [lookup_bind]; simp [hne_v, hv]
            have hnvZ : (envCur.bind nv (evalLit (.word s 0#64))).lookup? nv = some (.word s 0#64) := by
              rw [lookup_bind]; simp [evalLit, clamp_zero]
            simp [hvZ, hnvZ]
          · simp [evalPrimOp, clamp_zero, cBits]
      · simp [hs] at hGCur
  all_goals cases hMc

theorem tryGuardSelect_sound {B : Nat} {prog : ProgEnv} {tG : TyEnv} {envO : VarEnv}
    {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {cond : GuardCond} {b : Bool}
    {f' r' selCode : Code} (nv : VarId) {nv' : VarId}
    (hSel : tryGuardSelect? tG nv cond f' r' = some (selCode, nv'))
    (hG : evalGuard cond envO h = some b)
    (hvars : ∀ x ∈ cond.readVars, x < B)
    (hS : TyEnvSound tG envO) (hTB : TyEnvBounded B tG)
    (hN : EnvNorm envO) (hBnv : B ≤ nv)
    (hBranch : if b then OmniEval prog envO jps h f' Q else OmniEval prog envO jps h r' Q) :
    OmniEval prog envO jps h selCode Q := by
  unfold tryGuardSelect? at hSel
  cases hMc : materializeGuardCond? tG cond with
  | none => simp [hMc] at hSel
  | some mc =>
    cases hExT : extractSpecArm? tG f' with
    | none => simp [hMc, hExT] at hSel
    | some armT =>
      cases hExF : extractSpecArm? tG r' with
      | none => simp [hMc, hExT, hExF] at hSel
      | some armF =>
        simp only [hMc, hExT, hExF, Option.bind_eq_bind, Option.bind_some] at hSel
        split at hSel
        · rename_i hEqs
          cases hSel
          simp only [Bool.and_eq_true] at hEqs
          have hTyEq : armT.ty = armF.ty := sty_eq_of_beq hEqs.1
          have hTermEq : armT.term = armF.term := armTerm_eq_of_beq hEqs.2
          obtain ⟨bvT, env1, hValT, hClampT, hvT_lt, hnv1, _, hA1, hS1, hN1, hLookT, hWrapT⟩ :=
            wrapSpecExpr_total (prog := prog) (jps := jps) (h := h) nv hExT hS hS hTB
              (fun _ _ => rfl) hN hBnv
          obtain ⟨bvF, env2, hValF, hClampF, hvF_lt, hnv2, hAgr12, hA2, hS2, hN2, hLookF, hWrapF⟩ :=
            wrapSpecExpr_total (prog := prog) (jps := jps) (h := h)
              (specOutVar armT.expr nv).2 hExF hS hS1 hTB
              hA1 hN1 (Nat.le_trans hBnv hnv1)
          rw [← hTyEq] at hClampF hLookF hWrapF
          obtain ⟨sc, cBits, env3, hCondB, _, _, hAgr23, _, hLookC, hWrapC⟩ :=
            wrapMatCond_sound (prog := prog) (jps := jps) (h := h)
              (specOutVar armF.expr (specOutVar armT.expr nv).2).2 hMc hG hvars hS2 hTB
              hA2 hN2 (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
          have hLookT3 : env3.lookup? (specOutVar armT.expr nv).1 = some (.word armT.ty bvT) :=
            (hAgr23 _ (Nat.lt_of_lt_of_le hvT_lt hnv2)).trans ((hAgr12 _ hvT_lt).trans hLookT)
          have hLookF3 : env3.lookup? (specOutVar armF.expr (specOutVar armT.expr nv).2).1 =
              some (.word armT.ty bvF) :=
            (hAgr23 _ hvF_lt).trans hLookF
          apply hWrapT
          apply hWrapF
          apply hWrapC
          refine .letOp (argVals := [.word sc cBits, .word armT.ty bvT, .word armT.ty bvF])
            (v := .word armT.ty (if b then bvT else bvF))
            (by simp [hLookC, hLookT3, hLookF3])
            (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, hCondB, hClampT, hClampF]) ?_
          apply term_emit_of_step (val := .word armT.ty (if b then bvT else bvF))
            (by rw [lookup_bind]; simp)
          cases b with
          | true =>
            simp only [↓reduceIte] at hBranch ⊢
            exact extractSpecArm_taken hExT hN hValT hBranch
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢
            rw [hTermEq, hTyEq]
            exact extractSpecArm_taken hExF hN hValF hBranch
        · cases hSel

theorem tryCasesSelect_sound {B : Nat} {prog : ProgEnv} {t : TyEnv} {envO : VarEnv}
    {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {scrut : VarId} {scrutVal : Val}
    {alts' : List (Alt Code)} {def' : Option Code} {envM : VarEnv} {br' selCode : Code}
    (nv : VarId) {nv' : VarId}
    (hSel : tryCasesSelect? t nv scrut alts' def' = some (selCode, nv'))
    (hScrut : envO.lookup? scrut = some scrutVal)
    (hMatch : matchCases scrutVal h envO alts' def' = some (envM, br'))
    (hS : TyEnvSound t envO) (hTB : TyEnvBounded B t)
    (hN : EnvNorm envO) (hBnv : B ≤ nv)
    (hBranch : OmniEval prog envM jps h br' Q) :
    OmniEval prog envO jps h selCode Q := by
  unfold tryCasesSelect? at hSel
  split at hSel
  · rename_i sc litBv armM armD
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at hSel
    | some sScrut =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hSel
      split at hSel
      · cases hSel
      · rename_i hScEq
        have hScEq' : sScrut = sc := sty_eq_of_not_bne hScEq
        subst hScEq'
        cases hExM : extractSpecArm? t armM with
        | none => simp [hExM] at hSel
        | some aM =>
          cases hExD : extractSpecArm? t armD with
          | none => simp [hExM, hExD] at hSel
          | some aD =>
            simp only [hExM, hExD, Option.bind_some] at hSel
            split at hSel
            · rename_i hEqs
              cases hSel
              simp only [Bool.and_eq_true] at hEqs
              have hTyEq : aM.ty = aD.ty := sty_eq_of_beq hEqs.1
              have hTermEq : aM.term = aD.term := armTerm_eq_of_beq hEqs.2
              obtain ⟨vSc, hvSc⟩ := hS scrut sScrut hs
              rw [hvSc] at hScrut; cases hScrut
              have hScB : scrut < B := hTB scrut sScrut hs
              have hNormSc : sScrut.clamp vSc = vSc := lookup_norm hN hvSc
              obtain ⟨bvM, env1, hValM, hClampM, hvM_lt, hnv1, _, hA1, hS1, hN1, hLookM, hWrapM⟩ :=
                wrapSpecExpr_total (prog := prog) (jps := jps) (h := h) nv hExM hS hS hTB
                  (fun _ _ => rfl) hN hBnv
              obtain ⟨bvD, env2, hValD, hClampD, hvD_lt, hnv2, hAgr12, hA2, _, _, hLookD, hWrapD⟩ :=
                wrapSpecExpr_total (prog := prog) (jps := jps) (h := h)
                  (specOutVar aM.expr nv).2 hExD hS hS1 hTB
                  hA1 hN1 (Nat.le_trans hBnv hnv1)
              rw [← hTyEq] at hClampD hLookD hWrapD
              have hLookM2 : env2.lookup? (specOutVar aM.expr nv).1 = some (.word aM.ty bvM) :=
                (hAgr12 _ hvM_lt).trans hLookM
              have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) :=
                (hA2 scrut hScB).trans hvSc
              apply hWrapM
              apply hWrapD
              let nv2 := (specOutVar aD.expr (specOutVar aM.expr nv).2).2
              have hScLt2 : scrut < nv2 :=
                Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
              have hScNe : scrut ≠ nv2 := Nat.ne_of_lt hScLt2
              have hVmLt2 : (specOutVar aM.expr nv).1 < nv2 := Nat.lt_of_lt_of_le hvM_lt hnv2
              have hVmNe1 : (specOutVar aM.expr nv).1 ≠ nv2 := Nat.ne_of_lt hVmLt2
              have hVmNe2 : (specOutVar aM.expr nv).1 ≠ nv2 + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hVmLt2)
              have hVdNe1 : (specOutVar aD.expr (specOutVar aM.expr nv).2).1 ≠ nv2 := Nat.ne_of_lt hvD_lt
              have hVdNe2 : (specOutVar aD.expr (specOutVar aM.expr nv).2).1 ≠ nv2 + 1 :=
                Nat.ne_of_lt (Nat.lt_succ_of_lt hvD_lt)
              let eqB : Bool := sScrut.clamp vSc == sScrut.clamp litBv
              let cBits : BitVec 64 := if eqB then 1#64 else 0#64
              refine .letLit (.letOp (argVals := [.word sScrut vSc, .word sScrut (sScrut.clamp litBv)])
                (v := .word .i1 cBits) ?_ ?_ ?_)
              · have h1 : (env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).lookup? scrut =
                    some (.word sScrut vSc) := by
                  rw [lookup_bind]; simp [hScNe, hLookSc2]
                have h2 : (env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).lookup? nv2 =
                    some (.word sScrut (sScrut.clamp litBv)) := by
                  rw [lookup_bind]; simp [evalLit, clamp_clamp]
                dsimp only [nv2] at h1 h2
                simp [h1, h2]
              · simp [evalPrimOp, clamp_clamp, cBits, eqB]
              · refine .letOp (argVals := [.word .i1 cBits, .word aM.ty bvM, .word aM.ty bvD])
                  (v := .word aM.ty (if eqB then bvM else bvD)) ?_
                  (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte,
                    i1_clamp_bool_ne_zero, hClampM, hClampD, cBits]) ?_
                · have hC : ((env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).bind
                      (nv2 + 1) (.word .i1 cBits)).lookup? (nv2 + 1) = some (.word .i1 cBits) := by
                    rw [lookup_bind]; simp
                  have hM' : ((env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).bind
                      (nv2 + 1) (.word .i1 cBits)).lookup? (specOutVar aM.expr nv).1 =
                      some (.word aM.ty bvM) := by
                    rw [lookup_bind]; simp only [hVmNe2, ↓reduceIte]
                    rw [lookup_bind]; simp [hVmNe1, hLookM2]
                  have hD' : ((env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).bind
                      (nv2 + 1) (.word .i1 cBits)).lookup?
                      (specOutVar aD.expr (specOutVar aM.expr nv).2).1 =
                      some (.word aM.ty bvD) := by
                    rw [lookup_bind]; simp only [hVdNe2, ↓reduceIte]
                    rw [lookup_bind]; simp [hVdNe1, hLookD]
                  dsimp only [nv2] at hC hM' hD'
                  simp [hC, hM', hD']
                · apply term_emit_of_step
                    (val := .word aM.ty (if eqB then bvM else bvD))
                    (by rw [lookup_bind]; simp)
                  simp only [matchCases, Lit.normalized, evalLit, clamp_clamp] at hMatch
                  have hBeqEq : ((Val.word sScrut (sScrut.clamp litBv) == Val.word sScrut vSc)) = eqB := by
                    change (sScrut == sScrut && sScrut.clamp litBv == vSc) =
                      (sScrut.clamp vSc == sScrut.clamp litBv)
                    rw [sty_beq_self, Bool.true_and, hNormSc]
                    by_cases hE : sScrut.clamp litBv = vSc
                    · subst hE; simp
                    · simp [beq_eq_false_iff_ne.mpr hE, beq_eq_false_iff_ne.mpr (Ne.symm hE)]
                  rw [hBeqEq] at hMatch
                  cases hEqB : eqB
                  · rw [hEqB] at hMatch
                    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
                      Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    rw [hTermEq, hTyEq]
                    exact extractSpecArm_taken hExD hN hValD hBranch
                  · rw [hEqB] at hMatch
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    exact extractSpecArm_taken hExM hN hValM hBranch
            · cases hSel
  · rename_i sc1 b1 arm1 sc2 b2 arm2
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at hSel
    | some sScrut =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hSel
      split at hSel
      · cases hSel
      · rename_i hScEq
        simp only [Bool.or_eq_true, not_or] at hScEq
        have eSc1 : sScrut = sc1 := sty_eq_of_not_bne hScEq.1
        have eSc2 : sc1 = sc2 := sty_eq_of_not_bne hScEq.2
        subst eSc1; subst eSc2
        obtain ⟨vSc, hvSc⟩ := hS scrut sScrut hs
        rw [hvSc] at hScrut; cases hScrut
        have hScB : scrut < B := hTB scrut sScrut hs
        split at hSel
        · rename_i h10
          simp only [Bool.and_eq_true, beq_iff_eq] at h10
          cases hEx1 : extractSpecArm? t arm1 with
          | none => simp [hEx1] at hSel
          | some a1 =>
            cases hEx0 : extractSpecArm? t arm2 with
            | none => simp [hEx1, hEx0] at hSel
            | some a0 =>
              simp only [hEx1, hEx0, Option.bind_some] at hSel
              split at hSel
              · rename_i hEqs
                cases hSel
                simp only [Bool.and_eq_true] at hEqs
                have hTyEq : a1.ty = a0.ty := sty_eq_of_beq hEqs.1
                have hTermEq : a1.term = a0.term := armTerm_eq_of_beq hEqs.2
                obtain ⟨bv1, env1, hVal1, hClamp1, hv1_lt, hnv1, _, hA1, hS1, hN1, hLook1, hWrap1⟩ :=
                  wrapSpecExpr_total (prog := prog) (jps := jps) (h := h) nv hEx1 hS hS hTB
                    (fun _ _ => rfl) hN hBnv
                obtain ⟨bv0, env2, hVal0, hClamp0, _, _, hAgr12, hA2, _, _, hLook0, hWrap0⟩ :=
                  wrapSpecExpr_total (prog := prog) (jps := jps) (h := h)
                    (specOutVar a1.expr nv).2 hEx0 hS hS1 hTB
                    hA1 hN1 (Nat.le_trans hBnv hnv1)
                rw [← hTyEq] at hClamp0 hLook0 hWrap0
                have hLook1_2 : env2.lookup? (specOutVar a1.expr nv).1 = some (.word a1.ty bv1) :=
                  (hAgr12 _ hv1_lt).trans hLook1
                have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) := (hA2 scrut hScB).trans hvSc
                apply hWrap1
                apply hWrap0
                refine .letOp (argVals := [.word sScrut vSc, .word a1.ty bv1, .word a1.ty bv0])
                  (v := .word a1.ty (if sScrut.clamp vSc != 0#64 then bv1 else bv0))
                  (by simp [hLookSc2, hLook1_2, hLook0])
                  (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, hClamp1, hClamp0]) ?_
                apply term_emit_of_step
                  (val := .word a1.ty (if sScrut.clamp vSc != 0#64 then bv1 else bv0))
                  (by rw [lookup_bind]; simp)
                simp only [matchCases, Lit.normalized, evalLit, h10.1, h10.2] at hMatch
                split at hMatch
                · rename_i hc1
                  simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                  obtain ⟨rfl, rfl⟩ := hMatch
                  obtain rfl := (word_beq_same_ty hc1).symm
                  rw [clamp_clamp, clamp_one]
                  have hT1 : ((1#64 : BitVec 64) != 0#64) = true := by decide
                  rw [hT1]; simp only [↓reduceIte]
                  exact extractSpecArm_taken hEx1 hN hVal1 hBranch
                · split at hMatch
                  · rename_i hc0
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    obtain rfl := (word_beq_same_ty hc0).symm
                    rw [clamp_clamp, clamp_zero]
                    have hF0 : ((0#64 : BitVec 64) != 0#64) = false := by decide
                    rw [hF0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hTermEq, hTyEq]
                    exact extractSpecArm_taken hEx0 hN hVal0 hBranch
                  · simp [Option.map] at hMatch
              · cases hSel
        · split at hSel
          · rename_i h01
            simp only [Bool.and_eq_true, beq_iff_eq] at h01
            cases hEx0 : extractSpecArm? t arm1 with
            | none => simp [hEx0] at hSel
            | some a0 =>
              cases hEx1 : extractSpecArm? t arm2 with
              | none => simp [hEx0, hEx1] at hSel
              | some a1 =>
                simp only [hEx0, hEx1, Option.bind_some] at hSel
                split at hSel
                · rename_i hEqs
                  cases hSel
                  simp only [Bool.and_eq_true] at hEqs
                  have hTyEq : a1.ty = a0.ty := sty_eq_of_beq hEqs.1
                  have hTermEq : a1.term = a0.term := armTerm_eq_of_beq hEqs.2
                  obtain ⟨bv1, env1, hVal1, hClamp1, hv1_lt, hnv1, _, hA1, hS1, hN1, hLook1, hWrap1⟩ :=
                    wrapSpecExpr_total (prog := prog) (jps := jps) (h := h) nv hEx1 hS hS hTB
                      (fun _ _ => rfl) hN hBnv
                  obtain ⟨bv0, env2, hVal0, hClamp0, _, _, hAgr12, hA2, _, _, hLook0, hWrap0⟩ :=
                    wrapSpecExpr_total (prog := prog) (jps := jps) (h := h)
                      (specOutVar a1.expr nv).2 hEx0 hS hS1 hTB
                      hA1 hN1 (Nat.le_trans hBnv hnv1)
                  rw [← hTyEq] at hClamp0 hLook0 hWrap0
                  have hLook1_2 : env2.lookup? (specOutVar a1.expr nv).1 = some (.word a1.ty bv1) :=
                    (hAgr12 _ hv1_lt).trans hLook1
                  have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) := (hA2 scrut hScB).trans hvSc
                  apply hWrap1
                  apply hWrap0
                  refine .letOp (argVals := [.word sScrut vSc, .word a1.ty bv1, .word a1.ty bv0])
                    (v := .word a1.ty (if sScrut.clamp vSc != 0#64 then bv1 else bv0))
                    (by simp [hLookSc2, hLook1_2, hLook0])
                    (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, hClamp1, hClamp0]) ?_
                  apply term_emit_of_step
                    (val := .word a1.ty (if sScrut.clamp vSc != 0#64 then bv1 else bv0))
                    (by rw [lookup_bind]; simp)
                  simp only [matchCases, Lit.normalized, evalLit, h01.1, h01.2] at hMatch
                  split at hMatch
                  · rename_i hc0
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    obtain rfl := (word_beq_same_ty hc0).symm
                    rw [clamp_clamp, clamp_zero]
                    have hF0 : ((0#64 : BitVec 64) != 0#64) = false := by decide
                    rw [hF0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hTermEq, hTyEq]
                    exact extractSpecArm_taken hEx0 hN hVal0 hBranch
                  · split at hMatch
                    · rename_i hc1
                      simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                      obtain ⟨rfl, rfl⟩ := hMatch
                      obtain rfl := (word_beq_same_ty hc1).symm
                      rw [clamp_clamp, clamp_one]
                      have hT1 : ((1#64 : BitVec 64) != 0#64) = true := by decide
                      rw [hT1]; simp only [↓reduceIte]
                      exact extractSpecArm_taken hEx1 hN hVal1 hBranch
                    · simp [Option.map] at hMatch
                · cases hSel
          · cases hSel
  · cases hSel

/-! ## Whole-program `OmniEval` simulation and `PassSound` -/

theorem find_runDecl {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem find_runDecl_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) :
    (decls.map runDecl).find? (·.name == fn) = none := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem runDecl_body (d : Decl) :
    (runDecl d).body = (convertCode [] (d.maxVar + 1) d.body).1 := rfl

theorem runDecl_params (d : Decl) : (runDecl d).params = d.params := rfl

theorem convertCode_sim {progR progO : ProgEnv}
    (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hExtN : ExtNorm progO)
    {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval progR envR jpsR h c Q) :
    ∀ (t : TyEnv) (nv B : Nat) (envO : VarEnv) (jpsO : JPEnv),
      c.maxVar < B → B ≤ nv → Agree B envR envO → TyEnvSound t envO → TyEnvBounded B t →
      EnvNorm envO → HeapNorm h → SJpsRel jpsR jpsO →
      OmniEval progO envO jpsO h (convertCode t nv c).1 Q := by
  induction hE with
  | @ret env jps h x v Q hx hwf hQ =>
    intro t nv B envO jpsO hB _ hA _ _ _ _ _
    simp only [Code.maxVar] at hB
    exact .ret (by rw [hA x hB]; exact hx) hwf hQ
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hdstB : dst < B := hB.1
    have hkB : k.maxVar < B := hB.2
    cases lit with
    | word s bv =>
      exact .letLit (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (tyEnvSound_bind dst s (s.clamp bv) hS) (tyEnvBounded_bind s hdstB hTB)
        (bind_norm hN (evalLit_norm _)) hH hJ)
    | imm _ =>
      exact .letLit (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (tyEnvSound_erase dst _ hS) (tyEnvBounded_erase dst hTB)
        (bind_norm hN (evalLit_norm _)) hH hJ)
    | unit =>
      exact .letLit (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (tyEnvSound_erase dst _ hS) (tyEnvBounded_erase dst hTB)
        (bind_norm hN (evalLit_norm _)) hH hJ)
  | @letOp env jps h dst ty op args argVals v k Q hargs hop _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsB : ∀ x ∈ args, x < B := fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1
    have hargsO : args.mapM envO.lookup? = some argVals := by rw [agree_mapM hA hargsB]; exact hargs
    have hvN : ValNorm v := evalPrimOp_norm (mapM_norm hN hargsO) hH hop
    exact .letOp hargsO hop (ih _ nv B _ jpsO hB.2.2 hnv (agree_bind dst v hA)
      (stepOpTys_sound hS hargsO hop) (stepOpTys_bounded hTB hB.1 hargsB)
      (bind_norm hN hvN) hH hJ)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hobjs hscs hal _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    obtain ⟨hm1, hsc⟩ := scalars_bound hB.1
    simp only [Nat.max_lt] at hm1
    have hobjsO : objs.mapM envO.lookup? = some objVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hm1.2]; exact hobjs
    obtain ⟨hvN, hH'⟩ := heapAlloc_norm hH (mapM_norm hN hobjsO) hal
    exact .alloc hobjsO ((agree_scalars hA hsc).trans hscs) hal
      (ih _ nv B _ jpsO hB.2 hnv (agree_bind dst v hA)
        (tyEnvSound_erase dst v hS) (tyEnvBounded_erase dst hTB) (bind_norm hN hvN) hH' hJ)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hslot hobjs hscs hre _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    obtain ⟨hm1, hsc⟩ := scalars_bound hB.1
    simp only [Nat.max_lt] at hm1
    have hobjsO : objs.mapM envO.lookup? = some objVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hm1.2]; exact hobjs
    obtain ⟨hvN, hH'⟩ := heapReuse_norm hH (mapM_norm hN hobjsO) hre
    exact .reuse (by rw [hA slot hm1.1.2]; exact hslot) hobjsO
      ((agree_scalars hA hsc).trans hscs) hre
      (ih _ nv B _ jpsO hB.2 hnv (agree_bind dst v hA)
        (tyEnvSound_erase dst v (tyEnvSound_erase_same slot hS))
        (tyEnvBounded_erase dst (tyEnvBounded_erase slot hTB))
        (bind_norm hN hvN) hH' hJ)
  | @rcInc env jps h h' src v n k Q hsrc hinc _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    exact .rcInc (by rw [hA src hB.1]; exact hsrc) hinc
      (ih t nv B envO jpsO hB.2 hnv hA hS hTB hN (heapRcInc_norm hH hinc) hJ)
  | @rcDec env jps h h' src v n k Q hsrc hdec _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    exact .rcDec (by rw [hA src hB.1]; exact hsrc) hdec
      (ih t nv B envO jpsO hB.2 hnv hA hS hTB hN (heapRcDec_norm hH hdec) hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hargs hfind hbind _ _ ihb ihk =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsO : args.mapM envO.lookup? = some argVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1]; exact hargs
    have hargN := mapM_norm hN hargsO
    have hcN : EnvNorm calleeEnv := bindParamList_norm hargN (fun _ h => absurd h List.not_mem_nil) hbind
    have hbodyO := ihb [] (d.maxVar + 1) (d.maxVar + 1) calleeEnv [] (body_lt_maxVar d) (Nat.le_refl _)
      (fun _ _ => rfl) (tyEnvSound_nil _) (tyEnvBounded_nil _) hcN hH (by simp [SJpsRel])
    have hpost := OmniEval.norm_post hExtN hbodyO hcN (by simp [JpsNorm]) hH
    simp only [convertCode]
    refine .callInternal hargsO (by rw [hDecls]; exact find_runDecl hfind)
      (by rw [runDecl_params]; exact hbind) (by rw [runDecl_body]; exact hpost) ?_
    rintro v hMid ⟨hQ, hvN, hMN⟩
    exact ihk v hMid hQ _ nv B _ jpsO hB.2.2 hnv (agree_bind dst v hA)
      (tyEnvSound_erase dst v hS) (tyEnvBounded_erase dst hTB) (bind_norm hN hvN) hMN hJ
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hargs hnone hext _ ihk =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsO : args.mapM envO.lookup? = some argVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1]; exact hargs
    have hextO : progO.extCall fn argVals h Qmid := by rw [hExtEq]; exact hext
    simp only [convertCode]
    refine .callExtern hargsO (by rw [hDecls]; exact find_runDecl_none hnone)
      (hExtN _ _ _ _ hextO (mapM_norm hN hargsO) hH) ?_
    rintro v hMid ⟨hQ, hvN, hMN⟩
    exact ihk v hMid hQ _ nv B _ jpsO hB.2.2 hnv (agree_bind dst v hA)
      (tyEnvSound_erase dst v hS) (tyEnvBounded_erase dst hTB) (bind_norm hN hvN) hMN hJ
  | @cases env jps h scrut scrutVal alts dflt env' branch Q hs hm _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    unfold Code.maxVar at hB
    simp only [Nat.max_lt] at hB
    have hsO : envO.lookup? scrut = some scrutVal := (hA scrut hB.1).trans hs
    obtain ⟨envO', t', nv', hmO, hA', hS', hTB', hnv', hbrB⟩ :=
      matchCases_select_sim hA hS hTB alts dflt nv hnv hB.2.1
        (fun c hc => by subst hc; exact hB.2.2) hm
    have hEvBr := ih t' nv' B envO' jpsO hbrB hnv' hA' hS' hTB'
      (matchCases_norm hN hH hmO) hH hJ
    simp only [convertCode]
    let alts' := (convertAltList t nv alts).1
    let nv1 := (convertAltList t nv alts).2
    let def' := (convertOpt t nv1 dflt).1
    let nv2 := (convertOpt t nv1 dflt).2
    have hBnv2 : B ≤ nv2 := Nat.le_trans hnv
      (Nat.le_trans (convertAltList_mono t nv alts) (convertOpt_mono t nv1 dflt))
    cases hTry : tryCasesSelect? t nv2 scrut alts' def' with
    | none => exact .cases hsO hmO hEvBr
    | some _ =>
      exact tryCasesSelect_sound nv2 hTry hsO hmO hS hTB hN hBnv2 hEvBr
  | @jp env jps h id params body k Q _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    let tBody := jpTys params t
    have hnv1 : B ≤ (convertCode tBody nv body).2 := Nat.le_trans hnv (convertCode_mono tBody nv body)
    simp only [convertCode]
    refine .jp (ih t (convertCode tBody nv body).2 B envO _ hB.2.2 hnv1 hA hS hTB hN hH
      ⟨?_, sjpsRel_filter id hJ⟩)
    exact ⟨rfl, rfl, hJ, t, B, nv, hnv, hB.2.1, hA, hS, hTB, hN, rfl⟩
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hargs hfind hbind _ ih =>
    intro t nv B envO jpsO hB _ hA _ _ hN hH hJ
    simp only [Code.maxVar] at hB
    have hargsB : ∀ x ∈ args, x < B := fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB
    have hargsO : args.mapM envO.lookup? = some argVals := by rw [agree_mapM hA hargsB]; exact hargs
    obtain ⟨⟨i', ps', capO, cjO, bodyO⟩, hfindO, hrel⟩ := sjpsRel_find id hJ hfind
    have hrel0 := hrel
    simp only [SJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, tC, BC, nvC, hnvC, hbodyBC, hAC, hSC, hTBC, hNC, rfl⟩ := hrel
    obtain ⟨envO', hbindO, hA'⟩ := agree_bindParamList hAC hbind
    have hFrame : Frame (params.map (·.id)) capO envO' :=
      WordPeepholeSim.frame_bindParamList hbindO
    have hS' : TyEnvSound (jpTys params tC) envO' := by
      rw [jpTys_eq]; exact tyEnvSound_foldl_erase_frame _ hSC hFrame
    have hTB' : TyEnvBounded BC (jpTys params tC) := by
      rw [jpTys_eq]; exact tyEnvBounded_foldl_erase _ hTBC
    have hN' : EnvNorm envO' := bindParamList_norm (mapM_norm hN hargsO) hNC hbindO
    exact .jmp hargsO hfindO hbindO
      (ih (jpTys params tC) nvC BC envO' _ hbodyBC hnvC hA' hS' hTB' hN' hH
        ⟨hrel0, sjpsRel_filter id hJc⟩)
  | @guardTrue env jps h cond fast ref Q hG _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hvars : ∀ x ∈ cond.readVars, x < B :=
      fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.1
    have hGO : evalGuard cond envO h = some true := (agree_evalGuard hA cond hvars).trans hG
    let tG := learnGuardTys t cond
    have hSG : TyEnvSound tG envO := learnGuardTys_sound hS hGO
    have hTBG : TyEnvBounded B tG := learnGuardTys_bounded hTB hvars
    have hEvF := ih tG nv B envO jpsO hB.2.1 hnv hA hSG hTBG hN hH hJ
    let nv1 := (convertCode tG nv fast).2
    let nv2 := (convertCode tG nv1 ref).2
    have hBnv2 : B ≤ nv2 := Nat.le_trans hnv
      (Nat.le_trans (convertCode_mono tG nv fast) (convertCode_mono tG nv1 ref))
    simp only [convertCode]
    cases hTry : tryGuardSelect? tG nv2 cond (convertCode tG nv fast).1 (convertCode tG nv1 ref).1 with
    | none => exact .guardTrue hGO hEvF
    | some _ =>
      exact tryGuardSelect_sound nv2 hTry hGO hvars hSG hTBG hN hBnv2 (by simp [hEvF])
  | @guardFalse env jps h cond fast ref Q hG _ ih =>
    intro t nv B envO jpsO hB hnv hA hS hTB hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hvars : ∀ x ∈ cond.readVars, x < B :=
      fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.1
    have hGO : evalGuard cond envO h = some false := (agree_evalGuard hA cond hvars).trans hG
    let tG := learnGuardTys t cond
    have hSG : TyEnvSound tG envO := learnGuardTys_sound hS hGO
    have hTBG : TyEnvBounded B tG := learnGuardTys_bounded hTB hvars
    let nv1 := (convertCode tG nv fast).2
    have hnv1 : B ≤ nv1 := Nat.le_trans hnv (convertCode_mono tG nv fast)
    have hEvR := ih tG nv1 B envO jpsO hB.2.2 hnv1 hA hSG hTBG hN hH hJ
    let nv2 := (convertCode tG nv1 ref).2
    have hBnv2 : B ≤ nv2 := Nat.le_trans hnv1 (convertCode_mono tG nv1 ref)
    simp only [convertCode]
    cases hTry : tryGuardSelect? tG nv2 cond (convertCode tG nv fast).1 (convertCode tG nv1 ref).1 with
    | none => exact .guardFalse hGO hEvR
    | some _ =>
      exact tryGuardSelect_sound nv2 hTry hGO hvars hSG hTBG hN hBnv2 (by simp [hEvR])

/-- **SelectConvert pass soundness** on normalized inputs (`wpAdm`), for any normalizing oracle. -/
theorem selectConvert_passSound {ext : ExtOracle} (hExt : ∀ m, ExtNorm (progOf ext m)) :
    PassSound ext wpAdm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨hN, hH⟩ _ hE
  exact convertCode_sim (progR := progOf ext m) (progO := progOf ext (runModule m))
    rfl rfl (hExt _) hE [] (d.maxVar + 1) (d.maxVar + 1) env [] (body_lt_maxVar d) (Nat.le_refl _)
    (fun _ _ => rfl) (tyEnvSound_nil _) (tyEnvBounded_nil _) hN hH (by simp [SJpsRel])

theorem selectConvert_passSound_witness :
    PassSound (fun _ _ _ _ => False) wpAdm (fun _ => True) runModule :=
  selectConvert_passSound WordPeepholePass.extNorm_false

end LeanNative.Proofs.Passes.SelectConvertProofs
