import LeanNative.Transform.SelectConvert
import LeanNative.Proofs.Passes.WordPeepholePass

/-!
# Soundness of Bounded-DAG & Multi-Arg Join Branchless `select` Conversion
(`LeanNative.Proofs.Passes.SelectConvertProofs`)

Proves `selectConvert_passSound`: `SelectConvert.runModule` (covering bounded `≤ 4`-step pure
division-free scalar DAG arms — ALU, bitwise, shift, unary, comparisons, width casts, nested
`select`s — and arbitrary-arity `.jmp id [v₁, …, vₘ]` merges with pass-through `.obj`/`.unit`/scalar
arguments) is `PassSound` on `wpAdm` (`EnvNorm env ∧ HeapNorm h`, zero extra admission clauses)
for every normalizing external oracle (`ExtNorm`).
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

theorem tyEnvBounded_mono {B1 B2 : Nat} {t : TyEnv} (hle : B1 ≤ B2) (hB : TyEnvBounded B1 t) :
    TyEnvBounded B2 t :=
  fun x s hx => Nat.lt_of_lt_of_le (hB x s hx) hle

theorem agree_mono {B1 B2 : Nat} {e1 e2 : VarEnv} (hle : B1 ≤ B2) (hA : Agree B2 e1 e2) :
    Agree B1 e1 e2 :=
  fun x hx => hA x (Nat.lt_of_lt_of_le hx hle)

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

theorem tyEnvSound_agree {B : Nat} {t : TyEnv} {e1 e2 : VarEnv}
    (hTB : TyEnvBounded B t) (hA : Agree B e1 e2) (hS : TyEnvSound t e1) :
    TyEnvSound t e2 := by
  intro x s hx
  obtain ⟨bv, hbv⟩ := hS x s hx
  exact ⟨bv, (hA x (hTB x s hx)).trans hbv⟩

theorem sty_eq_of_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem sty_eq_of_not_bne {s t : ScalarTy} (h : ¬(s != t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem optSty_eq_some_of_beq {o : Option ScalarTy} {s : ScalarTy} (h : (o == some s) = true) :
    o = some s := by
  cases o with
  | none => cases h
  | some s' => exact congrArg some (sty_eq_of_beq h)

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

theorem i1_clamp_bool (b : Bool) :
    ScalarTy.i1.clamp (if b then 1#64 else 0#64) = (if b then 1#64 else 0#64) := by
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

private theorem mapM3_inv {env : VarEnv} {a b c : VarId} {vs : List Val}
    (h : [a, b, c].mapM env.lookup? = some vs) :
    ∃ va vb vc, env.lookup? a = some va ∧ env.lookup? b = some vb ∧
      env.lookup? c = some vc ∧ vs = [va, vb, vc] := by
  cases ha : env.lookup? a with
  | none => simp [ha] at h
  | some va =>
    cases hb : env.lookup? b with
    | none => simp [ha, hb] at h
    | some vb =>
      cases hc : env.lookup? c with
      | none => simp [ha, hb, hc] at h
      | some vc => simp [ha, hb, hc] at h; exact ⟨va, vb, vc, rfl, rfl, rfl, h.symm⟩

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

private theorem unaInput_word_input {op : PrimOp} {s : ScalarTy} {va v : Val} {h : Heap}
    (hu : unaInputTy? op = some s)
    (hE : evalPrimOp op [va] h = some v) :
    ∃ b1, va = .word s b1 := by
  cases op <;> try (simp only [unaInputTy?] at hu; cases hu; done)
  · rename_i s0
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE
  · rename_i s0
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE
  · rename_i s0 _
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE
  · rename_i s0 _
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE
  · rename_i s0 _
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE
  · rename_i s0
    simp only [unaInputTy?, Option.some.injEq] at hu; subst hu
    cases va <;> simp only [evalPrimOp] at hE; all_goals (try cases hE)
    rename_i s1 b1
    by_cases hc : (s0 == s1) = true
    · have e1 := sty_eq_of_beq hc; subst e1; exact ⟨b1, rfl⟩
    · simp [hc] at hE

private theorem select_word_inputs {s : ScalarTy} {vc vt ve v : Val} {h : Heap}
    (hE : evalPrimOp (.select s) [vc, vt, ve] h = some v) :
    (∃ b1, vt = .word s b1) ∧ (∃ b2, ve = .word s b2) := by
  cases vc <;> cases vt <;> cases ve <;> simp only [evalPrimOp] at hE
  all_goals (try cases hE)
  rename_i sc bc s1 b1 s2 b2
  by_cases hc : (s == s1 && s == s2) = true
  · simp only [Bool.and_eq_true] at hc
    have e1 := sty_eq_of_beq hc.1; have e2 := sty_eq_of_beq hc.2
    subst e1; subst e2; exact ⟨⟨b1, rfl⟩, ⟨b2, rfl⟩⟩
  · simp [hc] at hE

theorem learnOpInputTys_sound {t : TyEnv} {env : VarEnv} {h : Heap} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val}
    (hS : TyEnvSound t env) (hA : args.mapM env.lookup? = some vs)
    (hE : evalPrimOp op vs h = some v) :
    TyEnvSound (learnOpInputTys t op args) env := by
  match args with
  | [] =>
    have hEq : learnOpInputTys t op [] = t := by
      unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases unaInputTy? op <;> cases op <;> rfl
    rw [hEq]; exact hS
  | [a] =>
    cases hu : unaInputTy? op with
    | some s =>
      have hEq : learnOpInputTys t op [a] = bindTy t a s := by
        unfold learnOpInputTys; cases sameWidthBinTy? op <;> simp [hu]
      rw [hEq]
      obtain ⟨va, ha, rfl⟩ := mapM1_inv hA
      obtain ⟨b1, rfl⟩ := unaInput_word_input hu hE
      exact tyEnvSound_bind_same ha hS
    | none =>
      have hEq : learnOpInputTys t op [a] = t := by
        unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases op <;> simp [hu]
      rw [hEq]; exact hS
  | [a, b] =>
    cases hsw : sameWidthBinTy? op with
    | some s =>
      have hEq : learnOpInputTys t op [a, b] = bindTy (bindTy t a s) b s := by
        unfold learnOpInputTys; simp [hsw]
      rw [hEq]
      obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2_inv hA
      obtain ⟨⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := sameWidthBin_word_inputs hsw hE
      exact tyEnvSound_bind_same hb (tyEnvSound_bind_same ha hS)
    | none =>
      have hEq : learnOpInputTys t op [a, b] = t := by
        unfold learnOpInputTys; cases unaInputTy? op <;> cases op <;> simp [hsw]
      rw [hEq]; exact hS
  | [c, xT, xE] =>
    by_cases hsel : ∃ s, op = .select s
    · rcases hsel with ⟨s, rfl⟩
      have hEq : learnOpInputTys t (.select s) [c, xT, xE] = bindTy (bindTy t xT s) xE s := rfl
      rw [hEq]
      obtain ⟨vc, vt, ve, _, ht, he, rfl⟩ := mapM3_inv hA
      obtain ⟨⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := select_word_inputs hE
      exact tyEnvSound_bind_same he (tyEnvSound_bind_same ht hS)
    · have hEq : learnOpInputTys t op [c, xT, xE] = t := by
        cases op <;> first | rfl | (exfalso; exact hsel ⟨_, rfl⟩)
      rw [hEq]; exact hS
  | x0 :: x1 :: x2 :: x3 :: rs =>
    have hEq : learnOpInputTys t op (x0 :: x1 :: x2 :: x3 :: rs) = t := by
      unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases unaInputTy? op <;> cases op <;> rfl
    rw [hEq]; exact hS

theorem learnOpInputTys_bounded {B : Nat} {t : TyEnv} {op : PrimOp} {args : List VarId}
    (hB : TyEnvBounded B t) (hargs : ∀ x ∈ args, x < B) :
    TyEnvBounded B (learnOpInputTys t op args) := by
  match args with
  | [] =>
    have hEq : learnOpInputTys t op [] = t := by
      unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases unaInputTy? op <;> cases op <;> rfl
    rw [hEq]; exact hB
  | [a] =>
    cases hu : unaInputTy? op with
    | some s =>
      have hEq : learnOpInputTys t op [a] = bindTy t a s := by
        unfold learnOpInputTys; cases sameWidthBinTy? op <;> simp [hu]
      rw [hEq]; exact tyEnvBounded_bind s (hargs a (by simp)) hB
    | none =>
      have hEq : learnOpInputTys t op [a] = t := by
        unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases op <;> simp [hu]
      rw [hEq]; exact hB
  | [a, b] =>
    cases hsw : sameWidthBinTy? op with
    | some s =>
      have hEq : learnOpInputTys t op [a, b] = bindTy (bindTy t a s) b s := by
        unfold learnOpInputTys; simp [hsw]
      rw [hEq]
      exact tyEnvBounded_bind s (hargs b (by simp)) (tyEnvBounded_bind s (hargs a (by simp)) hB)
    | none =>
      have hEq : learnOpInputTys t op [a, b] = t := by
        unfold learnOpInputTys; cases unaInputTy? op <;> cases op <;> simp [hsw]
      rw [hEq]; exact hB
  | [c, xT, xE] =>
    by_cases hsel : ∃ s, op = .select s
    · rcases hsel with ⟨s, rfl⟩
      have hEq : learnOpInputTys t (.select s) [c, xT, xE] = bindTy (bindTy t xT s) xE s := rfl
      rw [hEq]
      exact tyEnvBounded_bind s (hargs xE (by simp)) (tyEnvBounded_bind s (hargs xT (by simp)) hB)
    · have hEq : learnOpInputTys t op [c, xT, xE] = t := by
        cases op <;> first | rfl | (exfalso; exact hsel ⟨_, rfl⟩)
      rw [hEq]; exact hB
  | x0 :: x1 :: x2 :: x3 :: rs =>
    have hEq : learnOpInputTys t op (x0 :: x1 :: x2 :: x3 :: rs) = t := by
      unfold learnOpInputTys; cases sameWidthBinTy? op <;> cases unaInputTy? op <;> cases op <;> rfl
    rw [hEq]; exact hB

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

theorem extractDagArm_mono (nv0 : VarId) :
    ∀ (fuel : Nat) (t : TyEnv) (ρ : List (VarId × VarId)) (nv : VarId) (c : Code) {arm : SpecArm},
      extractDagArm? nv0 fuel t ρ nv c = some arm → nv ≤ arm.nvEnd
  | _, t, ρ, nv, .ret rawV, arm, h => by
    simp only [extractDagArm?] at h
    split at h
    · cases hl : lookupTy? t (resolveVar ρ rawV) with
      | none => simp [hl] at h
      | some s => simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h; subst h; exact Nat.le_refl _
    · cases h
  | _, t, ρ, nv, .jmp id rawArgs, arm, h => by
    simp only [extractDagArm?] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h
  | 0, _, _, _, .letLit .., _, h => by simp [extractDagArm?] at h
  | 0, _, _, _, .letOp .., _, h => by simp [extractDagArm?] at h
  | fuel + 1, t, ρ, nv, .letLit dst ty lit k, arm, h => by
    match ty, lit with
    | .scalar s, .word s' bv =>
      simp only [extractDagArm?] at h
      split at h
      · cases hsub : extractDagArm? nv0 fuel (bindTy t nv s) ((dst, nv) :: ρ) (nv + 1) k with
        | none => simp [hsub] at h
        | some sub =>
          simp only [hsub, Option.some.injEq] at h
          subst h
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv) (extractDagArm_mono nv0 fuel _ _ _ _ (arm := sub) hsub))
      · cases h
    | .obj, _ | .unit, _ | .scalar _, .imm _ | .scalar _, .unit => simp [extractDagArm?] at h
  | fuel + 1, t, ρ, nv, .letOp dst ty op rawArgs k, arm, h => by
    match ty with
    | .scalar sOut =>
      simp only [extractDagArm?] at h
      split at h
      · cases hr : extractStepRhs? t sOut op (rawArgs.map (resolveVar ρ)) with
        | none => simp [hr] at h
        | some rhs =>
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
          cases hsub : extractDagArm? nv0 fuel (bindTy t nv sOut) ((dst, nv) :: ρ) (nv + 1) k with
          | none => simp [hsub] at h
          | some sub =>
            simp only [hsub, Option.bind_some, Option.some.injEq] at h
            subst h
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv) (extractDagArm_mono nv0 fuel _ _ _ _ (arm := sub) hsub))
      · cases h
    | .obj | .unit => simp [extractDagArm?] at h
  | 0, _, _, _, .alloc .., _, h | _ + 1, _, _, _, .alloc .., _, h
  | 0, _, _, _, .reuse .., _, h | _ + 1, _, _, _, .reuse .., _, h
  | 0, _, _, _, .rcInc .., _, h | _ + 1, _, _, _, .rcInc .., _, h
  | 0, _, _, _, .rcDec .., _, h | _ + 1, _, _, _, .rcDec .., _, h
  | 0, _, _, _, .call .., _, h | _ + 1, _, _, _, .call .., _, h
  | 0, _, _, _, .cases .., _, h | _ + 1, _, _, _, .cases .., _, h
  | 0, _, _, _, .jp .., _, h | _ + 1, _, _, _, .jp .., _, h
  | 0, _, _, _, .guard .., _, h | _ + 1, _, _, _, .guard .., _, h
  | 0, _, _, _, .unreachable, _, h | _ + 1, _, _, _, .unreachable, _, h => by
    simp [extractDagArm?] at h

theorem extractSpecArm_mono {t : TyEnv} {nv0 nvStart : VarId} {c : Code} {arm : SpecArm}
    (h : extractSpecArm? t nv0 nvStart c = some arm) : nvStart ≤ arm.nvEnd :=
  extractDagArm_mono nv0 maxArmSteps t [] nvStart c h

theorem emitJmpMerge_mono (id : JoinPointId) (cVar : VarId) (tT tF : TyEnv) :
    ∀ (vsT vsF : List VarId) (nv : VarId) (acc : List VarId) {cOut : Code} {nv' : VarId},
      emitJmpMerge? id cVar tT tF nv vsT vsF acc = some (cOut, nv') → nv ≤ nv'
  | [], [], nv, _, _, _, h => by simp only [emitJmpMerge?, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact Nat.le_refl _
  | [], _ :: _, _, _, _, _, h => by simp [emitJmpMerge?] at h
  | _ :: _, [], _, _, _, _, h => by simp [emitJmpMerge?] at h
  | vT :: rsT, vF :: rsF, nv, acc, cOut, nv', h => by
    simp only [emitJmpMerge?] at h
    split at h
    · exact emitJmpMerge_mono id cVar tT tF rsT rsF nv (vT :: acc) (cOut := cOut) (nv' := nv') h
    · cases h1 : lookupTy? tT vT with
      | none => simp [h1] at h
      | some sT =>
        cases h2 : lookupTy? tF vF with
        | none => simp [h1, h2] at h
        | some sF =>
          simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
          split at h
          · cases h3 : emitJmpMerge? id cVar tT tF (nv + 1) rsT rsF (nv :: acc) with
            | none => simp [h3] at h
            | some p =>
              simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]
              exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv)
                (emitJmpMerge_mono id cVar tT tF rsT rsF (nv + 1) (nv :: acc) (cOut := p.1) (nv' := p.2) h3))
          · cases h

theorem emitArmMerge_mono {cVar nv : VarId} {armT armF : SpecArm} {cOut : Code} {nv' : VarId}
    (h : emitArmMerge? cVar nv armT armF = some (cOut, nv')) : nv ≤ nv' := by
  unfold emitArmMerge? at h
  cases hoT : armT.out <;> cases hoF : armF.out <;> rw [hoT, hoF] at h
  · rename_i sT vT sF vF
    dsimp only at h
    by_cases hs : (sT == sF) = true
    · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Nat.le_succ nv
    · simp [hs] at h
  · cases h
  · cases h
  · rename_i idT vsT idF vsF
    dsimp only at h
    by_cases hid : (idT == idF && vsT.length == vsF.length) = true
    · simp only [hid, ↓reduceIte] at h
      exact emitJmpMerge_mono _ _ _ _ _ _ nv [] h
    · simp [hid] at h

theorem condOutVar_mono (mc : MatCond) (nv : VarId) : nv ≤ (condOutVar mc nv).2 := by
  cases mc <;> simp only [condOutVar] <;>
    first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)

theorem tryGuardSelect_mono (tG : TyEnv) (nv : VarId) (cond : GuardCond) (f' r' : Code)
    {cOut : Code} {nv' : VarId} (h : tryGuardSelect? tG nv cond f' r' = some (cOut, nv')) :
    nv ≤ nv' := by
  unfold tryGuardSelect? at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : materializeGuardCond? tG cond with
  | none => simp [h1] at h
  | some mc =>
    simp only [h1, Option.bind_some] at h
    cases h2 : extractSpecArm? tG nv nv f' with
    | none => simp [h2] at h
    | some armT =>
      simp only [h2, Option.bind_some] at h
      cases h3 : extractSpecArm? tG nv armT.nvEnd r' with
      | none => simp [h3] at h
      | some armF =>
        simp only [h3, Option.bind_some] at h
        cases h4 : emitArmMerge? (condOutVar mc armF.nvEnd).1 (condOutVar mc armF.nvEnd).2 armT armF with
        | none => simp [h4] at h
        | some mp =>
          simp only [h4, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact Nat.le_trans (extractSpecArm_mono h2)
            (Nat.le_trans (extractSpecArm_mono h3)
              (Nat.le_trans (condOutVar_mono mc armF.nvEnd) (emitArmMerge_mono h4)))

theorem tryCasesSelect_mono (t : TyEnv) (nv : VarId) (scrut : VarId)
    (alts' : List (Alt Code)) (def' : Option Code) {cOut : Code} {nv' : VarId}
    (h : tryCasesSelect? t nv scrut alts' def' = some (cOut, nv')) :
    nv ≤ nv' := by
  unfold tryCasesSelect? at h
  split at h
  · rename_i sc litBv armM armD
    simp only [Option.bind_eq_bind] at h
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at h
    | some sScrut =>
      simp only [hs, Option.bind_some] at h
      split at h
      · cases h
      · cases h1 : extractSpecArm? t nv nv armM with
        | none => simp [h1] at h
        | some aM =>
          simp only [h1, Option.bind_some] at h
          cases h2 : extractSpecArm? t nv aM.nvEnd armD with
          | none => simp [h2] at h
          | some aD =>
            simp only [h2, Option.bind_some] at h
            cases h3 : emitArmMerge? (aD.nvEnd + 1) (aD.nvEnd + 2) aM aD with
            | none => simp [h3] at h
            | some mp =>
              simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]
              exact Nat.le_trans (extractSpecArm_mono h1)
                (Nat.le_trans (extractSpecArm_mono h2)
                  (Nat.le_trans (Nat.le_add_right aD.nvEnd 2) (emitArmMerge_mono h3)))
  · rename_i sc1 b1 arm1 sc2 b2 arm2
    simp only [Option.bind_eq_bind] at h
    cases hs : lookupTy? t scrut with
    | none => simp [hs] at h
    | some sScrut =>
      simp only [hs, Option.bind_some] at h
      split at h
      · cases h
      · split at h
        · cases h1 : extractSpecArm? t nv nv arm1 with
          | none => simp [h1] at h
          | some a1 =>
            simp only [h1, Option.bind_some] at h
            cases h2 : extractSpecArm? t nv a1.nvEnd arm2 with
            | none => simp [h2] at h
            | some a0 =>
              simp only [h2, Option.bind_some] at h
              cases h3 : emitArmMerge? scrut a0.nvEnd a1 a0 with
              | none => simp [h3] at h
              | some mp =>
                simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.2]
                exact Nat.le_trans (extractSpecArm_mono h1)
                  (Nat.le_trans (extractSpecArm_mono h2) (emitArmMerge_mono h3))
        · split at h
          · cases h1 : extractSpecArm? t nv nv arm2 with
            | none => simp [h1] at h
            | some a1 =>
              simp only [h1, Option.bind_some] at h
              cases h2 : extractSpecArm? t nv a1.nvEnd arm1 with
              | none => simp [h2] at h
              | some a0 =>
                simp only [h2, Option.bind_some] at h
                cases h3 : emitArmMerge? scrut a0.nvEnd a1 a0 with
                | none => simp [h3] at h
                | some mp =>
                  simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.2]
                  exact Nat.le_trans (extractSpecArm_mono h1)
                    (Nat.le_trans (extractSpecArm_mono h2) (emitArmMerge_mono h3))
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

/-! ## Speculative DAG step semantics, intra-arm fresh renaming `ρ`, and multi-arg `.jmp` merge -/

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

def evalTotalCmp (op : TotalCmpOp) (s : ScalarTy) (a b : BitVec 64) : BitVec 64 :=
  let c : Bool :=
    match op with
    | .eq  => s.clamp a == s.clamp b
    | .ne  => s.clamp a != s.clamp b
    | .ult => (s.clamp a).ult (s.clamp b)
    | .ule => (s.clamp a).ule (s.clamp b)
    | .slt => (s.signExtendTo64 a).slt (s.signExtendTo64 b)
    | .sle => (s.signExtendTo64 a).sle (s.signExtendTo64 b)
  if c then 1#64 else 0#64

def evalTotalCast (op : TotalCastOp) (sIn sOut : ScalarTy) (a : BitVec 64) : BitVec 64 :=
  match op with
  | .zext  => sOut.clamp (sIn.clamp a)
  | .sext  => sOut.clamp (sIn.signExtendTo64 a)
  | .trunc => sOut.clamp a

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

theorem evalTotalCmp_prim (op : TotalCmpOp) (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (op.toPrim s) [.word s a, .word s b] h = some (.word .i1 (evalTotalCmp op s a b)) := by
  cases op <;> simp [TotalCmpOp.toPrim, evalPrimOp, evalTotalCmp]

theorem evalTotalCmp_clamp (op : TotalCmpOp) (s : ScalarTy) (a b : BitVec 64) :
    ScalarTy.i1.clamp (evalTotalCmp op s a b) = evalTotalCmp op s a b := by
  unfold evalTotalCmp; exact i1_clamp_bool _

theorem evalTotalCast_prim (op : TotalCastOp) (sIn sOut : ScalarTy) (a : BitVec 64) (h : Heap)
    (hw : op.validWidths sIn sOut = true) :
    evalPrimOp (op.toPrim sIn sOut) [.word sIn a] h = some (.word sOut (evalTotalCast op sIn sOut a)) := by
  cases op <;> simp only [TotalCastOp.validWidths, decide_eq_true_eq] at hw <;>
    simp [TotalCastOp.toPrim, evalPrimOp, evalTotalCast, hw]

theorem evalTotalCast_clamp (op : TotalCastOp) (sIn sOut : ScalarTy) (a : BitVec 64) :
    sOut.clamp (evalTotalCast op sIn sOut a) = evalTotalCast op sIn sOut a := by
  cases op <;> simp [evalTotalCast, clamp_clamp]

theorem matchTotalBin_inv {op : PrimOp} {bop : TotalBinOp} {sb : ScalarTy}
    (h : matchTotalBin? op = some (bop, sb)) : op = bop.toPrim sb := by
  cases op <;> simp only [matchTotalBin?] at h <;> cases h <;> rfl

theorem matchTotalCmp_inv {op : PrimOp} {cop : TotalCmpOp} {sc : ScalarTy}
    (h : matchTotalCmp? op = some (cop, sc)) : op = cop.toPrim sc := by
  cases op <;> simp only [matchTotalCmp?] at h <;> cases h <;> rfl

theorem matchTotalCast_inv {op : PrimOp} {kop : TotalCastOp} {s1 s2 : ScalarTy}
    (h : matchTotalCast? op = some (kop, s1, s2)) : op = kop.toPrim s1 s2 := by
  cases op <;> simp only [matchTotalCast?] at h <;> cases h <;> rfl

def evalSpecRhs (env : VarEnv) (sOut : ScalarTy) : SpecRhs → Option (BitVec 64)
  | .lit bv => some (sOut.clamp bv)
  | .bin bop a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb =>
      if sOut == s1 && sOut == s2 then some (evalTotalBin bop sOut va vb) else none
    | _, _ => none
  | .una uop a => do
    match ← env.lookup? a with
    | .word s1 va =>
      if sOut == s1 then some (evalTotalUna uop sOut va) else none
    | _ => none
  | .cmp cop sIn a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb =>
      if sOut == .i1 && sIn == s1 && sIn == s2 then some (evalTotalCmp cop sIn va vb) else none
    | _, _ => none
  | .cast kop sIn a => do
    match ← env.lookup? a with
    | .word s1 va =>
      if sIn == s1 && kop.validWidths sIn sOut then some (evalTotalCast kop sIn sOut va) else none
    | _ => none
  | .sel sCond c t e => do
    match ← env.lookup? c, ← env.lookup? t, ← env.lookup? e with
    | .word sc vc, .word st vt, .word se ve =>
      if sCond == sc && sOut == st && sOut == se then
        some (if sc.clamp vc != 0#64 then sOut.clamp vt else sOut.clamp ve)
      else none
    | _, _, _ => none

def evalSpecStep (env : VarEnv) (st : SpecStep) : Option VarEnv := do
  let bv ← evalSpecRhs env st.ty st.rhs
  some (env.bind st.dst (.word st.ty bv))

def evalSpecSteps (env : VarEnv) : List SpecStep → Option VarEnv
  | [] => some env
  | st :: rs => (evalSpecStep env st).bind (fun env' => evalSpecSteps env' rs)

def SpecRhsValid (t : TyEnv) (sOut : ScalarTy) : SpecRhs → Prop
  | .lit bv => sOut.clamp bv = bv
  | .bin _ a b => lookupTy? t a = some sOut ∧ lookupTy? t b = some sOut
  | .una _ a => lookupTy? t a = some sOut
  | .cmp _ sIn a b => sOut = .i1 ∧ lookupTy? t a = some sIn ∧ lookupTy? t b = some sIn
  | .cast kop sIn a => kop.validWidths sIn sOut = true ∧ lookupTy? t a = some sIn
  | .sel sCond c xT xE =>
    lookupTy? t c = some sCond ∧ lookupTy? t xT = some sOut ∧ lookupTy? t xE = some sOut

theorem extractStepRhs_valid {t : TyEnv} {sOut : ScalarTy} {op : PrimOp} {args : List VarId} {rhs : SpecRhs}
    (hEx : extractStepRhs? t sOut op args = some rhs) :
    SpecRhsValid t sOut rhs ∧
    match rhs with
    | .lit _ => False
    | .bin bop a b => op = bop.toPrim sOut ∧ args = [a, b]
    | .una uop a => op = uop.toPrim sOut ∧ args = [a]
    | .cmp cop sIn a b => op = cop.toPrim sIn ∧ args = [a, b]
    | .cast kop sIn a => op = kop.toPrim sIn sOut ∧ args = [a]
    | .sel _ c xT xE => op = .select sOut ∧ args = [c, xT, xE] := by
  unfold extractStepRhs? at hEx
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
        exact ⟨⟨optSty_eq_some_of_beq hc.1.2, optSty_eq_some_of_beq hc.2⟩, matchTotalBin_inv hmb, rfl⟩
      · cases hEx
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp only [hmb] at hEx
      have hmc : matchTotalCmp? op = none := by cases op <;> simp [matchTotalBin?, matchTotalCmp?] at hmb ⊢
      have hmk : matchTotalCast? op = none := by cases op <;> simp [matchTotalBin?, matchTotalCast?] at hmb ⊢
      cases op <;> simp [matchTotalBin?] at hmb <;> simp [hmc, hmk] at hEx
  | none =>
    simp only [hmb] at hEx
    cases hmc : matchTotalCmp? op with
    | some cp =>
      obtain ⟨cop, sc⟩ := cp
      match args with
      | [a, b] =>
        simp only [hmc] at hEx
        split at hEx
        · rename_i hc
          obtain rfl := Option.some.inj hEx
          simp only [Bool.and_eq_true] at hc
          exact ⟨⟨sty_eq_of_beq hc.1.1, optSty_eq_some_of_beq hc.1.2, optSty_eq_some_of_beq hc.2⟩,
            matchTotalCmp_inv hmc, rfl⟩
        · cases hEx
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp only [hmc] at hEx
        have hmk : matchTotalCast? op = none := by cases op <;> simp [matchTotalCmp?, matchTotalCast?] at hmc ⊢
        cases op <;> simp [matchTotalCmp?] at hmc <;> simp [hmk] at hEx
    | none =>
      simp only [hmc] at hEx
      cases hmk : matchTotalCast? op with
      | some kp =>
        obtain ⟨kop, s1, s2⟩ := kp
        match args with
        | [a] =>
          simp only [hmk] at hEx
          split at hEx
          · rename_i hc
            obtain rfl := Option.some.inj hEx
            simp only [Bool.and_eq_true] at hc
            have es := sty_eq_of_beq hc.1.1; subst es
            exact ⟨⟨hc.1.2, optSty_eq_some_of_beq hc.2⟩, matchTotalCast_inv hmk, rfl⟩
          · cases hEx
        | [] | _ :: _ :: _ =>
          simp only [hmk] at hEx
          cases op <;> simp [matchTotalCast?] at hmk <;> simp at hEx
      | none =>
        simp only [hmk] at hEx
        cases op <;> try (cases args <;> simp at hEx; done)
        · -- copy
          match args with
          | [a] =>
            dsimp only at hEx
            split at hEx
            · rename_i hc; obtain rfl := Option.some.inj hEx
              exact ⟨optSty_eq_some_of_beq hc, rfl, rfl⟩
            · cases hEx
          | [] | _ :: _ :: _ => simp at hEx
        · -- not
          rename_i su
          match args with
          | [a] =>
            dsimp only at hEx
            split at hEx
            · rename_i hc; obtain rfl := Option.some.inj hEx
              simp only [Bool.and_eq_true] at hc
              have es := sty_eq_of_beq hc.1; subst es
              exact ⟨optSty_eq_some_of_beq hc.2, rfl, rfl⟩
            · cases hEx
          | [] | _ :: _ :: _ => simp at hEx
        · -- neg
          rename_i su
          match args with
          | [a] =>
            dsimp only at hEx
            split at hEx
            · rename_i hc; obtain rfl := Option.some.inj hEx
              simp only [Bool.and_eq_true] at hc
              have es := sty_eq_of_beq hc.1; subst es
              exact ⟨optSty_eq_some_of_beq hc.2, rfl, rfl⟩
            · cases hEx
          | [] | _ :: _ :: _ => simp at hEx
        · -- select
          rename_i ss
          match args with
          | [c, xT, xE] =>
            dsimp only at hEx
            cases hlc : lookupTy? t c with
            | none => simp [hlc] at hEx
            | some sc =>
              simp only [hlc] at hEx
              split at hEx
              · rename_i hc; obtain rfl := Option.some.inj hEx
                simp only [Bool.and_eq_true] at hc
                have es := sty_eq_of_beq hc.1.1; subst es
                exact ⟨⟨hlc, optSty_eq_some_of_beq hc.1.2, optSty_eq_some_of_beq hc.2⟩, rfl, rfl⟩
              · cases hEx
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hEx
        all_goals (match args with | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp at hEx)

theorem emitSpecStep_total {prog : ProgEnv} {t : TyEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {nv : VarId} {sOut : ScalarTy} {rhs : SpecRhs}
    (hV : SpecRhsValid t sOut rhs)
    (hS : TyEnvSound t env)
    (hN : EnvNorm env) :
    ∃ bv,
      evalSpecRhs env sOut rhs = some bv ∧
      sOut.clamp bv = bv ∧
      ∀ k Q, OmniEval prog (env.bind nv (.word sOut bv)) jps h k Q →
        OmniEval prog env jps h (emitSpecStep ⟨nv, sOut, rhs⟩ k) Q := by
  cases rhs with
  | lit bv0 =>
    refine ⟨sOut.clamp bv0, rfl, clamp_clamp _ _, fun _ _ hk => ?_⟩
    dsimp only [emitSpecStep]
    have heq : evalLit (.word sOut (sOut.clamp bv0)) = .word sOut (sOut.clamp bv0) := by
      simp [evalLit, clamp_clamp]
    rw [← heq] at hk
    exact .letLit hk
  | bin bop a b =>
    obtain ⟨bvA, ha⟩ := hS a sOut hV.1
    obtain ⟨bvB, hb⟩ := hS b sOut hV.2
    refine ⟨evalTotalBin bop sOut bvA bvB, ?_, evalTotalBin_clamp _ _ _ _, fun _ _ hk => ?_⟩
    · simp [evalSpecRhs, ha, hb]
    · exact .letOp (by simp [ha, hb]) (evalTotalBin_prim bop sOut bvA bvB h) hk
  | una uop a =>
    obtain ⟨bvA, ha⟩ := hS a sOut hV
    have hna : sOut.clamp bvA = bvA := lookup_norm hN ha
    refine ⟨evalTotalUna uop sOut bvA, ?_, evalTotalUna_clamp _ _ _, fun _ _ hk => ?_⟩
    · simp [evalSpecRhs, ha]
    · exact .letOp (by simp [ha]) (evalTotalUna_prim uop sOut bvA h hna) hk
  | cmp cop sIn a b =>
    obtain ⟨rfl, haT, hbT⟩ := hV
    obtain ⟨bvA, ha⟩ := hS a sIn haT
    obtain ⟨bvB, hb⟩ := hS b sIn hbT
    refine ⟨evalTotalCmp cop sIn bvA bvB, ?_, evalTotalCmp_clamp _ _ _ _, fun _ _ hk => ?_⟩
    · simp [evalSpecRhs, ha, hb]
    · exact .letOp (by simp [ha, hb]) (evalTotalCmp_prim cop sIn bvA bvB h) hk
  | cast kop sIn a =>
    obtain ⟨hw, haT⟩ := hV
    obtain ⟨bvA, ha⟩ := hS a sIn haT
    refine ⟨evalTotalCast kop sIn sOut bvA, ?_, evalTotalCast_clamp _ _ _ _, fun _ _ hk => ?_⟩
    · simp [evalSpecRhs, ha, hw]
    · exact .letOp (by simp [ha]) (evalTotalCast_prim kop sIn sOut bvA h hw) hk
  | sel sCond c xT xE =>
    obtain ⟨hcT, htT, heT⟩ := hV
    obtain ⟨bvC, hc⟩ := hS c sCond hcT
    obtain ⟨bvT, ht⟩ := hS xT sOut htT
    obtain ⟨bvE, he⟩ := hS xE sOut heT
    let bv := if sCond.clamp bvC != 0#64 then sOut.clamp bvT else sOut.clamp bvE
    have hcl : sOut.clamp bv = bv := by dsimp only [bv]; split <;> simp [clamp_clamp]
    refine ⟨bv, ?_, hcl, fun _ _ hk => ?_⟩
    · simp [evalSpecRhs, Option.bind_eq_bind, hc, ht, he, bv]
    · exact .letOp (argVals := [.word sCond bvC, .word sOut bvT, .word sOut bvE])
        (v := .word sOut bv) (by simp [hc, ht, he])
        (by simp only [evalPrimOp, sty_beq_self, Bool.and_self, ↓reduceIte]; rfl) hk

theorem extractDagArm_total {prog : ProgEnv} {jps : JPEnv} {h : Heap} (nv0 : VarId) :
    ∀ (fuel : Nat) (t : TyEnv) (ρ : List (VarId × VarId)) (nv : VarId) (c : Code)
      (env : VarEnv) {arm : SpecArm},
      extractDagArm? nv0 fuel t ρ nv c = some arm →
      TyEnvSound t env →
      TyEnvBounded nv t →
      EnvNorm env →
      ∃ envEnd,
        evalSpecSteps env arm.steps = some envEnd ∧
        nv ≤ arm.nvEnd ∧
        Agree nv env envEnd ∧
        TyEnvSound arm.tenvEnd envEnd ∧
        TyEnvBounded arm.nvEnd arm.tenvEnd ∧
        EnvNorm envEnd ∧
        (match arm.out with
         | .ret s v => lookupTy? arm.tenvEnd v = some s ∧ v < arm.nvEnd
         | .jmp _ vs => !vs.isEmpty = true) ∧
        ∀ k Q, OmniEval prog envEnd jps h k Q →
          OmniEval prog env jps h (wrapSpecSteps arm.steps k) Q
  | _, t, ρ, nv, .ret rawV, env, arm, hEx, hS, hTB, hN => by
    simp only [extractDagArm?] at hEx
    split at hEx
    · cases hl : lookupTy? t (resolveVar ρ rawV) with
      | none => simp [hl] at hEx
      | some s =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
        subst hEx
        exact ⟨env, rfl, Nat.le_refl _, fun _ _ => rfl, hS, hTB, hN,
          ⟨hl, hTB _ s hl⟩, fun _ _ hk => hk⟩
    · cases hEx
  | _, t, ρ, nv, .jmp id rawArgs, env, arm, hEx, hS, hTB, hN => by
    simp only [extractDagArm?] at hEx
    split at hEx
    · rename_i hne
      cases hEx
      simp only [Bool.and_eq_true] at hne
      have hne' : !(List.map (resolveVar ρ) rawArgs).isEmpty = true := by
        cases rawArgs <;> simp at hne ⊢
      exact ⟨env, rfl, Nat.le_refl _, fun _ _ => rfl, hS, hTB, hN, hne', fun _ _ hk => hk⟩
    · cases hEx
  | 0, _, _, _, .letLit .., _, _, hEx, _, _, _ => by simp [extractDagArm?] at hEx
  | 0, _, _, _, .letOp .., _, _, hEx, _, _, _ => by simp [extractDagArm?] at hEx
  | fuel + 1, t, ρ, nv, .letLit dst ty lit k, env, arm, hEx, hS, hTB, hN => by
    match ty, lit with
    | .scalar s, .word s' bv0 =>
      simp only [extractDagArm?] at hEx
      split at hEx
      · cases hsub : extractDagArm? nv0 fuel (bindTy t nv s) ((dst, nv) :: ρ) (nv + 1) k with
        | none => simp [hsub] at hEx
        | some sub =>
          simp only [hsub, Option.some.injEq] at hEx
          subst hEx
          obtain ⟨bv, hRhs, hCl, hStep⟩ :=
            emitSpecStep_total (prog := prog) (jps := jps) (h := h) (nv := nv)
              (rhs := .lit (s.clamp bv0)) (clamp_clamp s bv0) hS hN
          let envMid := env.bind nv (.word s bv)
          have hS' : TyEnvSound (bindTy t nv s) envMid := tyEnvSound_bind nv s bv hS
          have hTB' : TyEnvBounded (nv + 1) (bindTy t nv s) :=
            tyEnvBounded_bind s (Nat.lt_succ_self nv) (tyEnvBounded_mono (Nat.le_succ nv) hTB)
          have hN' : EnvNorm envMid := bind_norm hN hCl
          obtain ⟨envEnd, hSteps, hMono, hAgrMid, hSEnd, hTBEnd, hNEnd, hOut, hWrapSub⟩ :=
            extractDagArm_total nv0 fuel (bindTy t nv s) ((dst, nv) :: ρ) (nv + 1) k envMid hsub hS' hTB' hN'
          have hAgr1 : Agree nv env envMid := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
          have hAgr : Agree nv env envEnd := fun x hx =>
            (hAgrMid x (Nat.lt_succ_of_lt hx)).trans (hAgr1 x hx)
          refine ⟨envEnd, ?_, Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv) hMono),
            hAgr, hSEnd, hTBEnd, hNEnd, hOut, fun k0 Q0 hk0 => hStep _ _ (hWrapSub k0 Q0 hk0)⟩
          simp [evalSpecSteps, evalSpecStep, hRhs, hSteps, envMid]
      · cases hEx
    | .obj, _ | .unit, _ | .scalar _, .imm _ | .scalar _, .unit => cases hEx
  | fuel + 1, t, ρ, nv, .letOp dst ty op rawArgs k, env, arm, hEx, hS, hTB, hN => by
    match ty with
    | .scalar sOut =>
      simp only [extractDagArm?] at hEx
      split at hEx
      · cases hr : extractStepRhs? t sOut op (rawArgs.map (resolveVar ρ)) with
        | none => simp [hr] at hEx
        | some rhs =>
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at hEx
          cases hsub : extractDagArm? nv0 fuel (bindTy t nv sOut) ((dst, nv) :: ρ) (nv + 1) k with
          | none => simp [hsub] at hEx
          | some sub =>
            simp only [hsub, Option.bind_some, Option.some.injEq] at hEx
            subst hEx
            have hV := (extractStepRhs_valid hr).1
            obtain ⟨bv, hRhs, hCl, hStep⟩ :=
              emitSpecStep_total (prog := prog) (jps := jps) (h := h) (nv := nv) hV hS hN
            let envMid := env.bind nv (.word sOut bv)
            have hS' : TyEnvSound (bindTy t nv sOut) envMid := tyEnvSound_bind nv sOut bv hS
            have hTB' : TyEnvBounded (nv + 1) (bindTy t nv sOut) :=
              tyEnvBounded_bind sOut (Nat.lt_succ_self nv) (tyEnvBounded_mono (Nat.le_succ nv) hTB)
            have hN' : EnvNorm envMid := bind_norm hN hCl
            obtain ⟨envEnd, hSteps, hMono, hAgrMid, hSEnd, hTBEnd, hNEnd, hOut, hWrapSub⟩ :=
              extractDagArm_total nv0 fuel (bindTy t nv sOut) ((dst, nv) :: ρ) (nv + 1) k envMid hsub hS' hTB' hN'
            have hAgr1 : Agree nv env envMid := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
            have hAgr : Agree nv env envEnd := fun x hx =>
              (hAgrMid x (Nat.lt_succ_of_lt hx)).trans (hAgr1 x hx)
            refine ⟨envEnd, ?_, Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nv) hMono),
              hAgr, hSEnd, hTBEnd, hNEnd, hOut, fun k0 Q0 hk0 => hStep _ _ (hWrapSub k0 Q0 hk0)⟩
            simp [evalSpecSteps, evalSpecStep, hRhs, hSteps, envMid]
      · cases hEx
    | .obj | .unit => simp [extractDagArm?] at hEx
  | 0, _, _, _, .alloc .., _, _, h, _, _, _ | _ + 1, _, _, _, .alloc .., _, _, h, _, _, _
  | 0, _, _, _, .reuse .., _, _, h, _, _, _ | _ + 1, _, _, _, .reuse .., _, _, h, _, _, _
  | 0, _, _, _, .rcInc .., _, _, h, _, _, _ | _ + 1, _, _, _, .rcInc .., _, _, h, _, _, _
  | 0, _, _, _, .rcDec .., _, _, h, _, _, _ | _ + 1, _, _, _, .rcDec .., _, _, h, _, _, _
  | 0, _, _, _, .call .., _, _, h, _, _, _ | _ + 1, _, _, _, .call .., _, _, h, _, _, _
  | 0, _, _, _, .cases .., _, _, h, _, _, _ | _ + 1, _, _, _, .cases .., _, _, h, _, _, _
  | 0, _, _, _, .jp .., _, _, h, _, _, _ | _ + 1, _, _, _, .jp .., _, _, h, _, _, _
  | 0, _, _, _, .guard .., _, _, h, _, _, _ | _ + 1, _, _, _, .guard .., _, _, h, _, _, _
  | 0, _, _, _, .unreachable, _, _, h, _, _, _ | _ + 1, _, _, _, .unreachable, _, _, h, _, _, _ => by
    simp [extractDagArm?] at h

/-! ### Taken-arm equivalence (`RhoSound` & `ArmOutStep`) -/

def RhoSound (B : Nat) (ρ : List (VarId × VarId)) (envArm envSpec : VarEnv) : Prop :=
  ∀ x, x < B → envSpec.lookup? (resolveVar ρ x) = envArm.lookup? x

def RhoBounded (B nv : Nat) (ρ : List (VarId × VarId)) : Prop :=
  ∀ x, x < B → resolveVar ρ x < nv

theorem resolveVar_nil (x : VarId) : resolveVar [] x = x := rfl

theorem resolveVar_cons (d nv x : VarId) (ρ : List (VarId × VarId)) :
    resolveVar ((d, nv) :: ρ) x = if x = d then nv else resolveVar ρ x := by
  unfold resolveVar
  by_cases h : x = d
  · subst h; simp
  · have hne : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [hne, h]

theorem rhoSound_step {B nv : Nat} {ρ : List (VarId × VarId)} {envArm envSpec : VarEnv}
    {d : VarId} (v : Val)
    (hRS : RhoSound B ρ envArm envSpec)
    (hRB : RhoBounded B nv ρ) :
    RhoSound B ((d, nv) :: ρ) (envArm.bind d v) (envSpec.bind nv v) := by
  intro x hx
  rw [resolveVar_cons]
  by_cases h : x = d
  · subst h; simp only [↓reduceIte]; rw [lookup_bind, lookup_bind]; simp
  · simp only [h, ↓reduceIte]
    have hlt : resolveVar ρ x < nv := hRB x hx
    have hne : resolveVar ρ x ≠ nv := Nat.ne_of_lt hlt
    rw [lookup_bind, lookup_bind]; simp only [hne, h, ↓reduceIte]
    exact hRS x hx

theorem rhoBounded_step {B nv : Nat} {ρ : List (VarId × VarId)} (d : VarId)
    (hRB : RhoBounded B nv ρ) :
    RhoBounded B (nv + 1) ((d, nv) :: ρ) := by
  intro x hx
  rw [resolveVar_cons]
  split
  · exact Nat.lt_succ_self nv
  · exact Nat.lt_succ_of_lt (hRB x hx)

theorem mapM_resolveVar {B : Nat} {ρ : List (VarId × VarId)} {envArm envSpec : VarEnv}
    (hRS : RhoSound B ρ envArm envSpec) :
    ∀ (xs : List VarId), (∀ x ∈ xs, x < B) →
      (xs.map (resolveVar ρ)).mapM envSpec.lookup? = xs.mapM envArm.lookup?
  | [], _ => rfl
  | x :: rs, hB => by
    simp only [List.map_cons, List.mapM_cons, hRS x (hB x (by simp))]
    rw [mapM_resolveVar hRS rs (fun y hy => hB y (List.mem_cons_of_mem _ hy))]

theorem evalSpecRhs_clamp {env : VarEnv} {sOut : ScalarTy} {rhs : SpecRhs} {bv : BitVec 64}
    (hRhs : evalSpecRhs env sOut rhs = some bv) : sOut.clamp bv = bv := by
  cases rhs with
  | lit bv0 =>
    simp only [evalSpecRhs, Option.some.injEq] at hRhs
    rw [← hRhs]; exact clamp_clamp _ _
  | bin bop a b =>
    simp only [evalSpecRhs, Option.bind_eq_bind] at hRhs
    cases ha : env.lookup? a with
    | none => simp [ha] at hRhs
    | some va =>
      cases hb : env.lookup? b with
      | none => simp [ha, hb] at hRhs
      | some vb =>
        cases va <;> cases vb <;> simp only [ha, hb, Option.bind_some] at hRhs
        all_goals (try cases hRhs)
        split at hRhs
        · simp only [Option.some.injEq] at hRhs; rw [← hRhs]; exact evalTotalBin_clamp _ _ _ _
        · cases hRhs
  | una uop a =>
    simp only [evalSpecRhs, Option.bind_eq_bind] at hRhs
    cases ha : env.lookup? a with
    | none => simp [ha] at hRhs
    | some va =>
      cases va <;> simp only [ha, Option.bind_some] at hRhs
      all_goals (try cases hRhs)
      split at hRhs
      · simp only [Option.some.injEq] at hRhs; rw [← hRhs]; exact evalTotalUna_clamp _ _ _
      · cases hRhs
  | cmp cop sIn a b =>
    simp only [evalSpecRhs, Option.bind_eq_bind] at hRhs
    cases ha : env.lookup? a with
    | none => simp [ha] at hRhs
    | some va =>
      cases hb : env.lookup? b with
      | none => simp [ha, hb] at hRhs
      | some vb =>
        cases va <;> cases vb <;> simp only [ha, hb, Option.bind_some] at hRhs
        all_goals (try cases hRhs)
        split at hRhs
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have es := sty_eq_of_beq hc.1.1; subst es
          simp only [Option.some.injEq] at hRhs; rw [← hRhs]; exact evalTotalCmp_clamp _ _ _ _
        · cases hRhs
  | cast kop sIn a =>
    simp only [evalSpecRhs, Option.bind_eq_bind] at hRhs
    cases ha : env.lookup? a with
    | none => simp [ha] at hRhs
    | some va =>
      cases va <;> simp only [ha, Option.bind_some] at hRhs
      all_goals (try cases hRhs)
      split at hRhs
      · simp only [Option.some.injEq] at hRhs; rw [← hRhs]; exact evalTotalCast_clamp _ _ _ _
      · cases hRhs
  | sel sCond c xT xE =>
    simp only [evalSpecRhs, Option.bind_eq_bind] at hRhs
    cases hc : env.lookup? c with
    | none => simp [hc] at hRhs
    | some vc =>
      cases ht : env.lookup? xT with
      | none => simp [hc, ht] at hRhs
      | some vt =>
        cases he : env.lookup? xE with
        | none => simp [hc, ht, he] at hRhs
        | some ve =>
          cases vc <;> cases vt <;> cases ve <;> simp only [hc, ht, he, Option.bind_some] at hRhs
          all_goals (try cases hRhs)
          split at hRhs
          · simp only [Option.some.injEq] at hRhs; rw [← hRhs]; split <;> simp [clamp_clamp]
          · cases hRhs

theorem evalSpecRhs_eq_prim {t : TyEnv} {env : VarEnv} {h : Heap} {sOut : ScalarTy}
    {op : PrimOp} {args : List VarId} {rhs : SpecRhs} {argVals : List Val} {vArm : Val} {bv : BitVec 64}
    (hEx : extractStepRhs? t sOut op args = some rhs)
    (hN : EnvNorm env)
    (hArgs : args.mapM env.lookup? = some argVals)
    (hPrim : evalPrimOp op argVals h = some vArm)
    (hRhs : evalSpecRhs env sOut rhs = some bv) :
    vArm = .word sOut bv := by
  obtain ⟨hV, hShape⟩ := extractStepRhs_valid hEx
  cases rhs with
  | lit _ => exact False.elim hShape
  | bin bop a b =>
    obtain ⟨rfl, rfl⟩ := hShape
    obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2_inv hArgs
    cases va <;> cases vb <;> simp only [evalSpecRhs, ha, hb, Option.bind_eq_bind, Option.bind_some] at hRhs
    all_goals (try cases hRhs)
    rename_i s1 b1 s2 b2
    by_cases hc : (sOut == s1 && sOut == s2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hRhs
      simp only [Bool.and_eq_true] at hc
      have e1 := sty_eq_of_beq hc.1; have e2 := sty_eq_of_beq hc.2
      subst e1; subst e2
      rw [evalTotalBin_prim] at hPrim
      cases hPrim; subst hRhs; rfl
    · simp [hc] at hRhs
  | una uop a =>
    obtain ⟨rfl, rfl⟩ := hShape
    obtain ⟨va, ha, rfl⟩ := mapM1_inv hArgs
    cases va <;> simp only [evalSpecRhs, ha, Option.bind_eq_bind, Option.bind_some] at hRhs
    all_goals (try cases hRhs)
    rename_i s1 b1
    by_cases hc : (sOut == s1) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hRhs
      have e1 := sty_eq_of_beq hc; subst e1
      rw [evalTotalUna_prim uop sOut b1 h (lookup_norm hN ha)] at hPrim
      cases hPrim; subst hRhs; rfl
    · simp [hc] at hRhs
  | cmp cop sIn a b =>
    obtain ⟨rfl, rfl⟩ := hShape
    obtain ⟨rfl, _, _⟩ := hV
    obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2_inv hArgs
    cases va <;> cases vb <;>
      simp only [evalSpecRhs, ha, hb, Option.bind_eq_bind, Option.bind_some, sty_beq_self, Bool.true_and] at hRhs
    all_goals (try cases hRhs)
    rename_i s1 b1 s2 b2
    by_cases hc : (sIn == s1 && sIn == s2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hRhs
      simp only [Bool.and_eq_true] at hc
      have e1 := sty_eq_of_beq hc.1; have e2 := sty_eq_of_beq hc.2
      subst e1; subst e2
      rw [evalTotalCmp_prim] at hPrim
      cases hPrim; subst hRhs; rfl
    · simp [hc] at hRhs
  | cast kop sIn a =>
    obtain ⟨rfl, rfl⟩ := hShape
    obtain ⟨hw, _⟩ := hV
    obtain ⟨va, ha, rfl⟩ := mapM1_inv hArgs
    cases va <;> simp only [evalSpecRhs, ha, Option.bind_eq_bind, Option.bind_some] at hRhs
    all_goals (try cases hRhs)
    rename_i s1 b1
    by_cases hc : (sIn == s1 && kop.validWidths sIn sOut) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hRhs
      simp only [Bool.and_eq_true] at hc
      have e1 := sty_eq_of_beq hc.1; subst e1
      rw [evalTotalCast_prim kop sIn sOut b1 h hw] at hPrim
      cases hPrim; subst hRhs; rfl
    · simp [hc] at hRhs
  | sel sCond c xT xE =>
    obtain ⟨rfl, rfl⟩ := hShape
    obtain ⟨vc, vt, ve, hc, ht, he, rfl⟩ := mapM3_inv hArgs
    cases vc <;> cases vt <;> cases ve <;>
      simp only [evalSpecRhs, hc, ht, he, Option.bind_eq_bind, Option.bind_some] at hRhs
    all_goals (try cases hRhs)
    rename_i sc bc st bt se be
    by_cases hcond : (sCond == sc && sOut == st && sOut == se) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hRhs
      simp only [Bool.and_eq_true] at hcond
      have e1 := sty_eq_of_beq hcond.1.1; have e2 := sty_eq_of_beq hcond.1.2; have e3 := sty_eq_of_beq hcond.2
      subst e1; subst e2; subst e3
      simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, Option.some.injEq] at hPrim
      rw [← hPrim, ← hRhs]
    · simp [hcond] at hRhs

def ArmOutStep (prog : ProgEnv) (envEnd : VarEnv) (jps : JPEnv) (h : Heap)
    (Q : Val → Heap → Prop) (nvEnd : VarId) : ArmOut → Prop
  | .ret s v =>
    ∃ bv, v < nvEnd ∧ envEnd.lookup? v = some (.word s bv) ∧
      valWellFormed h (.word s bv) = true ∧ Q (.word s bv) h
  | .jmp id vs =>
    (∀ v ∈ vs, v < nvEnd) ∧
    ∃ argVals params capEnv capJps body envJ,
      vs.mapM envEnd.lookup? = some argVals ∧
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) ∧
      bindParamList params argVals capEnv = some envJ ∧
      OmniEval prog envJ (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q

theorem extractDagArm_taken {nv0 : Nat} {prog : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} :
    ∀ (fuel : Nat) (t : TyEnv) (ρ : List (VarId × VarId)) (nv : VarId) (c : Code)
      (envArm envCur envEnd : VarEnv) {arm : SpecArm},
      extractDagArm? nv0 fuel t ρ nv c = some arm →
      evalSpecSteps envCur arm.steps = some envEnd →
      TyEnvSound arm.tenvEnd envEnd →
      RhoSound nv0 ρ envArm envCur →
      RhoBounded nv0 nv ρ →
      EnvNorm envCur →
      OmniEval prog envArm jps h c Q →
      ArmOutStep prog envEnd jps h Q arm.nvEnd arm.out
  | _, t, ρ, nv, .ret rawV, envArm, envCur, envEnd, arm, hEx, hSteps, hSEnd, hRS, hRB, _, hEv => by
    simp only [extractDagArm?] at hEx
    split at hEx
    · rename_i hB
      simp only [decide_eq_true_eq] at hB
      cases hl : lookupTy? t (resolveVar ρ rawV) with
      | none => simp [hl] at hEx
      | some s =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEx
        subst hEx
        simp only [evalSpecSteps, Option.some.injEq] at hSteps; subst hSteps
        cases hEv with
        | ret hx hwf hQ =>
          obtain ⟨bv, hbv⟩ := hSEnd (resolveVar ρ rawV) s hl
          have heq := (hRS rawV hB).symm.trans hbv
          rw [hx] at heq; cases heq
          exact ⟨bv, hRB rawV hB, hbv, hwf, hQ⟩
    · cases hEx
  | _, t, ρ, nv, .jmp id rawArgs, envArm, envCur, envEnd, arm, hEx, hSteps, _, hRS, hRB, _, hEv => by
    simp only [extractDagArm?] at hEx
    split at hEx
    · rename_i hCond
      cases hEx
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hCond
      have hargsB : ∀ x ∈ rawArgs, x < nv0 := hCond.2
      simp only [evalSpecSteps, Option.some.injEq] at hSteps; subst hSteps
      cases hEv with
      | jmp hargs hfind hbind hbody =>
        refine ⟨?_, _, _, _, _, _, _, ?_, hfind, hbind, hbody⟩
        · intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact hRB x (hargsB x hx)
        · rw [mapM_resolveVar hRS rawArgs hargsB]; exact hargs
    · cases hEx
  | 0, _, _, _, .letLit .., _, _, _, _, hEx, _, _, _, _, _, _ => by simp [extractDagArm?] at hEx
  | 0, _, _, _, .letOp .., _, _, _, _, hEx, _, _, _, _, _, _ => by simp [extractDagArm?] at hEx
  | fuel + 1, t, ρ, nv, .letLit dst ty lit k, envArm, envCur, envEnd, arm, hEx, hSteps, hSEnd, hRS, hRB, hN, hEv => by
    match ty, lit with
    | .scalar s, .word s' bv0 =>
      simp only [extractDagArm?] at hEx
      split at hEx
      · rename_i hsEq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsEq
        have es := sty_eq_of_beq hsEq.2; subst es
        cases hsub : extractDagArm? nv0 fuel (bindTy t nv s) ((dst, nv) :: ρ) (nv + 1) k with
        | none => simp [hsub] at hEx
        | some sub =>
          simp only [hsub, Option.some.injEq] at hEx; subst hEx
          simp only [evalSpecSteps, evalSpecStep, evalSpecRhs, clamp_clamp, Option.bind_eq_bind, Option.bind_some] at hSteps
          cases hEv with
          | letLit hkEv =>
            have hLit : evalLit (.word s bv0) = .word s (s.clamp bv0) := rfl
            rw [hLit] at hkEv
            exact extractDagArm_taken fuel (bindTy t nv s) ((dst, nv) :: ρ) (nv + 1) k
              (envArm.bind dst (.word s (s.clamp bv0)))
              (envCur.bind nv (.word s (s.clamp bv0)))
              envEnd (arm := sub) hsub hSteps hSEnd
              (rhoSound_step _ hRS hRB) (rhoBounded_step dst hRB)
              (bind_norm hN (clamp_clamp s bv0)) hkEv
      · cases hEx
    | .obj, _ | .unit, _ | .scalar _, .imm _ | .scalar _, .unit => cases hEx
  | fuel + 1, t, ρ, nv, .letOp dst ty op rawArgs k, envArm, envCur, envEnd, arm, hEx, hSteps, hSEnd, hRS, hRB, hN, hEv => by
    match ty with
    | .scalar sOut =>
      simp only [extractDagArm?] at hEx
      split at hEx
      · rename_i hCond
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hCond
        have hargsB : ∀ x ∈ rawArgs, x < nv0 := hCond.2
        cases hr : extractStepRhs? t sOut op (rawArgs.map (resolveVar ρ)) with
        | none => rw [hr] at hEx; cases hEx
        | some rhs =>
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at hEx
          cases hsub : extractDagArm? nv0 fuel (bindTy t nv sOut) ((dst, nv) :: ρ) (nv + 1) k with
          | none => rw [hsub] at hEx; cases hEx
          | some sub =>
            simp only [hsub, Option.bind_some, Option.some.injEq] at hEx; subst hEx
            simp only [evalSpecSteps, evalSpecStep, Option.bind_eq_bind] at hSteps
            cases hRhs : evalSpecRhs envCur sOut rhs with
            | none => rw [hRhs] at hSteps; cases hSteps
            | some bv =>
              simp only [hRhs, Option.bind_some] at hSteps
              cases hEv with
              | letOp hargs hop hkEv =>
                have hArgsSpec : (rawArgs.map (resolveVar ρ)).mapM envCur.lookup? = some _ :=
                  (mapM_resolveVar hRS rawArgs hargsB).trans hargs
                have hvEq : _ = Val.word sOut bv := evalSpecRhs_eq_prim hr hN hArgsSpec hop hRhs
                subst hvEq
                have hCl : sOut.clamp bv = bv := evalSpecRhs_clamp hRhs
                exact extractDagArm_taken fuel (bindTy t nv sOut) ((dst, nv) :: ρ) (nv + 1) k
                  (envArm.bind dst (.word sOut bv))
                  (envCur.bind nv (.word sOut bv))
                  envEnd (arm := sub) hsub hSteps hSEnd
                  (rhoSound_step _ hRS hRB) (rhoBounded_step dst hRB)
                  (bind_norm hN hCl) hkEv
      · cases hEx
    | .obj | .unit => cases hEx
  | 0, _, _, _, .alloc .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .alloc .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .reuse .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .reuse .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .rcInc .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .rcInc .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .rcDec .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .rcDec .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .call .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .call .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .cases .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .cases .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .jp .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .jp .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .guard .., _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .guard .., _, _, _, _, hEx, _, _, _, _, _, _
  | 0, _, _, _, .unreachable, _, _, _, _, hEx, _, _, _, _, _, _ | _ + 1, _, _, _, .unreachable, _, _, _, _, hEx, _, _, _, _, _, _ => by
    cases hEx

/-! ### Multi-argument `.jmp` & `.ret` merge soundness -/

private theorem mapM_append_lookup {env : VarEnv} :
    ∀ (xs : List VarId) (xsVals : List Val) (ys : List VarId) (ysVals : List Val),
      xs.mapM env.lookup? = some xsVals →
      ys.mapM env.lookup? = some ysVals →
      (xs ++ ys).mapM env.lookup? = some (xsVals ++ ysVals)
  | [], xsVals, ys, ysVals, h1, h2 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1; simpa using h2
  | x :: xs, xsVals, ys, ysVals, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h1
    cases hx : env.lookup? x with
    | none => simp [hx] at h1
    | some vx =>
      simp only [hx, Option.bind_some] at h1
      cases hxs : xs.mapM env.lookup? with
      | none => simp [hxs] at h1
      | some vxs =>
        simp only [hxs, Option.bind_some, Option.pure_def, Option.some.injEq] at h1
        subst h1
        simp only [List.cons_append, List.mapM_cons, hx, Option.bind_eq_bind, Option.bind_some,
          mapM_append_lookup xs vxs ys ysVals hxs h2, Option.pure_def]

theorem mapM_reverse_acc {env : VarEnv}
    (acc : List VarId) (accVals : List Val) (rem : List VarId) (remVals : List Val)
    (h1 : acc.reverse.mapM env.lookup? = some accVals)
    (h2 : rem.mapM env.lookup? = some remVals) :
    (acc.reverse ++ rem).mapM env.lookup? = some (accVals ++ remVals) :=
  mapM_append_lookup acc.reverse accVals rem remVals h1 h2

theorem emitJmpMerge_sound {prog : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    {id : JoinPointId} {cVar : VarId} {sc : ScalarTy} {cBits : BitVec 64} {b : Bool}
    {tT tF : TyEnv} (hCondB : (sc.clamp cBits != 0#64) = b) :
    ∀ (vsT vsF : List VarId) (nv : VarId) (acc : List VarId) (env : VarEnv)
      (accVals remVals : List Val) {mergeCode : Code} {nv' : VarId},
      emitJmpMerge? id cVar tT tF nv vsT vsF acc = some (mergeCode, nv') →
      cVar < nv →
      env.lookup? cVar = some (.word sc cBits) →
      TyEnvSound tT env →
      TyEnvBounded nv tT →
      TyEnvSound tF env →
      TyEnvBounded nv tF →
      EnvNorm env →
      (∀ v ∈ acc, v < nv) →
      acc.reverse.mapM env.lookup? = some accVals →
      (if b then ∀ v ∈ vsT, v < nv else ∀ v ∈ vsF, v < nv) →
      (if b then vsT.mapM env.lookup? = some remVals else vsF.mapM env.lookup? = some remVals) →
      (∃ params capEnv capJps body envJ,
        jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) ∧
        bindParamList params (accVals ++ remVals) capEnv = some envJ ∧
        OmniEval prog envJ (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q) →
      OmniEval prog env jps h mergeCode Q
  | [], [], nv, acc, env, accVals, remVals, _, _, hEm, _, _, _, _, _, _, _, _, hAccM, _, hRemM, hJmp => by
    simp only [emitJmpMerge?, Option.some.injEq, Prod.mk.injEq] at hEm
    obtain ⟨rfl, rfl⟩ := hEm
    have hRemNil : remVals = [] := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, List.mapM_nil, Option.pure_def, Option.some.injEq] at hRemM <;> exact hRemM.symm
    subst hRemNil; simp only [List.append_nil] at hJmp
    obtain ⟨params, capEnv, capJps, body, envJ, hfind, hbind, hbody⟩ := hJmp
    exact .jmp hAccM hfind hbind hbody
  | [], _ :: _, _, _, _, _, _, _, _, hEm, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [emitJmpMerge?] at hEm
  | _ :: _, [], _, _, _, _, _, _, _, hEm, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [emitJmpMerge?] at hEm
  | vT :: rsT, vF :: rsF, nv, acc, env, accVals, remVals, mergeCode, nv', hEm,
      hcLt, hcLook, hST, hTBT, hSF, hTBF, hN, hAccB, hAccM, hVsB, hRemM, hJmp => by
    simp only [emitJmpMerge?] at hEm
    by_cases hvEq : (vT == vF) = true
    · simp only [hvEq, ↓reduceIte] at hEm
      have hvEq' : vT = vF := beq_iff_eq.mp hvEq
      subst hvEq'
      have hvLt : vT < nv := by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hVsB <;> exact hVsB vT (by simp)
      have hVsTail : if b then ∀ v ∈ rsT, v < nv else ∀ v ∈ rsF, v < nv := by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hVsB ⊢ <;>
          exact fun v hv => hVsB v (List.mem_cons_of_mem _ hv)
      have hHeadTail : ∃ valHead remTail, env.lookup? vT = some valHead ∧
          (if b then rsT.mapM env.lookup? = some remTail else rsF.mapM env.lookup? = some remTail) ∧
          remVals = valHead :: remTail := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mapM_cons, Option.bind_eq_bind] at hRemM ⊢
          cases hv : env.lookup? vT with
          | none => simp [hv] at hRemM
          | some valHead =>
            simp only [hv, Option.bind_some] at hRemM
            cases hrs : rsF.mapM env.lookup? with
            | none => simp [hrs] at hRemM
            | some remTail =>
              simp only [hrs, Option.bind_some, Option.pure_def, Option.some.injEq] at hRemM
              exact ⟨valHead, remTail, rfl, rfl, hRemM.symm⟩
        · simp only [↓reduceIte, List.mapM_cons, Option.bind_eq_bind] at hRemM ⊢
          cases hv : env.lookup? vT with
          | none => simp [hv] at hRemM
          | some valHead =>
            simp only [hv, Option.bind_some] at hRemM
            cases hrs : rsT.mapM env.lookup? with
            | none => simp [hrs] at hRemM
            | some remTail =>
              simp only [hrs, Option.bind_some, Option.pure_def, Option.some.injEq] at hRemM
              exact ⟨valHead, remTail, rfl, rfl, hRemM.symm⟩
      obtain ⟨valHead, remTail, hvLook, hTailM, rfl⟩ := hHeadTail
      have hAccM' : (vT :: acc).reverse.mapM env.lookup? = some (accVals ++ [valHead]) := by
        rw [List.reverse_cons]
        exact mapM_reverse_acc acc accVals [vT] [valHead] hAccM (by simp [hvLook])
      have hJmp' : ∃ params capEnv capJps body envJ,
          jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) ∧
          bindParamList params ((accVals ++ [valHead]) ++ remTail) capEnv = some envJ ∧
          OmniEval prog envJ (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q := by
        simpa only [List.append_assoc, List.singleton_append] using hJmp
      exact emitJmpMerge_sound hCondB rsT rsF nv (vT :: acc) env (accVals ++ [valHead]) remTail
        (mergeCode := mergeCode) (nv' := nv') hEm
        hcLt hcLook hST hTBT hSF hTBF hN
        (fun v hv => by simp only [List.mem_cons] at hv; rcases hv with rfl | hv; exact hvLt; exact hAccB v hv)
        hAccM' hVsTail hTailM hJmp'
    · simp only [hvEq, Bool.false_eq_true, ↓reduceIte] at hEm
      cases h1 : lookupTy? tT vT with
      | none => simp [h1] at hEm
      | some sT =>
        cases h2 : lookupTy? tF vF with
        | none => simp [h1, h2] at hEm
        | some sF =>
          simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at hEm
          split at hEm
          · rename_i hsEq
            have es : sT = sF := sty_eq_of_beq hsEq; subst es
            cases hSub : emitJmpMerge? id cVar tT tF (nv + 1) rsT rsF (nv :: acc) with
            | none => simp [hSub] at hEm
            | some p =>
              simp only [hSub, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hEm
              obtain ⟨rfl, rfl⟩ := hEm
              obtain ⟨bvT, hLookT⟩ := hST vT sT h1
              obtain ⟨bvF, hLookF⟩ := hSF vF sT h2
              have hClampT : sT.clamp bvT = bvT := lookup_norm hN hLookT
              have hClampF : sT.clamp bvF = bvF := lookup_norm hN hLookF
              let selVal : Val := .word sT (if b then bvT else bvF)
              let env' := env.bind nv selVal
              have hAgr : Agree nv env env' := agree_bind_high _ (Nat.le_refl nv) (fun _ _ => rfl)
              refine .letOp (argVals := [.word sc cBits, .word sT bvT, .word sT bvF]) (v := selVal)
                (by simp [hcLook, hLookT, hLookF])
                (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, hCondB, hClampT, hClampF]; rfl) ?_
              have hHeadTail : ∃ remTail,
                  (if b then rsT.mapM env'.lookup? = some remTail else rsF.mapM env'.lookup? = some remTail) ∧
                  remVals = selVal :: remTail := by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte] at hVsB
                  simp only [Bool.false_eq_true, ↓reduceIte, List.mapM_cons, hLookF, Option.bind_eq_bind, Option.bind_some] at hRemM ⊢
                  cases hrs : rsF.mapM env.lookup? with
                  | none => simp [hrs] at hRemM
                  | some remTail =>
                    simp only [hrs, Option.bind_some, Option.pure_def, Option.some.injEq] at hRemM
                    have hrs' : rsF.mapM env'.lookup? = some remTail := by
                      rw [agree_mapM hAgr (fun v hv => hVsB v (List.mem_cons_of_mem _ hv))]; exact hrs
                    exact ⟨remTail, hrs', hRemM.symm⟩
                · simp only [↓reduceIte] at hVsB
                  simp only [↓reduceIte, List.mapM_cons, hLookT, Option.bind_eq_bind, Option.bind_some] at hRemM ⊢
                  cases hrs : rsT.mapM env.lookup? with
                  | none => simp [hrs] at hRemM
                  | some remTail =>
                    simp only [hrs, Option.bind_some, Option.pure_def, Option.some.injEq] at hRemM
                    have hrs' : rsT.mapM env'.lookup? = some remTail := by
                      rw [agree_mapM hAgr (fun v hv => hVsB v (List.mem_cons_of_mem _ hv))]; exact hrs
                    exact ⟨remTail, hrs', hRemM.symm⟩
              obtain ⟨remTail, hTailM, rfl⟩ := hHeadTail
              have hVsTail' : if b then ∀ v ∈ rsT, v < nv + 1 else ∀ v ∈ rsF, v < nv + 1 := by
                cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hVsB ⊢ <;>
                  exact fun v hv => Nat.lt_succ_of_lt (hVsB v (List.mem_cons_of_mem _ hv))
              have hAccM0 : acc.reverse.mapM env'.lookup? = some accVals := by
                rw [agree_mapM hAgr (fun v hv => hAccB v (List.mem_reverse.mp hv))]; exact hAccM
              have hNvLook : env'.lookup? nv = some selVal := by dsimp only [env']; rw [lookup_bind]; simp
              have hAccM' : (nv :: acc).reverse.mapM env'.lookup? = some (accVals ++ [selVal]) := by
                rw [List.reverse_cons]
                exact mapM_reverse_acc acc accVals [nv] [selVal] hAccM0 (by simp [hNvLook])
              have hSelNorm : ValNorm selVal := by
                dsimp only [selVal, ValNorm]; cases b <;> simp [hClampT, hClampF]
              have hJmp' : ∃ params capEnv capJps body envJ,
                  jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) ∧
                  bindParamList params ((accVals ++ [selVal]) ++ remTail) capEnv = some envJ ∧
                  OmniEval prog envJ (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q := by
                simpa only [List.append_assoc, List.singleton_append] using hJmp
              exact emitJmpMerge_sound hCondB rsT rsF (nv + 1) (nv :: acc) env' (accVals ++ [selVal]) remTail
                (mergeCode := p.1) (nv' := p.2) hSub
                (Nat.lt_succ_of_lt hcLt)
                ((hAgr cVar hcLt).trans hcLook)
                (tyEnvSound_bind_high selVal hTBT (Nat.le_refl nv) hST)
                (tyEnvBounded_mono (Nat.le_succ nv) hTBT)
                (tyEnvSound_bind_high selVal hTBF (Nat.le_refl nv) hSF)
                (tyEnvBounded_mono (Nat.le_succ nv) hTBF)
                (bind_norm hN hSelNorm)
                (fun v hv => by
                  simp only [List.mem_cons] at hv
                  rcases hv with rfl | hv
                  · exact Nat.lt_succ_self v
                  · exact Nat.lt_succ_of_lt (hAccB v hv))
                hAccM' hVsTail' hTailM hJmp'
          · cases hEm

theorem armOutStep_agree {prog : ProgEnv} {envArm env3 : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {nvArm nv3 : VarId} {out : ArmOut}
    (hle : nvArm ≤ nv3) (hA : Agree nvArm envArm env3)
    (hStep : ArmOutStep prog envArm jps h Q nvArm out) :
    ArmOutStep prog env3 jps h Q nv3 out := by
  cases out with
  | ret s v =>
    obtain ⟨bv, hvLt, hvLook, hwf, hQ⟩ := hStep
    exact ⟨bv, Nat.lt_of_lt_of_le hvLt hle, (hA v hvLt).trans hvLook, hwf, hQ⟩
  | jmp id vs =>
    obtain ⟨hVsLt, argVals, params, capEnv, capJps, body, envJ, hMap, hfind, hbind, hbody⟩ := hStep
    refine ⟨fun v hv => Nat.lt_of_lt_of_le (hVsLt v hv) hle,
      argVals, params, capEnv, capJps, body, envJ, ?_, hfind, hbind, hbody⟩
    rw [agree_mapM hA hVsLt]; exact hMap

theorem emitArmMerge_sound {prog : ProgEnv} {env3 : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} {cVar nv3 nv4 : VarId} {sc : ScalarTy} {cBits : BitVec 64} {b : Bool}
    {armT armF : SpecArm} {mergeCode : Code}
    (hEm : emitArmMerge? cVar nv3 armT armF = some (mergeCode, nv4))
    (hCondB : (sc.clamp cBits != 0#64) = b)
    (hcLt : cVar < nv3)
    (hcLook : env3.lookup? cVar = some (.word sc cBits))
    (hST : TyEnvSound armT.tenvEnd env3) (hTBT : TyEnvBounded nv3 armT.tenvEnd)
    (hSF : TyEnvSound armF.tenvEnd env3) (hTBF : TyEnvBounded nv3 armF.tenvEnd)
    (hOutT : match armT.out with | .ret s v => lookupTy? armT.tenvEnd v = some s ∧ v < nv3 | .jmp _ vs => !vs.isEmpty = true)
    (hOutF : match armF.out with | .ret s v => lookupTy? armF.tenvEnd v = some s ∧ v < nv3 | .jmp _ vs => !vs.isEmpty = true)
    (hN3 : EnvNorm env3)
    (hTaken : if b then ArmOutStep prog env3 jps h Q nv3 armT.out else ArmOutStep prog env3 jps h Q nv3 armF.out) :
    OmniEval prog env3 jps h mergeCode Q := by
  unfold emitArmMerge? at hEm
  cases hoT : armT.out <;> cases hoF : armF.out <;> rw [hoT, hoF] at hEm
  · rename_i sT vT sF vF
    dsimp only at hEm
    rw [hoT] at hOutT hTaken; rw [hoF] at hOutF hTaken
    by_cases hsEq : (sT == sF) = true
    · simp only [hsEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEm
      obtain ⟨rfl, rfl⟩ := hEm
      have es : sT = sF := sty_eq_of_beq hsEq; subst es
      obtain ⟨bvT, hLookT⟩ := hST vT sT hOutT.1
      obtain ⟨bvF, hLookF⟩ := hSF vF sT hOutF.1
      have hClampT : sT.clamp bvT = bvT := lookup_norm hN3 hLookT
      have hClampF : sT.clamp bvF = bvF := lookup_norm hN3 hLookF
      refine .letOp (argVals := [.word sc cBits, .word sT bvT, .word sT bvF])
        (v := .word sT (if b then bvT else bvF))
        (by simp [hcLook, hLookT, hLookF])
        (by simp only [evalPrimOp, sty_beq_self, Bool.true_and, ↓reduceIte, hCondB, hClampT, hClampF]) ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hTaken ⊢
        obtain ⟨bv0, _, hv0, hwf, hQ⟩ := hTaken
        rw [hLookF] at hv0; cases hv0
        exact .ret (by rw [lookup_bind]; simp) hwf hQ
      · simp only [↓reduceIte] at hTaken ⊢
        obtain ⟨bv0, _, hv0, hwf, hQ⟩ := hTaken
        rw [hLookT] at hv0; cases hv0
        exact .ret (by rw [lookup_bind]; simp) hwf hQ
    · simp [hsEq] at hEm
  · cases hEm
  · cases hEm
  · rename_i idT vsT idF vsF
    dsimp only at hEm
    rw [hoT] at hTaken; rw [hoF] at hTaken
    by_cases hIdLen : (idT == idF && vsT.length == vsF.length) = true
    · simp only [hIdLen, ↓reduceIte] at hEm
      simp only [Bool.and_eq_true, beq_iff_eq] at hIdLen
      obtain ⟨rfl, _⟩ := hIdLen
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hTaken
        obtain ⟨hVsFLt, argVals, params, capEnv, capJps, body, envJ, hMapF, hfind, hbind, hbody⟩ := hTaken
        exact emitJmpMerge_sound (b := false) hCondB vsT vsF nv3 [] env3 [] argVals hEm
          hcLt hcLook hST hTBT hSF hTBF hN3
          (fun _ h0 => by simp at h0) rfl
          (by simpa using hVsFLt) (by simp [hMapF])
          ⟨params, capEnv, capJps, body, envJ, hfind, by simpa using hbind, hbody⟩
      · simp only [↓reduceIte] at hTaken
        obtain ⟨hVsTLt, argVals, params, capEnv, capJps, body, envJ, hMapT, hfind, hbind, hbody⟩ := hTaken
        exact emitJmpMerge_sound (b := true) hCondB vsT vsF nv3 [] env3 [] argVals hEm
          hcLt hcLook hST hTBT hSF hTBF hN3
          (fun _ h0 => by simp at h0) rfl
          (by simpa using hVsTLt) (by simp [hMapT])
          ⟨params, capEnv, capJps, body, envJ, hfind, by simpa using hbind, hbody⟩
    · simp [hIdLen] at hEm

/-! ## Condition materialization & diamond soundness (`tryGuardSelect_sound`, `tryCasesSelect_sound`) -/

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

private theorem outValid_mono {arm : SpecArm} {nv3 : VarId}
    (hle : arm.nvEnd ≤ nv3)
    (h : match arm.out with | .ret s v => lookupTy? arm.tenvEnd v = some s ∧ v < arm.nvEnd | .jmp _ vs => !vs.isEmpty = true) :
    match arm.out with | .ret s v => lookupTy? arm.tenvEnd v = some s ∧ v < nv3 | .jmp _ vs => !vs.isEmpty = true := by
  cases ho : arm.out with
  | ret s v => rw [ho] at h; exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hle⟩
  | jmp _ _ => rw [ho] at h; exact h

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
    cases hExT : extractSpecArm? tG nv nv f' with
    | none => simp [hMc, hExT] at hSel
    | some armT =>
      cases hExF : extractSpecArm? tG nv armT.nvEnd r' with
      | none => simp [hMc, hExT, hExF] at hSel
      | some armF =>
        simp only [hMc, hExT, hExF, Option.bind_eq_bind, Option.bind_some] at hSel
        cases hEm : emitArmMerge? (condOutVar mc armF.nvEnd).1 (condOutVar mc armF.nvEnd).2 armT armF with
        | none => simp [hEm] at hSel
        | some mp =>
          simp only [hEm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hSel
          obtain ⟨rfl, rfl⟩ := hSel
          obtain ⟨env1, hStepsT, hnv1, hAgr01, hST1, hTBT1, hN1, hOutT, hWrapT⟩ :=
            extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps tG [] nv f' envO hExT
              hS (tyEnvBounded_mono hBnv hTB) hN
          have hSg1 : TyEnvSound tG env1 := tyEnvSound_agree hTB (agree_mono hBnv hAgr01) hS
          obtain ⟨env2, hStepsF, hnv2, hAgr12, hSF2, hTBF2, hN2, hOutF, hWrapF⟩ :=
            extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps tG [] armT.nvEnd r' env1 hExF
              hSg1 (tyEnvBounded_mono (Nat.le_trans hBnv hnv1) hTB) hN1
          have hA02 : Agree B envO env2 := fun x hx =>
            (hAgr12 x (Nat.lt_of_lt_of_le hx (Nat.le_trans hBnv hnv1))).trans
              (hAgr01 x (Nat.lt_of_lt_of_le hx hBnv))
          have hSg2 : TyEnvSound tG env2 := tyEnvSound_agree hTB hA02 hS
          obtain ⟨sc, cBits, env3, hCondB, hcLt, hnv3, hAgr23, hN3, hLookC, hWrapC⟩ :=
            wrapMatCond_sound (prog := prog) (jps := jps) (h := h) armF.nvEnd hMc hG hvars hSg2 hTB
              hA02 hN2 (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
          let nv3 := (condOutVar mc armF.nvEnd).2
          have hAgr13 : Agree armT.nvEnd env1 env3 := fun x hx =>
            (hAgr23 x (Nat.lt_of_lt_of_le hx hnv2)).trans (hAgr12 x hx)
          have hST3 : TyEnvSound armT.tenvEnd env3 := tyEnvSound_agree hTBT1 hAgr13 hST1
          have hSF3 : TyEnvSound armF.tenvEnd env3 := tyEnvSound_agree hTBF2 hAgr23 hSF2
          have hTle3 : armT.nvEnd ≤ nv3 := Nat.le_trans hnv2 hnv3
          apply hWrapT
          apply hWrapF
          apply hWrapC
          refine emitArmMerge_sound hEm hCondB hcLt hLookC
            hST3 (tyEnvBounded_mono hTle3 hTBT1)
            hSF3 (tyEnvBounded_mono hnv3 hTBF2)
            (outValid_mono hTle3 hOutT) (outValid_mono hnv3 hOutF) hN3 ?_
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢
            have hRSF : RhoSound nv [] envO env1 := fun x hx => hAgr01 x hx
            have hRBF : RhoBounded nv armT.nvEnd [] := fun x hx => Nat.lt_of_lt_of_le hx hnv1
            have hStep2 := extractDagArm_taken maxArmSteps tG [] armT.nvEnd r' envO env1 env2
              hExF hStepsF hSF2 hRSF hRBF hN1 hBranch
            exact armOutStep_agree hnv3 hAgr23 hStep2
          · simp only [↓reduceIte] at hBranch ⊢
            have hStep1 := extractDagArm_taken maxArmSteps tG [] nv f' envO envO env1
              hExT hStepsT hST1 (fun _ _ => rfl) (fun _ hx => hx) hN hBranch
            exact armOutStep_agree hTle3 hAgr13 hStep1

theorem tryCasesSelect_sound {B : Nat} {prog : ProgEnv} {t : TyEnv} {envO envBr : VarEnv}
    {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {scrut : VarId} {scrutVal : Val}
    {alts' : List (Alt Code)} {def' : Option Code} {br selCode : Code} (nv : VarId) {nv' : VarId}
    (hSel : tryCasesSelect? t nv scrut alts' def' = some (selCode, nv'))
    (hScrut : envO.lookup? scrut = some scrutVal)
    (hMatch : matchCases scrutVal h envO alts' def' = some (envBr, br))
    (hS : TyEnvSound t envO) (hTB : TyEnvBounded B t)
    (hN : EnvNorm envO) (hBnv : B ≤ nv)
    (hBranch : OmniEval prog envBr jps h br Q) :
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
        have es : sScrut = sc := sty_eq_of_not_bne hScEq; subst es
        obtain ⟨vSc, hvSc⟩ := hS scrut sScrut hs
        rw [hvSc] at hScrut; cases hScrut
        have hScB : scrut < B := hTB scrut sScrut hs
        have hNormSc : sScrut.clamp vSc = vSc := lookup_norm hN hvSc
        cases hExM : extractSpecArm? t nv nv armM with
        | none => simp [hExM] at hSel
        | some aM =>
          simp only [hExM, Option.bind_some] at hSel
          cases hExD : extractSpecArm? t nv aM.nvEnd armD with
          | none => simp [hExD] at hSel
          | some aD =>
            simp only [hExD, Option.bind_some] at hSel
            cases hEm : emitArmMerge? (aD.nvEnd + 1) (aD.nvEnd + 2) aM aD with
            | none => simp [hEm] at hSel
            | some mp =>
              simp only [hEm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hSel
              obtain ⟨rfl, rfl⟩ := hSel
              obtain ⟨env1, hStepsM, hnv1, hAgr01, hSM1, hTBM1, hN1, hOutM, hWrapM⟩ :=
                extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] nv armM envO hExM
                  hS (tyEnvBounded_mono hBnv hTB) hN
              have hSt1 : TyEnvSound t env1 := tyEnvSound_agree hTB (agree_mono hBnv hAgr01) hS
              obtain ⟨env2, hStepsD, hnv2, hAgr12, hSD2, hTBD2, hN2, hOutD, hWrapD⟩ :=
                extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] aM.nvEnd armD env1 hExD
                  hSt1 (tyEnvBounded_mono (Nat.le_trans hBnv hnv1) hTB) hN1
              let nv2 := aD.nvEnd
              let eqB : Bool := sScrut.clamp vSc == sScrut.clamp litBv
              let cBits : BitVec 64 := if eqB then 1#64 else 0#64
              let envL := env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))
              let env3 := envL.bind (nv2 + 1) (.word .i1 cBits)
              have hAgr2L : Agree nv2 env2 envL := agree_bind_high _ (Nat.le_refl nv2) (fun _ _ => rfl)
              have hAgr23 : Agree nv2 env2 env3 := fun x hx =>
                (agree_bind_high _ (Nat.le_succ nv2) (fun _ _ => rfl) x hx).trans (hAgr2L x hx)
              have hAgr13 : Agree aM.nvEnd env1 env3 := fun x hx =>
                (hAgr23 x (Nat.lt_of_lt_of_le hx hnv2)).trans (hAgr12 x hx)
              have hScLt2 : scrut < nv2 :=
                Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
              have hScNe2 : scrut ≠ nv2 := Nat.ne_of_lt hScLt2
              have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) :=
                ((hAgr12 scrut (Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv hnv1))).trans
                  (hAgr01 scrut (Nat.lt_of_lt_of_le hScB hBnv))).trans hvSc
              have hvN3 : ValNorm (.word .i1 cBits) := by
                show ScalarTy.i1.clamp cBits = cBits
                dsimp only [cBits]; split <;> decide
              have hN3 : EnvNorm env3 := bind_norm (bind_norm hN2 (evalLit_norm _)) hvN3
              have hSM3 : TyEnvSound aM.tenvEnd env3 := tyEnvSound_agree hTBM1 hAgr13 hSM1
              have hSD3 : TyEnvSound aD.tenvEnd env3 := tyEnvSound_agree hTBD2 hAgr23 hSD2
              have hMle3 : aM.nvEnd ≤ nv2 + 2 := Nat.le_trans hnv2 (Nat.le_add_right nv2 2)
              have hDle3 : nv2 ≤ nv2 + 2 := Nat.le_add_right nv2 2
              apply hWrapM
              apply hWrapD
              refine .letLit (.letOp (argVals := [.word sScrut vSc, .word sScrut (sScrut.clamp litBv)])
                (v := .word .i1 cBits) ?_ ?_ ?_)
              · have h1 : (env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).lookup? scrut =
                    some (.word sScrut vSc) := by
                  rw [lookup_bind]; simp [hScNe2, hLookSc2]
                have h2 : (env2.bind nv2 (evalLit (.word sScrut (sScrut.clamp litBv)))).lookup? nv2 =
                    some (.word sScrut (sScrut.clamp litBv)) := by
                  rw [lookup_bind]; simp [evalLit, clamp_clamp]
                dsimp only [nv2] at h1 h2
                simp [h1, h2]
              · simp [evalPrimOp, clamp_clamp, cBits, eqB]
              · refine emitArmMerge_sound (b := eqB) hEm (i1_clamp_bool_ne_zero eqB)
                  (Nat.lt_succ_self (nv2 + 1)) (by rw [lookup_bind]; simp [cBits])
                  hSM3 (tyEnvBounded_mono hMle3 hTBM1)
                  hSD3 (tyEnvBounded_mono hDle3 hTBD2)
                  (outValid_mono hMle3 hOutM) (outValid_mono hDle3 hOutD) hN3 ?_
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
                    Option.some.injEq, Prod.mk.injEq] at hMatch ⊢
                  obtain ⟨rfl, rfl⟩ := hMatch
                  have hStep2 := extractDagArm_taken maxArmSteps t [] aM.nvEnd armD envO env1 env2
                    hExD hStepsD hSD2 (fun x hx => hAgr01 x hx)
                    (fun x hx => Nat.lt_of_lt_of_le hx hnv1) hN1 hBranch
                  exact armOutStep_agree hDle3 hAgr23 hStep2
                · rw [hEqB] at hMatch
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMatch ⊢
                  obtain ⟨rfl, rfl⟩ := hMatch
                  have hStep1 := extractDagArm_taken maxArmSteps t [] nv armM envO envO env1
                    hExM hStepsM hSM1 (fun _ _ => rfl) (fun _ hx => hx) hN hBranch
                  exact armOutStep_agree hMle3 hAgr13 hStep1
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
          cases hEx1 : extractSpecArm? t nv nv arm1 with
          | none => simp [hEx1] at hSel
          | some a1 =>
            simp only [hEx1, Option.bind_some] at hSel
            cases hEx0 : extractSpecArm? t nv a1.nvEnd arm2 with
            | none => simp [hEx0] at hSel
            | some a0 =>
              simp only [hEx0, Option.bind_some] at hSel
              cases hEm : emitArmMerge? scrut a0.nvEnd a1 a0 with
              | none => simp [hEm] at hSel
              | some mp =>
                simp only [hEm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hSel
                obtain ⟨rfl, rfl⟩ := hSel
                obtain ⟨env1, hSteps1, hnv1, hAgr01, hS1, hTB1, hN1, hOut1, hWrap1⟩ :=
                  extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] nv arm1 envO hEx1
                    hS (tyEnvBounded_mono hBnv hTB) hN
                have hSt1 : TyEnvSound t env1 := tyEnvSound_agree hTB (agree_mono hBnv hAgr01) hS
                obtain ⟨env2, hSteps0, hnv2, hAgr12, hS0, hTB0, hN2, hOut0, hWrap0⟩ :=
                  extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] a1.nvEnd arm2 env1 hEx0
                    hSt1 (tyEnvBounded_mono (Nat.le_trans hBnv hnv1) hTB) hN1
                have hScLt2 : scrut < a0.nvEnd :=
                  Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
                have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) :=
                  ((hAgr12 scrut (Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv hnv1))).trans
                    (hAgr01 scrut (Nat.lt_of_lt_of_le hScB hBnv))).trans hvSc
                have hS1_2 : TyEnvSound a1.tenvEnd env2 := tyEnvSound_agree hTB1 hAgr12 hS1
                apply hWrap1
                apply hWrap0
                refine emitArmMerge_sound (b := (sScrut.clamp vSc != 0#64)) hEm rfl hScLt2 hLookSc2
                  hS1_2 (tyEnvBounded_mono hnv2 hTB1)
                  hS0 hTB0
                  (outValid_mono hnv2 hOut1) hOut0 hN2 ?_
                simp only [matchCases, Lit.normalized, evalLit, h10.1, h10.2] at hMatch
                split at hMatch
                · rename_i hc1
                  simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                  obtain ⟨rfl, rfl⟩ := hMatch
                  obtain rfl := (word_beq_same_ty hc1).symm
                  rw [clamp_clamp, clamp_one]
                  have hT1 : ((1#64 : BitVec 64) != 0#64) = true := by decide
                  rw [hT1]; simp only [↓reduceIte]
                  have hStep1 := extractDagArm_taken maxArmSteps t [] nv arm1 envO envO env1
                    hEx1 hSteps1 hS1 (fun _ _ => rfl) (fun _ hx => hx) hN hBranch
                  exact armOutStep_agree hnv2 hAgr12 hStep1
                · split at hMatch
                  · rename_i hc0
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    obtain rfl := (word_beq_same_ty hc0).symm
                    rw [clamp_clamp, clamp_zero]
                    have hF0 : ((0#64 : BitVec 64) != 0#64) = false := by decide
                    rw [hF0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    exact extractDagArm_taken maxArmSteps t [] a1.nvEnd arm2 envO env1 env2
                      hEx0 hSteps0 hS0 (fun x hx => hAgr01 x hx)
                      (fun x hx => Nat.lt_of_lt_of_le hx hnv1) hN1 hBranch
                  · simp [Option.map] at hMatch
        · split at hSel
          · rename_i h01
            simp only [Bool.and_eq_true, beq_iff_eq] at h01
            cases hEx1 : extractSpecArm? t nv nv arm2 with
            | none => simp [hEx1] at hSel
            | some a1 =>
              simp only [hEx1, Option.bind_some] at hSel
              cases hEx0 : extractSpecArm? t nv a1.nvEnd arm1 with
              | none => simp [hEx0] at hSel
              | some a0 =>
                simp only [hEx0, Option.bind_some] at hSel
                cases hEm : emitArmMerge? scrut a0.nvEnd a1 a0 with
                | none => simp [hEm] at hSel
                | some mp =>
                  simp only [hEm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hSel
                  obtain ⟨rfl, rfl⟩ := hSel
                  obtain ⟨env1, hSteps1, hnv1, hAgr01, hS1, hTB1, hN1, hOut1, hWrap1⟩ :=
                    extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] nv arm2 envO hEx1
                      hS (tyEnvBounded_mono hBnv hTB) hN
                  have hSt1 : TyEnvSound t env1 := tyEnvSound_agree hTB (agree_mono hBnv hAgr01) hS
                  obtain ⟨env2, hSteps0, hnv2, hAgr12, hS0, hTB0, hN2, hOut0, hWrap0⟩ :=
                    extractDagArm_total (prog := prog) (jps := jps) (h := h) nv maxArmSteps t [] a1.nvEnd arm1 env1 hEx0
                      hSt1 (tyEnvBounded_mono (Nat.le_trans hBnv hnv1) hTB) hN1
                  have hScLt2 : scrut < a0.nvEnd :=
                    Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv (Nat.le_trans hnv1 hnv2))
                  have hLookSc2 : env2.lookup? scrut = some (.word sScrut vSc) :=
                    ((hAgr12 scrut (Nat.lt_of_lt_of_le hScB (Nat.le_trans hBnv hnv1))).trans
                      (hAgr01 scrut (Nat.lt_of_lt_of_le hScB hBnv))).trans hvSc
                  have hS1_2 : TyEnvSound a1.tenvEnd env2 := tyEnvSound_agree hTB1 hAgr12 hS1
                  apply hWrap1
                  apply hWrap0
                  refine emitArmMerge_sound (b := (sScrut.clamp vSc != 0#64)) hEm rfl hScLt2 hLookSc2
                    hS1_2 (tyEnvBounded_mono hnv2 hTB1)
                    hS0 hTB0
                    (outValid_mono hnv2 hOut1) hOut0 hN2 ?_
                  simp only [matchCases, Lit.normalized, evalLit, h01.1, h01.2] at hMatch
                  split at hMatch
                  · rename_i hc0
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                    obtain ⟨rfl, rfl⟩ := hMatch
                    obtain rfl := (word_beq_same_ty hc0).symm
                    rw [clamp_clamp, clamp_zero]
                    have hF0 : ((0#64 : BitVec 64) != 0#64) = false := by decide
                    rw [hF0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    exact extractDagArm_taken maxArmSteps t [] a1.nvEnd arm1 envO env1 env2
                      hEx0 hSteps0 hS0 (fun x hx => hAgr01 x hx)
                      (fun x hx => Nat.lt_of_lt_of_le hx hnv1) hN1 hBranch
                  · split at hMatch
                    · rename_i hc1
                      simp only [Option.some.injEq, Prod.mk.injEq] at hMatch
                      obtain ⟨rfl, rfl⟩ := hMatch
                      obtain rfl := (word_beq_same_ty hc1).symm
                      rw [clamp_clamp, clamp_one]
                      have hT1 : ((1#64 : BitVec 64) != 0#64) = true := by decide
                      rw [hT1]; simp only [↓reduceIte]
                      have hStep1 := extractDagArm_taken maxArmSteps t [] nv arm2 envO envO env1
                        hEx1 hSteps1 hS1 (fun _ _ => rfl) (fun _ hx => hx) hN hBranch
                      exact armOutStep_agree hnv2 hAgr12 hStep1
                    · simp [Option.map] at hMatch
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
