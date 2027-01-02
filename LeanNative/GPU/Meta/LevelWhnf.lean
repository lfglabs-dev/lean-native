/-!
# Opt-in GPU `MetaM` Universe Level WHNF (`LeanNative.GPU.Meta.LevelWhnf`)

Defines the stage-1 universe level AST (`zero`, `succ`, `max`, `imax`, `param`),
offset-aware `normMax`/`normIMax`/`normLevel` normalization, semantic
evaluation (`evalLevel`), structural depth (`levelDepth`), and kernel-proved
semantic equivalence, depth-reduction, and equivalence soundness theorems.
-/

namespace LeanNative.GPU.Meta.LevelWhnf

inductive Level where
  | zero
  | succ (u : Level)
  | max (u v : Level)
  | imax (u v : Level)
  | param (id : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

def evalLevel (env : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ u => evalLevel env u + 1
  | .max u v => Nat.max (evalLevel env u) (evalLevel env v)
  | .imax u v => if evalLevel env v = 0 then 0 else Nat.max (evalLevel env u) (evalLevel env v)
  | .param id => env id

def levelDepth : Level → Nat
  | .zero => 0
  | .param _ => 0
  | .succ u => levelDepth u + 1
  | .max u v => Nat.max (levelDepth u) (levelDepth v) + 1
  | .imax u v => Nat.max (levelDepth u) (levelDepth v) + 1

def isNeverZero : Level → Bool
  | .succ _ => true
  | .max u v => isNeverZero u || isNeverZero v
  | .imax _ v => isNeverZero v
  | _ => false

def splitOffset : Level → Level × Nat
  | .succ u => let (b, k) := splitOffset u; (b, k + 1)
  | u => (u, 0)

def normMax : Level → Level → Level
  | .zero, v => v
  | u, .zero => u
  | .succ u', .succ v' =>
    let (ub, uo) := splitOffset (.succ u')
    let (vb, vo) := splitOffset (.succ v')
    if ub = vb then (if uo >= vo then .succ u' else .succ v')
    else .succ (normMax u' v')
  | u, v =>
    let (ub, uo) := splitOffset u
    let (vb, vo) := splitOffset v
    if ub = vb then (if uo >= vo then u else v) else .max u v

def normIMax (u v : Level) : Level :=
  if v = .zero then .zero
  else if isNeverZero v then normMax u v
  else if u = .zero then v
  else if u = v then u
  else .imax u v

def normLevel : Level → Level
  | .zero => .zero
  | .param id => .param id
  | .succ u => .succ (normLevel u)
  | .max u v => normMax (normLevel u) (normLevel v)
  | .imax u v => normIMax (normLevel u) (normLevel v)

def levelEquiv : Level → Level → Bool
  | .zero, .zero => true
  | .param a, .param b => a == b
  | .succ a, .succ b => levelEquiv a b
  | .max a1 b1, .max a2 b2 => (levelEquiv a1 a2 && levelEquiv b1 b2) || (levelEquiv a1 b2 && levelEquiv b1 a2)
  | .imax a1 b1, .imax a2 b2 => levelEquiv a1 a2 && levelEquiv b1 b2
  | _, _ => false

def isLevelDefEq (l1 l2 : Level) : Bool :=
  levelEquiv (normLevel l1) (normLevel l2)

theorem isNeverZero_sound (l : Level) (h : isNeverZero l = true) (env : Nat → Nat) :
    evalLevel env l ≠ 0 := by
  induction l with
  | zero => simp [isNeverZero] at h
  | param _ => simp [isNeverZero] at h
  | succ _ _ => simp [evalLevel]
  | max u v ihu ihv =>
    simp only [isNeverZero, Bool.or_eq_true] at h
    simp only [evalLevel, Nat.max_def]
    cases h with
    | inl hu => have := ihu hu; split <;> omega
    | inr hv => have := ihv hv; split <;> omega
  | imax _ v _ ihv =>
    simp only [isNeverZero] at h
    have hv := ihv h
    simp only [evalLevel, hv, ↓reduceIte, Nat.max_def]
    split <;> omega

theorem evalLevel_splitOffset (env : Nat → Nat) (l : Level) :
    evalLevel env l = evalLevel env (splitOffset l).1 + (splitOffset l).2 := by
  induction l with
  | zero => simp [splitOffset, evalLevel]
  | param _ => simp [splitOffset, evalLevel]
  | succ _ ih => simp only [splitOffset, evalLevel]; omega
  | max _ _ _ _ => simp [splitOffset, evalLevel]
  | imax _ _ _ _ => simp [splitOffset, evalLevel]

private theorem evalLevel_normMax_sameBase (env : Nat → Nat) (a b : Level)
    (hbase : (splitOffset a).1 = (splitOffset b).1) :
    evalLevel env (if (splitOffset a).2 ≥ (splitOffset b).2 then a else b) =
      Nat.max (evalLevel env a) (evalLevel env b) := by
  have haOff := evalLevel_splitOffset env a
  have hbOff := evalLevel_splitOffset env b
  rw [hbase] at haOff
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem evalLevel_normMax (env : Nat → Nat) (u v : Level) :
    evalLevel env (normMax u v) = Nat.max (evalLevel env u) (evalLevel env v) := by
  induction u generalizing v with
  | zero => simp [normMax, evalLevel]
  | succ u' ihu =>
    cases v with
    | zero => simp [normMax, evalLevel]
    | succ v' =>
      simp only [normMax]
      split
      · rename_i hb; exact evalLevel_normMax_sameBase env (.succ u') (.succ v') hb
      · have ih := ihu v'
        simp only [evalLevel, Nat.max_def] at ih ⊢
        split <;> split at ih <;> omega
    | _ =>
      simp only [normMax]; split
      · rename_i hb; exact evalLevel_normMax_sameBase env (.succ u') _ hb
      · rfl
  | max _ _ _ _ =>
    cases v <;> simp only [normMax]
    · simp [evalLevel]
    all_goals (split <;> first | (rename_i hb; exact evalLevel_normMax_sameBase env _ _ hb) | rfl)
  | imax _ _ _ _ =>
    cases v <;> simp only [normMax]
    · simp [evalLevel]
    all_goals (split <;> first | (rename_i hb; exact evalLevel_normMax_sameBase env _ _ hb) | rfl)
  | param _ =>
    cases v <;> simp only [normMax]
    · simp [evalLevel]
    all_goals (split <;> first | (rename_i hb; exact evalLevel_normMax_sameBase env _ _ hb) | rfl)

theorem evalLevel_normLevel (env : Nat → Nat) (l : Level) :
    evalLevel env (normLevel l) = evalLevel env l := by
  induction l with
  | zero => rfl
  | param _ => rfl
  | succ _ ih => simp [normLevel, evalLevel, ih]
  | max u v ihu ihv =>
    simp only [normLevel, evalLevel]
    rw [evalLevel_normMax, ihu, ihv]
  | imax u v ihu ihv =>
    simp only [normLevel, normIMax, evalLevel]
    split
    · rename_i hv0
      rw [hv0] at ihv; simp [evalLevel] at ihv; simp [evalLevel, ← ihv]
    · split
      · rename_i hnz
        have hne := isNeverZero_sound (normLevel v) hnz env
        rw [evalLevel_normMax, ihu, ihv]
        have hvne : evalLevel env v ≠ 0 := by rw [← ihv]; exact hne
        simp [hvne]
      · split
        · rename_i hu0
          rw [hu0] at ihu; simp [evalLevel] at ihu
          rw [← ihu, ihv]; simp only [Nat.max_def]
          split
          · omega
          · split <;> omega
        · split
          · rename_i huv
            rw [← ihu, ← ihv, huv]; simp only [Nat.max_def]
            split
            · omega
            · split <;> omega
          · simp [evalLevel, ihu, ihv]

private theorem depth_pick_le (a b : Level) (P : Prop) [Decidable P] :
    levelDepth (if P then a else b) ≤ Nat.max (levelDepth a) (levelDepth b) + 1 := by
  by_cases h : P
  · simp [h, Nat.le_succ_of_le (Nat.le_max_left _ _)]
  · simp [h, Nat.le_succ_of_le (Nat.le_max_right _ _)]

theorem levelDepth_normMax_le (u v : Level) :
    levelDepth (normMax u v) ≤ Nat.max (levelDepth u) (levelDepth v) + 1 := by
  induction u generalizing v with
  | zero => simp [normMax]; exact Nat.le_succ_of_le (Nat.le_max_right _ _)
  | succ u' ihu =>
    cases v with
    | zero => simp [normMax]; exact Nat.le_succ_of_le (Nat.le_max_left _ _)
    | succ v' =>
      simp only [normMax]
      split
      · exact depth_pick_le (.succ u') (.succ v') _
      · have ih := ihu v'
        simp only [levelDepth] at ih ⊢
        have hmax : Nat.max (levelDepth u') (levelDepth v') + 1 ≤
            Nat.max (levelDepth u' + 1) (levelDepth v' + 1) := by
          simp only [Nat.max_def]; split <;> split <;> omega
        omega
    | _ => simp only [normMax]; split; exact depth_pick_le _ _ _; simp [levelDepth]
  | max _ _ _ _ =>
    cases v <;> simp only [normMax]
    · exact Nat.le_succ_of_le (Nat.le_max_left _ _)
    all_goals (split <;> first | exact depth_pick_le _ _ _ | simp [levelDepth])
  | imax _ _ _ _ =>
    cases v <;> simp only [normMax]
    · exact Nat.le_succ_of_le (Nat.le_max_left _ _)
    all_goals (split <;> first | exact depth_pick_le _ _ _ | simp [levelDepth])
  | param _ =>
    cases v <;> simp only [normMax]
    · exact Nat.le_succ_of_le (Nat.le_max_left _ _)
    all_goals (split <;> first | exact depth_pick_le _ _ _ | simp [levelDepth])

theorem levelDepth_normLevel_le (l : Level) :
    levelDepth (normLevel l) ≤ levelDepth l := by
  induction l with
  | zero => simp [normLevel, levelDepth]
  | param _ => simp [normLevel, levelDepth]
  | succ _ ih => simp [normLevel, levelDepth]; omega
  | max u v ihu ihv =>
    simp only [normLevel, levelDepth]
    have h1 := levelDepth_normMax_le (normLevel u) (normLevel v)
    have h2 : Nat.max (levelDepth (normLevel u)) (levelDepth (normLevel v)) ≤
        Nat.max (levelDepth u) (levelDepth v) := Nat.max_le.mpr
      ⟨Nat.le_trans ihu (Nat.le_max_left _ _), Nat.le_trans ihv (Nat.le_max_right _ _)⟩
    omega
  | imax u v ihu ihv =>
    simp only [normLevel, normIMax, levelDepth]
    split
    · simp [levelDepth]
    · split
      · have h1 := levelDepth_normMax_le (normLevel u) (normLevel v)
        have h2 : Nat.max (levelDepth (normLevel u)) (levelDepth (normLevel v)) ≤
            Nat.max (levelDepth u) (levelDepth v) := Nat.max_le.mpr
          ⟨Nat.le_trans ihu (Nat.le_max_left _ _), Nat.le_trans ihv (Nat.le_max_right _ _)⟩
        omega
      · split
        · exact Nat.le_succ_of_le (Nat.le_trans ihv (Nat.le_max_right _ _))
        · split
          · exact Nat.le_succ_of_le (Nat.le_trans ihu (Nat.le_max_left _ _))
          · have h2 : Nat.max (levelDepth (normLevel u)) (levelDepth (normLevel v)) ≤
                Nat.max (levelDepth u) (levelDepth v) := Nat.max_le.mpr
              ⟨Nat.le_trans ihu (Nat.le_max_left _ _), Nat.le_trans ihv (Nat.le_max_right _ _)⟩
            simp only [levelDepth]; omega

theorem levelDepth_normMax_zero_strict (u : Level) :
    levelDepth (normLevel (.max .zero u)) < levelDepth (.max .zero u) := by
  have hle := levelDepth_normLevel_le u
  simp only [normLevel, normMax, levelDepth]
  have hmax : levelDepth u ≤ Nat.max 0 (levelDepth u) := Nat.le_max_right _ _
  omega

theorem isLevelDefEq_refl (l : Level) : isLevelDefEq l l = true := by
  have h : ∀ x : Level, levelEquiv x x = true := by
    intro x
    induction x with
    | zero => rfl
    | param _ => simp [levelEquiv]
    | succ _ ih => exact ih
    | max _ _ ih1 ih2 => simp [levelEquiv, ih1, ih2]
    | imax _ _ ih1 ih2 => simp [levelEquiv, ih1, ih2]
  exact h (normLevel l)

theorem isLevelDefEq_symm (l1 l2 : Level) :
    isLevelDefEq l1 l2 = isLevelDefEq l2 l1 := by
  have h : ∀ a b : Level, levelEquiv a b = levelEquiv b a := by
    intro a
    induction a with
    | zero => intro b; cases b <;> rfl
    | param pa =>
      intro b; cases b with
      | param pb =>
        simp only [levelEquiv]
        by_cases heq : pa = pb
        · subst heq; rfl
        · simp [beq_false_of_ne heq, beq_false_of_ne (Ne.symm heq)]
      | _ => rfl
    | succ _ ih => intro b; cases b with | succ b => exact ih b | _ => rfl
    | max _ _ ih1 ih2 =>
      intro b; cases b with
      | max b1 b2 => simp [levelEquiv, ih1, ih2, Bool.or_comm, Bool.and_comm]
      | _ => rfl
    | imax _ _ ih1 ih2 =>
      intro b; cases b with | imax b1 b2 => simp [levelEquiv, ih1, ih2] | _ => rfl
  exact h (normLevel l1) (normLevel l2)

theorem isLevelDefEq_sound (l1 l2 : Level) (h : isLevelDefEq l1 l2 = true) (env : Nat → Nat) :
    evalLevel env l1 = evalLevel env l2 := by
  have heq : ∀ a b : Level, levelEquiv a b = true → evalLevel env a = evalLevel env b := by
    intro a
    induction a with
    | zero => intro b hab; cases b with | zero => rfl | _ => simp [levelEquiv] at hab
    | param pa =>
      intro b hab; cases b with
      | param pb => simp only [levelEquiv] at hab; rw [eq_of_beq hab]
      | _ => simp [levelEquiv] at hab
    | succ _ ih => intro b hab; cases b with | succ b => simp only [evalLevel, ih b hab] | _ => simp [levelEquiv] at hab
    | max _ _ ih1 ih2 =>
      intro b hab; cases b with
      | max b1 b2 =>
        simp only [levelEquiv, Bool.or_eq_true, Bool.and_eq_true] at hab
        simp only [evalLevel]
        cases hab with
        | inl h12 => rw [ih1 b1 h12.1, ih2 b2 h12.2]
        | inr h21 => rw [ih1 b2 h21.1, ih2 b1 h21.2]; exact Nat.max_comm _ _
      | _ => simp [levelEquiv] at hab
    | imax _ _ ih1 ih2 =>
      intro b hab; cases b with
      | imax b1 b2 =>
        simp only [levelEquiv, Bool.and_eq_true] at hab
        simp only [evalLevel, ih1 b1 hab.1, ih2 b2 hab.2]
      | _ => simp [levelEquiv] at hab
  rw [← evalLevel_normLevel env l1, ← evalLevel_normLevel env l2]
  exact heq (normLevel l1) (normLevel l2) h

end LeanNative.GPU.Meta.LevelWhnf
