/-! Stage-1 GPU `MetaM` Definitional Equality (`LeanNative.GPU.Meta.IsDefEq`): syntactic, deref, transparency-gated WHNF, binder/spine congruence, and eta-expansion. -/

namespace LeanNative.GPU.Meta.IsDefEq

inductive TransparencyMode where | reducible | instances | default | all deriving Repr, DecidableEq, Inhabited, BEq
inductive ReducibilityHint where | opaqueHint | abbrevHint | regular deriving Repr, DecidableEq, Inhabited, BEq

def shouldUnfold (mode : TransparencyMode) (hint : ReducibilityHint) : Bool :=
  match mode, hint with
  | .reducible, .abbrevHint => true | .reducible, _ => false
  | .instances, .opaqueHint | .default, .opaqueHint => false | _, _ => true

inductive Level where
  | zero | succ (u : Level) | max (u v : Level) | imax (u v : Level) | param (id : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

def levelEquiv : Level → Level → Bool
  | .zero, .zero => true | .param a, .param b => a == b | .succ a, .succ b => levelEquiv a b
  | .max a1 b1, .max a2 b2 => (levelEquiv a1 a2 && levelEquiv b1 b2) || (levelEquiv a1 b2 && levelEquiv b1 a2)
  | .imax a1 b1, .imax a2 b2 => levelEquiv a1 a2 && levelEquiv b1 b2 | _, _ => false

inductive Expr where
  | bvar (idx : Nat) | fvar (id : Nat) | mvar (id : Nat) | sort (lvl : Level)
  | const (name : Nat) (lvls : List Level) | app (fn arg : Expr)
  | lam (dom body : Expr) | forallE (dom body : Expr)
  | letE (ty val body : Expr) | mdata (inner : Expr)
  deriving Repr, DecidableEq, Inhabited, BEq

structure ConstDef where
  hint : ReducibilityHint
  val : Expr
  deriving Repr, DecidableEq, Inhabited, BEq

structure PersistentEnv where
  consts : Nat → Option ConstDef

structure MetaArena where
  mvars : Nat → Option Expr

inductive DefEqError where | outOfFuel deriving Repr, DecidableEq, Inhabited, BEq

structure ArenaOps where
  deref : MetaArena → Nat → Expr → Except DefEqError Expr
  mkApp : Expr → Expr → Expr

structure WhnfOps where
  whnf : PersistentEnv → MetaArena → TransparencyMode → Nat → Expr → Except DefEqError Expr
  isLevelDefEq : Level → Level → Bool

def liftBVars (amt cutoff : Nat) : Expr → Expr
  | .bvar idx => if idx < cutoff then .bvar idx else .bvar (idx + amt)
  | .app fn arg => .app (liftBVars amt cutoff fn) (liftBVars amt cutoff arg)
  | .lam dom body => .lam (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .forallE dom body => .forallE (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .letE ty val body => .letE (liftBVars amt cutoff ty) (liftBVars amt cutoff val) (liftBVars amt (cutoff + 1) body)
  | .mdata inner => .mdata (liftBVars amt cutoff inner)
  | e => e

def substBVar (depth : Nat) (val : Expr) : Expr → Expr
  | .bvar idx => if idx < depth then .bvar idx else if idx = depth then liftBVars depth 0 val else .bvar (idx - 1)
  | .app fn arg => .app (substBVar depth val fn) (substBVar depth val arg)
  | .lam dom body => .lam (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .forallE dom body => .forallE (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .letE ty v body => .letE (substBVar depth val ty) (substBVar depth val v) (substBVar (depth + 1) val body)
  | .mdata inner => .mdata (substBVar depth val inner)
  | e => e

def derefExpr (arena : MetaArena) : Nat → Expr → Except DefEqError Expr
  | 0, _ => .error .outOfFuel
  | fuel + 1, .mdata inner => derefExpr arena fuel inner
  | fuel + 1, .mvar id => match arena.mvars id with | some v => derefExpr arena fuel v | none => .ok (.mvar id)
  | _ + 1, e => .ok e

def peelAppsAux : Expr → List Expr → Expr × List Expr
  | .app fn arg, sp => peelAppsAux fn (arg :: sp)
  | h, sp => (h, sp)

def whnfCore (penv : PersistentEnv) (arena : MetaArena) (mode : TransparencyMode) :
    Nat → Expr → Except DefEqError Expr
  | 0, _ => .error .outOfFuel
  | fuel + 1, .mdata inner => whnfCore penv arena mode fuel inner
  | fuel + 1, .mvar id => match arena.mvars id with | some v => whnfCore penv arena mode fuel v | none => .ok (.mvar id)
  | fuel + 1, .letE _ val body => whnfCore penv arena mode fuel (substBVar 0 val body)
  | fuel + 1, .app fn arg =>
    match whnfCore penv arena mode fuel fn with
    | .ok (.lam _ body) => whnfCore penv arena mode fuel (substBVar 0 arg body)
    | .ok fnW => .ok (.app fnW arg)
    | .error err => .error err
  | fuel + 1, .const name lvls =>
    match penv.consts name with
    | some d => if shouldUnfold mode d.hint then whnfCore penv arena mode fuel d.val else .ok (.const name lvls)
    | none => .ok (.const name lvls)
  | _ + 1, e => .ok e

def stdArenaOps : ArenaOps := { deref := derefExpr, mkApp := fun fn arg => .app fn arg }
def stdWhnfOps : WhnfOps := { whnf := whnfCore, isLevelDefEq := levelEquiv }

def levelListEq (isLvl : Level → Level → Bool) : List Level → List Level → Bool
  | [], [] => true
  | x :: xs, y :: ys => isLvl x y && levelListEq isLvl xs ys
  | _, _ => false

def isDefEqList (step : Expr → Expr → Except DefEqError Bool) : List Expr → List Expr → Except DefEqError Bool
  | [], [] => .ok true
  | x :: xs, y :: ys => match step x y with | .ok true => isDefEqList step xs ys | other => other
  | _, _ => .ok false

def eqHeadStep (step : Expr → Expr → Except DefEqError Bool) (mkApp : Expr → Expr → Expr)
    (isLvl : Level → Level → Bool) (tw sw : Expr) : Except DefEqError Bool :=
  match tw, sw with
  | .sort u1, .sort u2 => .ok (isLvl u1 u2)
  | .const n1 ls1, .const n2 ls2 => .ok (n1 == n2 && levelListEq isLvl ls1 ls2)
  | .bvar i1, .bvar i2 | .fvar i1, .fvar i2 | .mvar i1, .mvar i2 => .ok (i1 == i2)
  | .lam d1 b1, .lam d2 b2 | .forallE d1 b1, .forallE d2 b2 =>
    match step d1 d2 with | .ok true => step b1 b2 | other => other
  | .app _ _, .app _ _ =>
    let (h1, sp1) := peelAppsAux tw []
    let (h2, sp2) := peelAppsAux sw []
    if sp1.length = sp2.length then
      match step h1 h2 with | .ok true => isDefEqList step sp1 sp2 | other => other
    else .ok false
  | .lam _ b1, other => step b1 (mkApp (liftBVars 1 0 other) (.bvar 0))
  | other, .lam _ b2 => step (mkApp (liftBVars 1 0 other) (.bvar 0)) b2
  | _, _ => .ok false

def isDefEqImpl (arenaOps : ArenaOps) (whnfOps : WhnfOps) (penv : PersistentEnv)
    (arena : MetaArena) (mode : TransparencyMode) : Nat → Expr → Expr → Except DefEqError Bool
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, t, s =>
    if t = s then .ok true
    else match arenaOps.deref arena (fuel + 1) t, arenaOps.deref arena (fuel + 1) s with
      | .error err, _ | _, .error err => .error err
      | .ok td, .ok sd =>
        if td = sd then .ok true
        else match whnfOps.whnf penv arena mode fuel td, whnfOps.whnf penv arena mode fuel sd with
          | .error err, _ | _, .error err => .error err
          | .ok tw, .ok sw =>
            if tw = sw then .ok true
            else eqHeadStep (isDefEqImpl arenaOps whnfOps penv arena mode fuel) arenaOps.mkApp whnfOps.isLevelDefEq tw sw

def isDefEq (penv : PersistentEnv) (arena : MetaArena) (mode : TransparencyMode) (fuel : Nat) (t s : Expr) :
    Except DefEqError Bool :=
  isDefEqImpl stdArenaOps stdWhnfOps penv arena mode fuel t s

theorem isDefEqImpl_zero_fuel (arenaOps : ArenaOps) (whnfOps : WhnfOps) (penv : PersistentEnv)
    (arena : MetaArena) (mode : TransparencyMode) (t s : Expr) :
    isDefEqImpl arenaOps whnfOps penv arena mode 0 t s = .error .outOfFuel := rfl

theorem isDefEqImpl_refl (arenaOps : ArenaOps) (whnfOps : WhnfOps) (penv : PersistentEnv)
    (arena : MetaArena) (mode : TransparencyMode) (fuel : Nat) (e : Expr) :
    isDefEqImpl arenaOps whnfOps penv arena mode (fuel + 1) e e = .ok true := by
  simp [isDefEqImpl]

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  cases Nat.decEq a b with | isTrue h => subst h; rfl | isFalse h => simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem levelEquiv_symm (a b : Level) : levelEquiv a b = levelEquiv b a := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | param pa => cases b with | param pb => exact nat_beq_comm pa pb | _ => rfl
  | succ _ ih => cases b with | succ b' => exact ih b' | _ => rfl
  | max _ _ ih1 ih2 => cases b with | max b1 b2 => simp [levelEquiv, ih1, ih2, Bool.or_comm, Bool.and_comm] | _ => rfl
  | imax _ _ ih1 ih2 => cases b with | imax b1 b2 => simp [levelEquiv, ih1, ih2] | _ => rfl

private theorem levelListEq_symm (l1 l2 : List Level) : levelListEq levelEquiv l1 l2 = levelListEq levelEquiv l2 l1 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih => cases l2 with | nil => rfl | cons y ys => simp [levelListEq, levelEquiv_symm x y, ih ys]

private theorem isDefEqList_symm (step : Expr → Expr → Except DefEqError Bool)
    (hsymm : ∀ x y b, step x y = .ok b → step y x = .ok b) :
    ∀ xs ys b, isDefEqList step xs ys = .ok b → isDefEqList step ys xs = .ok b := by
  intro xs; induction xs with
  | nil => intro ys b h; cases ys with | nil => exact h | cons _ _ => simp [isDefEqList] at h; simp [isDefEqList, ← h]
  | cons x xs' ih =>
    intro ys b h; cases ys with | nil => simp [isDefEqList] at h; simp [isDefEqList, ← h] | cons y ys' =>
    simp only [isDefEqList] at h ⊢
    cases hx : step x y with
    | error _ => simp [hx] at h
    | ok bx => simp only [hx] at h; rw [hsymm x y bx hx]; cases bx; exact h; exact ih ys' b h

private theorem eqHeadStep_symm (step : Expr → Expr → Except DefEqError Bool) (mkApp : Expr → Expr → Expr)
    (hsymm : ∀ x y b, step x y = .ok b → step y x = .ok b) (tw sw : Expr) (b : Bool)
    (h : eqHeadStep step mkApp levelEquiv tw sw = .ok b) :
    eqHeadStep step mkApp levelEquiv sw tw = .ok b := by
  have hpair : ∀ {x1 y1 x2 y2 : Expr},
      (match step x1 y1 with | .ok true => step x2 y2 | other => other) = .ok b →
      (match step y1 x1 with | .ok true => step y2 x2 | other => other) = .ok b := by
    intro x1 y1 x2 y2 hp
    cases hd : step x1 y1 with
    | error _ => simp [hd] at hp
    | ok bd => simp only [hd] at hp; rw [hsymm x1 y1 bd hd]; cases bd; exact hp; exact hsymm x2 y2 b hp
  cases tw <;> cases sw <;> simp only [eqHeadStep] at h ⊢ <;> try exact h
  all_goals try exact hsymm _ _ b h
  all_goals try (rw [nat_beq_comm]; exact h)
  · rw [levelEquiv_symm]; exact h
  · rw [nat_beq_comm, levelListEq_symm]; exact h
  · rename_i f1 a1 f2 a2
    by_cases hlen : (peelAppsAux (.app f1 a1) []).2.length = (peelAppsAux (.app f2 a2) []).2.length
    · have hlen' : (peelAppsAux (.app f2 a2) []).2.length = (peelAppsAux (.app f1 a1) []).2.length := hlen.symm
      simp only [hlen, ↓reduceIte] at h; simp only [hlen', ↓reduceIte]
      cases hh : step (peelAppsAux (.app f1 a1) []).1 (peelAppsAux (.app f2 a2) []).1 with
      | error _ => simp [hh] at h
      | ok bh => simp only [hh] at h; rw [hsymm _ _ bh hh]; cases bh; exact h; exact isDefEqList_symm step hsymm _ _ b h
    · have hlen' : (peelAppsAux (.app f2 a2) []).2.length ≠ (peelAppsAux (.app f1 a1) []).2.length := fun hc => hlen hc.symm
      simp only [hlen, ↓reduceIte] at h; simp only [hlen', ↓reduceIte]; exact h
  · exact hpair h
  · exact hpair h

theorem isDefEq_symm (penv : PersistentEnv) (arena : MetaArena) (mode : TransparencyMode) :
    ∀ fuel t s b, isDefEq penv arena mode fuel t s = .ok b → isDefEq penv arena mode fuel s t = .ok b := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; simp [isDefEq, isDefEqImpl] at h
  | succ f' ih =>
    intro t s b h; simp only [isDefEq, isDefEqImpl] at h ⊢
    by_cases hts : t = s
    · subst hts; simp only [↓reduceIte] at h ⊢; exact h
    · have hst : ¬(s = t) := fun hs => hts hs.symm; simp only [hts, hst, ↓reduceIte] at h ⊢
      cases hdt : derefExpr arena (f' + 1) t with | error _ => simp [stdArenaOps, hdt] at h | ok td =>
      cases hds : derefExpr arena (f' + 1) s with | error _ => simp [stdArenaOps, hdt, hds] at h | ok sd =>
      simp only [stdArenaOps, hdt, hds] at h ⊢
      by_cases hdsEq : td = sd
      · subst hdsEq; simp only [↓reduceIte] at h ⊢; exact h
      · have hsdEq : ¬(sd = td) := fun hs => hdsEq hs.symm; simp only [hdsEq, hsdEq, ↓reduceIte] at h ⊢
        cases hwt : whnfCore penv arena mode f' td with | error _ => simp [stdWhnfOps, hwt] at h | ok tw =>
        cases hws : whnfCore penv arena mode f' sd with | error _ => simp [stdWhnfOps, hwt, hws] at h | ok sw =>
        simp only [stdWhnfOps, hwt, hws] at h ⊢
        by_cases hweq : tw = sw
        · subst hweq; simp only [↓reduceIte] at h ⊢; exact h
        · have hw2 : ¬(sw = tw) := fun hs => hweq hs.symm; simp only [hweq, hw2, ↓reduceIte] at h ⊢
          exact eqHeadStep_symm (isDefEq penv arena mode f') _ ih tw sw b h

private theorem derefExpr_fuel_mono (arena : MetaArena) :
    ∀ f1 f2 e v, derefExpr arena f1 e = .ok v → f1 ≤ f2 → derefExpr arena f2 e = .ok v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h _; simp [derefExpr] at h
  | succ f1' ih =>
    intro f2 e v h hle; cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    cases e <;> simp only [derefExpr] at h ⊢ <;> try exact h
    · rename_i id; cases hm : arena.mvars id <;> simp only [hm] at h ⊢; exact h; exact ih f2' _ v h hf
    · exact ih f2' _ v h hf

private theorem whnfCore_fuel_mono (penv : PersistentEnv) (arena : MetaArena) (mode : TransparencyMode) :
    ∀ f1 f2 e v, whnfCore penv arena mode f1 e = .ok v → f1 ≤ f2 → whnfCore penv arena mode f2 e = .ok v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h _; simp [whnfCore] at h
  | succ f1' ih =>
    intro f2 e v h hle; cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    cases e with
    | mdata inner => simp only [whnfCore] at h ⊢; exact ih f2' inner v h hf
    | mvar id => simp only [whnfCore] at h ⊢; cases hm : arena.mvars id <;> simp only [hm] at h ⊢; exact h; exact ih f2' _ v h hf
    | letE _ val body => simp only [whnfCore] at h ⊢; exact ih f2' _ v h hf
    | app fn arg =>
      simp only [whnfCore] at h ⊢
      cases hfn : whnfCore penv arena mode f1' fn with
      | error _ => simp [hfn] at h
      | ok fnW => simp only [hfn] at h; rw [ih f2' fn fnW hfn hf]; cases fnW with | lam _ _ => exact ih f2' _ v h hf | _ => exact h
    | const name lvls =>
      simp only [whnfCore] at h ⊢
      cases hc : penv.consts name with
      | none => simp only [hc] at h ⊢; exact h
      | some d => simp only [hc] at h ⊢; cases hu : shouldUnfold mode d.hint <;> simp only [hu] at h ⊢; exact h; exact ih f2' d.val v h hf
    | bvar _ | fvar _ | sort _ | lam _ _ | forallE _ _ => simp only [whnfCore] at h ⊢; exact h

private theorem eqHeadStep_mono (s1 s2 : Expr → Expr → Except DefEqError Bool) (mkApp : Expr → Expr → Expr)
    (isLvl : Level → Level → Bool) (hmono : ∀ x y b, s1 x y = .ok b → s2 x y = .ok b)
    (tw sw : Expr) (b : Bool) (h : eqHeadStep s1 mkApp isLvl tw sw = .ok b) :
    eqHeadStep s2 mkApp isLvl tw sw = .ok b := by
  have hpair : ∀ x1 y1 x2 y2,
      (match s1 x1 y1 with | .ok true => s1 x2 y2 | other => other) = .ok b →
      (match s2 x1 y1 with | .ok true => s2 x2 y2 | other => other) = .ok b := by
    intro x1 y1 x2 y2 hp
    cases hd : s1 x1 y1 with
    | error _ => simp [hd] at hp
    | ok bd => simp only [hd] at hp; rw [hmono x1 y1 bd hd]; cases bd; exact hp; exact hmono x2 y2 b hp
  cases tw <;> cases sw <;> simp only [eqHeadStep] at h ⊢ <;> try exact h
  all_goals try exact hmono _ _ b h
  all_goals try exact hpair _ _ _ _ h
  · rename_i f1 a1 f2 a2
    by_cases hlen : (peelAppsAux (.app f1 a1) []).2.length = (peelAppsAux (.app f2 a2) []).2.length
    · simp only [hlen, ↓reduceIte] at h ⊢
      cases hh : s1 (peelAppsAux (.app f1 a1) []).1 (peelAppsAux (.app f2 a2) []).1 with
      | error _ => simp [hh] at h
      | ok bh =>
        simp only [hh] at h; rw [hmono _ _ bh hh]; cases bh; exact h
        have hlist : ∀ xs ys, isDefEqList s1 xs ys = .ok b → isDefEqList s2 xs ys = .ok b := by
          intro xs; induction xs with
          | nil => intro ys hl; cases ys with | nil => exact hl | cons _ _ => simp [isDefEqList] at hl; simp [isDefEqList, ← hl]
          | cons x xs' ihl =>
            intro ys hl; cases ys with | nil => simp [isDefEqList] at hl; simp [isDefEqList, ← hl] | cons y ys' =>
            simp only [isDefEqList] at hl ⊢
            cases hx : s1 x y with | error _ => simp [hx] at hl | ok bx => simp only [hx] at hl; rw [hmono x y bx hx]; cases bx; exact hl; exact ihl ys' hl
        exact hlist _ _ h
    · simp only [hlen, ↓reduceIte] at h ⊢; exact h

theorem isDefEq_fuel_mono (penv : PersistentEnv) (arena : MetaArena) (mode : TransparencyMode) :
    ∀ f1 f2 t s b, isDefEq penv arena mode f1 t s = .ok b → f1 ≤ f2 → isDefEq penv arena mode f2 t s = .ok b := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ h _; simp [isDefEq, isDefEqImpl] at h
  | succ f1' ih =>
    intro f2 t s b h hle; cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    have hle1 : f1' + 1 ≤ f2' + 1 := by omega
    simp only [isDefEq, isDefEqImpl] at h ⊢
    by_cases hts : t = s
    · subst hts; simpa using h
    · simp only [hts, ↓reduceIte] at h ⊢
      cases hdt : derefExpr arena (f1' + 1) t with | error _ => simp [stdArenaOps, hdt] at h | ok td =>
      cases hds : derefExpr arena (f1' + 1) s with | error _ => simp [stdArenaOps, hdt, hds] at h | ok sd =>
      simp only [stdArenaOps] at h ⊢; rw [hdt, hds] at h
      rw [derefExpr_fuel_mono arena (f1' + 1) (f2' + 1) t td hdt hle1, derefExpr_fuel_mono arena (f1' + 1) (f2' + 1) s sd hds hle1]
      by_cases hdsEq : td = sd
      · simp [hdsEq] at h ⊢; exact h
      · simp only [hdsEq, ↓reduceIte] at h ⊢
        cases hwt : whnfCore penv arena mode f1' td with | error _ => simp [stdWhnfOps, hwt] at h | ok tw =>
        cases hws : whnfCore penv arena mode f1' sd with | error _ => simp [stdWhnfOps, hwt, hws] at h | ok sw =>
        simp only [stdWhnfOps] at h ⊢; rw [hwt, hws] at h
        rw [whnfCore_fuel_mono penv arena mode f1' f2' td tw hwt hf, whnfCore_fuel_mono penv arena mode f1' f2' sd sw hws hf]
        by_cases hweq : tw = sw
        · simp [hweq] at h ⊢; exact h
        · simp only [hweq, ↓reduceIte] at h ⊢
          exact eqHeadStep_mono (isDefEq penv arena mode f1') (isDefEq penv arena mode f2')
            stdArenaOps.mkApp stdWhnfOps.isLevelDefEq (fun x y bx hbx => ih f2' x y bx hbx hf) tw sw b h

end LeanNative.GPU.Meta.IsDefEq
