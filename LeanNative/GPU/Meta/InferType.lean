/-!
# Opt-in GPU `MetaM` Structural Type Inference (`LeanNative.GPU.Meta.InferType`)

Defines stage-1 structural expression type inference across all core terms
(`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`) with universe
instantiation and WHNF/defeq domain checking, plus kernel-proved fuel
monotonicity, determinism, and local-context weakening theorems.
-/

namespace LeanNative.GPU.Meta.InferType

inductive Level where
  | zero | succ (u : Level) | max (u v : Level) | imax (u v : Level) | param (idx : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

def evalIMax (u v : Level) : Level :=
  match v with | .zero => .zero | _ => if u == v then u else .imax u v

def substLevel (lvls : List Level) : Level → Level
  | .zero => .zero
  | .succ u => .succ (substLevel lvls u)
  | .max u v => .max (substLevel lvls u) (substLevel lvls v)
  | .imax u v => evalIMax (substLevel lvls u) (substLevel lvls v)
  | .param idx => lvls[idx]?.getD .zero

inductive Expr where
  | bvar (idx : Nat) | sort (lvl : Level) | const (name : Nat) (lvls : List Level)
  | app (fn arg : Expr) | lam (dom body : Expr) | forallE (dom body : Expr) | letE (ty val body : Expr)
  deriving Repr, DecidableEq, Inhabited, BEq

structure ConstDecl where
  numParams : Nat
  type : Expr
  val? : Option Expr := none
  deriving Repr, DecidableEq, Inhabited, BEq

structure Env where
  consts : Nat → Option ConstDecl

inductive InferError where
  | outOfFuel | unboundBVar (idx : Nat) | unknownConst (name : Nat)
  | levelArity (name expected got : Nat) | expectedSort | expectedFunction | typeMismatch
  deriving Repr, DecidableEq, Inhabited, BEq

def liftBVars (amt cutoff : Nat) : Expr → Expr
  | .bvar idx => if idx < cutoff then .bvar idx else .bvar (idx + amt)
  | .sort lvl => .sort lvl
  | .const name lvls => .const name lvls
  | .app fn arg => .app (liftBVars amt cutoff fn) (liftBVars amt cutoff arg)
  | .lam dom body => .lam (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .forallE dom body => .forallE (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .letE ty val body => .letE (liftBVars amt cutoff ty) (liftBVars amt cutoff val) (liftBVars amt (cutoff + 1) body)

def substBVar (depth : Nat) (val : Expr) : Expr → Expr
  | .bvar idx => if idx < depth then .bvar idx else if idx = depth then liftBVars depth 0 val else .bvar (idx - 1)
  | .sort lvl => .sort lvl
  | .const name lvls => .const name lvls
  | .app fn arg => .app (substBVar depth val fn) (substBVar depth val arg)
  | .lam dom body => .lam (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .forallE dom body => .forallE (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .letE ty v body => .letE (substBVar depth val ty) (substBVar depth val v) (substBVar (depth + 1) val body)

def instLevels (lvls : List Level) : Expr → Expr
  | .bvar idx => .bvar idx
  | .sort u => .sort (substLevel lvls u)
  | .const name ls => .const name (ls.map (substLevel lvls))
  | .app fn arg => .app (instLevels lvls fn) (instLevels lvls arg)
  | .lam dom body => .lam (instLevels lvls dom) (instLevels lvls body)
  | .forallE dom body => .forallE (instLevels lvls dom) (instLevels lvls body)
  | .letE ty val body => .letE (instLevels lvls ty) (instLevels lvls val) (instLevels lvls body)

def whnf (env : Env) : Nat → Expr → Except InferError Expr
  | 0, _ => .error .outOfFuel
  | fuel + 1, .app fn arg =>
    match whnf env fuel fn with
    | .ok (.lam _ body) => whnf env fuel (substBVar 0 arg body)
    | .ok fnW => .ok (.app fnW arg)
    | .error err => .error err
  | fuel + 1, .letE _ val body => whnf env fuel (substBVar 0 val body)
  | fuel + 1, .const name lvls =>
    match env.consts name with
    | some d =>
      match d.val? with
      | some v => if lvls.length == d.numParams then whnf env fuel (instLevels lvls v) else .ok (.const name lvls)
      | none => .ok (.const name lvls)
    | none => .ok (.const name lvls)
  | _ + 1, e => .ok e

def isDefEq (env : Env) : Nat → Expr → Expr → Except InferError Bool
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, t, s =>
    if t == s then .ok true
    else
      match whnf env fuel t, whnf env fuel s with
      | .error err, _ => .error err
      | _, .error err => .error err
      | .ok tw, .ok sw =>
        if tw == sw then .ok true
        else
          match tw, sw with
          | .app f1 a1, .app f2 a2 =>
            match isDefEq env fuel f1 f2 with | .ok true => isDefEq env fuel a1 a2 | other => other
          | .lam d1 b1, .lam d2 b2 =>
            match isDefEq env fuel d1 d2 with | .ok true => isDefEq env fuel b1 b2 | other => other
          | .forallE d1 b1, .forallE d2 b2 =>
            match isDefEq env fuel d1 d2 with | .ok true => isDefEq env fuel b1 b2 | other => other
          | _, _ => .ok false

def inferType (env : Env) (lctx : List Expr) : Nat → Expr → Except InferError Expr
  | 0, _ => .error .outOfFuel
  | _ + 1, .bvar idx => match lctx[idx]? with | some ty => .ok (liftBVars (idx + 1) 0 ty) | none => .error (.unboundBVar idx)
  | _ + 1, .sort u => .ok (.sort (.succ u))
  | _ + 1, .const name lvls =>
    match env.consts name with
    | none => .error (.unknownConst name)
    | some decl => if lvls.length == decl.numParams then .ok (instLevels lvls decl.type) else .error (.levelArity name decl.numParams lvls.length)
  | fuel + 1, .app fn arg =>
    match inferType env lctx fuel fn with
    | .error err => .error err
    | .ok fnTy => match whnf env fuel fnTy with
      | .error err => .error err
      | .ok (.forallE dom body) => match inferType env lctx fuel arg with
        | .error err => .error err
        | .ok argTy => match isDefEq env fuel argTy dom with
          | .error err => .error err | .ok true => .ok (substBVar 0 arg body) | .ok false => .error .typeMismatch
      | .ok _ => .error .expectedFunction
  | fuel + 1, .lam dom body =>
    match inferType env lctx fuel dom with
    | .error err => .error err
    | .ok domTy => match whnf env fuel domTy with
      | .error err => .error err
      | .ok (.sort _) => match inferType env (dom :: lctx) fuel body with
        | .error err => .error err | .ok bodyTy => .ok (.forallE dom bodyTy)
      | .ok _ => .error .expectedSort
  | fuel + 1, .forallE dom body =>
    match inferType env lctx fuel dom with
    | .error err => .error err
    | .ok domTy => match whnf env fuel domTy with
      | .error err => .error err
      | .ok (.sort u1) => match inferType env (dom :: lctx) fuel body with
        | .error err => .error err
        | .ok bodyTy => match whnf env fuel bodyTy with
          | .error err => .error err | .ok (.sort u2) => .ok (.sort (evalIMax u1 u2)) | .ok _ => .error .expectedSort
      | .ok _ => .error .expectedSort
  | fuel + 1, .letE ty val body =>
    match inferType env lctx fuel ty with
    | .error err => .error err
    | .ok tySort => match whnf env fuel tySort with
      | .error err => .error err
      | .ok (.sort _) => match inferType env lctx fuel val with
        | .error err => .error err
        | .ok valTy => match isDefEq env fuel valTy ty with
          | .error err => .error err | .ok false => .error .typeMismatch
          | .ok true => match inferType env (ty :: lctx) fuel body with
            | .error err => .error err | .ok bodyTy => .ok (substBVar 0 val bodyTy)
      | .ok _ => .error .expectedSort

def allBVarsLt (bound : Nat) : Expr → Bool
  | .bvar idx => idx < bound
  | .sort _ | .const _ _ => true
  | .app fn arg => allBVarsLt bound fn && allBVarsLt bound arg
  | .lam dom body | .forallE dom body => allBVarsLt bound dom && allBVarsLt (bound + 1) body
  | .letE ty val body => allBVarsLt bound ty && allBVarsLt bound val && allBVarsLt (bound + 1) body

private theorem whnf_fuel_mono (env : Env) :
    ∀ f1 f2 e v, whnf env f1 e = .ok v → f1 ≤ f2 → whnf env f2 e = .ok v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h _; simp [whnf] at h
  | succ f1' ih =>
    intro f2 e v h hle
    cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    cases e with
    | app fn arg =>
      simp only [whnf] at h ⊢
      cases hfn : whnf env f1' fn with
      | error _ => simp only [hfn] at h; contradiction
      | ok fnW =>
        simp only [hfn] at h; rw [ih f2' fn fnW hfn hf]
        cases fnW with | lam _ body => exact ih f2' _ v h hf | _ => exact h
    | letE _ val body => simp only [whnf] at h ⊢; exact ih f2' _ v h hf
    | const name lvls =>
      simp only [whnf] at h ⊢
      cases hd : env.consts name with
      | none => simp only [hd] at h ⊢; exact h
      | some d =>
        simp only [hd] at h ⊢
        cases hv : d.val? with
        | none => simp only [hv] at h ⊢; exact h
        | some val =>
          simp only [hv] at h ⊢
          cases hlen : (lvls.length == d.numParams) <;> simp only [hlen] at h ⊢
          · exact h
          · exact ih f2' _ v h hf
    | bvar _ | sort _ | lam _ _ | forallE _ _ => simp only [whnf] at h ⊢; exact h

private theorem isDefEq_fuel_mono (env : Env) :
    ∀ f1 f2 t s b, isDefEq env f1 t s = .ok b → f1 ≤ f2 → isDefEq env f2 t s = .ok b := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h _; simp [isDefEq] at h
  | succ f1' ih =>
    intro f2 t s b h hle
    cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    simp only [isDefEq] at h ⊢
    cases hts : (t == s) <;> simp only [hts] at h ⊢
    · cases ht : whnf env f1' t <;> simp only [ht] at h <;> try contradiction
      rename_i tw; rw [whnf_fuel_mono env f1' f2' t tw ht hf]
      cases hs : whnf env f1' s <;> simp only [hs] at h <;> try contradiction
      rename_i sw; rw [whnf_fuel_mono env f1' f2' s sw hs hf]; simp only []
      cases hws : (tw == sw) <;> simp only [hws] at h ⊢
      · have hpair : ∀ {x1 y1 x2 y2 : Expr},
            (match isDefEq env f1' x1 y1 with | .ok true => isDefEq env f1' x2 y2 | other => other) = .ok b →
            (match isDefEq env f2' x1 y1 with | .ok true => isDefEq env f2' x2 y2 | other => other) = .ok b := by
          intro x1 y1 x2 y2 hp
          cases h1 : isDefEq env f1' x1 y1 with
          | error _ => simp only [h1] at hp; contradiction
          | ok b1 => simp only [h1] at hp; rw [ih f2' x1 y1 b1 h1 hf]; cases b1; exact hp; exact ih f2' x2 y2 b hp hf
        cases tw <;> cases sw <;> simp only [] at h ⊢ <;> try exact h
        all_goals exact hpair h
      · exact h
    · exact h

theorem inferType_fuel_mono (env : Env) :
    ∀ f1 f2 lctx e ty, inferType env lctx f1 e = .ok ty → f1 ≤ f2 → inferType env lctx f2 e = .ok ty := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h _; simp [inferType] at h
  | succ f1' ih =>
    intro f2 lctx e ty h hle
    cases f2 with | zero => omega | succ f2' =>
    have hf : f1' ≤ f2' := by omega
    cases e with
    | bvar _ | sort _ | const _ _ => simp only [inferType] at h ⊢; exact h
    | app fn arg =>
      simp only [inferType] at h ⊢
      cases hfn : inferType env lctx f1' fn <;> simp only [hfn] at h <;> try contradiction
      rename_i fnTy; rw [ih f2' lctx fn fnTy hfn hf]; simp only []
      cases hw : whnf env f1' fnTy <;> simp only [hw] at h <;> try contradiction
      rename_i fnTyW; rw [whnf_fuel_mono env f1' f2' fnTy fnTyW hw hf]
      cases fnTyW <;> try exact h
      rename_i dom body
      cases harg : inferType env lctx f1' arg <;> simp only [harg] at h <;> try contradiction
      rename_i argTy; rw [ih f2' lctx arg argTy harg hf]; simp only []
      cases hdeq : isDefEq env f1' argTy dom <;> simp only [hdeq] at h <;> try contradiction
      rename_i eqb; rw [isDefEq_fuel_mono env f1' f2' argTy dom eqb hdeq hf]
      cases eqb <;> exact h
    | lam dom body =>
      simp only [inferType] at h ⊢
      cases hdom : inferType env lctx f1' dom <;> simp only [hdom] at h <;> try contradiction
      rename_i domTy; rw [ih f2' lctx dom domTy hdom hf]; simp only []
      cases hw : whnf env f1' domTy <;> simp only [hw] at h <;> try contradiction
      rename_i domTyW; rw [whnf_fuel_mono env f1' f2' domTy domTyW hw hf]
      cases domTyW <;> try exact h
      cases hbody : inferType env (dom :: lctx) f1' body <;> simp only [hbody] at h <;> try contradiction
      rename_i bodyTy; rw [ih f2' (dom :: lctx) body bodyTy hbody hf]; exact h
    | forallE dom body =>
      simp only [inferType] at h ⊢
      cases hdom : inferType env lctx f1' dom <;> simp only [hdom] at h <;> try contradiction
      rename_i domTy; rw [ih f2' lctx dom domTy hdom hf]; simp only []
      cases hw1 : whnf env f1' domTy <;> simp only [hw1] at h <;> try contradiction
      rename_i domTyW; rw [whnf_fuel_mono env f1' f2' domTy domTyW hw1 hf]
      cases domTyW <;> try exact h
      cases hbody : inferType env (dom :: lctx) f1' body <;> simp only [hbody] at h <;> try contradiction
      rename_i bodyTy; rw [ih f2' (dom :: lctx) body bodyTy hbody hf]; simp only []
      cases hw2 : whnf env f1' bodyTy <;> simp only [hw2] at h <;> try contradiction
      rename_i bodyTyW; rw [whnf_fuel_mono env f1' f2' bodyTy bodyTyW hw2 hf]; exact h
    | letE tyExpr val body =>
      simp only [inferType] at h ⊢
      cases hty : inferType env lctx f1' tyExpr <;> simp only [hty] at h <;> try contradiction
      rename_i tySort; rw [ih f2' lctx tyExpr tySort hty hf]; simp only []
      cases hw : whnf env f1' tySort <;> simp only [hw] at h <;> try contradiction
      rename_i tySortW; rw [whnf_fuel_mono env f1' f2' tySort tySortW hw hf]
      cases tySortW <;> try exact h
      cases hval : inferType env lctx f1' val <;> simp only [hval] at h <;> try contradiction
      rename_i valTy; rw [ih f2' lctx val valTy hval hf]; simp only []
      cases hdeq : isDefEq env f1' valTy tyExpr <;> simp only [hdeq] at h <;> try contradiction
      rename_i eqb; rw [isDefEq_fuel_mono env f1' f2' valTy tyExpr eqb hdeq hf]
      cases eqb <;> try exact h
      cases hbody : inferType env (tyExpr :: lctx) f1' body <;> simp only [hbody] at h <;> try contradiction
      rename_i bodyTy; rw [ih f2' (tyExpr :: lctx) body bodyTy hbody hf]; exact h

theorem inferType_deterministic (env : Env) (lctx : List Expr) (f1 f2 : Nat) (e t1 t2 : Expr)
    (h1 : inferType env lctx f1 e = .ok t1) (h2 : inferType env lctx f2 e = .ok t2) :
    t1 = t2 := by
  have hm1 := inferType_fuel_mono env f1 (Nat.max f1 f2) lctx e t1 h1 (Nat.le_max_left f1 f2)
  have hm2 := inferType_fuel_mono env f2 (Nat.max f1 f2) lctx e t2 h2 (Nat.le_max_right f1 f2)
  rw [hm1] at hm2; cases hm2; rfl

theorem inferType_lctx_weaken (env : Env) (extra : List Expr) :
    ∀ fuel lctx e, allBVarsLt lctx.length e = true →
      inferType env (lctx ++ extra) fuel e = inferType env lctx fuel e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f' ih =>
    intro lctx e hcl
    cases e with
    | bvar idx =>
      simp only [allBVarsLt, decide_eq_true_eq] at hcl
      simp only [inferType, List.getElem?_append_left hcl]
    | sort _ | const _ _ => rfl
    | app fn arg =>
      simp only [allBVarsLt, Bool.and_eq_true] at hcl
      simp only [inferType, ih lctx fn hcl.1, ih lctx arg hcl.2]
    | lam dom body | forallE dom body =>
      simp only [allBVarsLt, Bool.and_eq_true] at hcl
      have ihDom := ih lctx dom hcl.1
      have ihBody := ih (dom :: lctx) body (by simpa [List.length_cons] using hcl.2)
      simp only [inferType, ihDom, List.cons_append] at ihBody ⊢
      rw [ihBody]
    | letE tyExpr val body =>
      simp only [allBVarsLt, Bool.and_eq_true] at hcl
      have ihTy := ih lctx tyExpr hcl.1.1
      have ihVal := ih lctx val hcl.1.2
      have ihBody := ih (tyExpr :: lctx) body (by simpa [List.length_cons] using hcl.2)
      simp only [inferType, ihTy, ihVal, List.cons_append] at ihBody ⊢
      rw [ihBody]

end LeanNative.GPU.Meta.InferType
