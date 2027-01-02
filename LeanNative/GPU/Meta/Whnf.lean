/-!
# Opt-in GPU `MetaM` Stage-1 Expression WHNF (`LeanNative.GPU.Meta.Whnf`)

Defines the stage-1 expression WHNF reducer supporting beta, zeta,
transparency-gated delta, constructor field projection (`proj`), and recursor
(`iota`) reduction, together with kernel-proved transparency monotonicity,
fuel monotonicity, value-idempotence, and reduction step theorems.
-/

namespace LeanNative.GPU.Meta.Whnf

inductive TransparencyMode where
  | reducible | instances | default | all
  deriving Repr, DecidableEq, Inhabited, BEq

def TransparencyMode.rank : TransparencyMode → Nat
  | .reducible => 1 | .instances => 2 | .default => 3 | .all => 4

inductive ReducibilityHint where
  | opaqueHint | abbrevHint | regular
  deriving Repr, DecidableEq, Inhabited, BEq

def shouldUnfold (mode : TransparencyMode) (hint : ReducibilityHint) : Bool :=
  match mode, hint with
  | .reducible, .abbrevHint => true
  | .reducible, _ => false
  | .instances, .opaqueHint => false
  | .instances, _ => true
  | .default, .opaqueHint => false
  | .default, _ => true
  | .all, _ => true

inductive Expr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | sort (lvl : Nat)
  | const (name : Nat)
  | app (fn arg : Expr)
  | lam (body : Expr)
  | forallE (dom body : Expr)
  | letE (val body : Expr)
  | mdata (inner : Expr)
  | proj (structId fieldIdx : Nat) (scrut : Expr)
  deriving Repr, DecidableEq, Inhabited, BEq

structure DefEntry where
  hint : ReducibilityHint
  val : Expr
  deriving Repr, DecidableEq, Inhabited, BEq

structure CtorEntry where
  structId : Nat
  ctorTag : Nat
  numParams : Nat
  numFields : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

structure RecRule where
  ctorName : Nat
  numFields : Nat
  rhs : Expr
  deriving Repr, DecidableEq, Inhabited, BEq

structure RecInfo where
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numIndices : Nat
  rules : List RecRule
  deriving Repr, DecidableEq, Inhabited, BEq

structure Env where
  defs : Nat → Option DefEntry
  ctors : Nat → Option CtorEntry
  recs : Nat → Option RecInfo

def liftBVars (amt cutoff : Nat) : Expr → Expr
  | .bvar idx => if idx < cutoff then .bvar idx else .bvar (idx + amt)
  | .fvar id => .fvar id
  | .sort lvl => .sort lvl
  | .const name => .const name
  | .app fn arg => .app (liftBVars amt cutoff fn) (liftBVars amt cutoff arg)
  | .lam body => .lam (liftBVars amt (cutoff + 1) body)
  | .forallE dom body => .forallE (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .letE val body => .letE (liftBVars amt cutoff val) (liftBVars amt (cutoff + 1) body)
  | .mdata inner => .mdata (liftBVars amt cutoff inner)
  | .proj sid fidx scrut => .proj sid fidx (liftBVars amt cutoff scrut)

def substBVar (depth : Nat) (val : Expr) : Expr → Expr
  | .bvar idx => if idx < depth then .bvar idx else if idx = depth then liftBVars depth 0 val else .bvar (idx - 1)
  | .fvar id => .fvar id
  | .sort lvl => .sort lvl
  | .const name => .const name
  | .app fn arg => .app (substBVar depth val fn) (substBVar depth val arg)
  | .lam body => .lam (substBVar (depth + 1) val body)
  | .forallE dom body => .forallE (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .letE v body => .letE (substBVar depth val v) (substBVar (depth + 1) val body)
  | .mdata inner => .mdata (substBVar depth val inner)
  | .proj sid fidx scrut => .proj sid fidx (substBVar depth val scrut)

def subst0 (val body : Expr) : Expr := substBVar 0 val body

def peelAppsAux : Expr → List Expr → Expr × List Expr
  | .app fn arg, sp => peelAppsAux fn (arg :: sp)
  | h, sp => (h, sp)

def mkApps : Expr → List Expr → Expr
  | fn, [] => fn
  | fn, a :: sp => mkApps (.app fn a) sp

def extractProjField (env : Env) (structId fieldIdx : Nat) (sHead : Expr) (sSpine : List Expr) : Option Expr :=
  match sHead with
  | .const ctorName =>
    match env.ctors ctorName with
    | some ci => if ci.structId == structId && ci.ctorTag == 0 && fieldIdx < ci.numFields then sSpine[ci.numParams + fieldIdx]? else none
    | none => none
  | _ => none

def findRecRule (ctorName : Nat) : List RecRule → Option RecRule
  | [] => none
  | r :: rs => if r.ctorName == ctorName then some r else findRecRule ctorName rs

def tryRecStep (env : Env) (rinfo : RecInfo) (spine : List Expr) (mHead : Expr) (mSpine : List Expr) : Option (Expr × List Expr) :=
  match mHead with
  | .const ctorName =>
    match findRecRule ctorName rinfo.rules, env.ctors ctorName with
    | some rule, some ci =>
      if mSpine.length ≥ ci.numParams + rule.numFields then
        let pmm := rinfo.numParams + rinfo.numMotives + rinfo.numMinors
        let majorIdx := pmm + rinfo.numIndices
        some (rule.rhs, spine.take pmm ++ (mSpine.drop ci.numParams).take rule.numFields ++ spine.drop (majorIdx + 1))
      else none
    | _, _ => none
  | _ => none

def whnfCore (env : Env) (mode : TransparencyMode) : Nat → Expr → List Expr → Option Expr
  | 0, _, _ => none
  | fuel + 1, head0, spine0 =>
    let (head, spine) := peelAppsAux head0 spine0
    match head with
    | .app _ _ => none
    | .mdata inner => whnfCore env mode fuel inner spine
    | .letE val body => whnfCore env mode fuel (subst0 val body) spine
    | .lam body =>
      match spine with
      | [] => some (mkApps (.lam body) [])
      | arg :: rest => whnfCore env mode fuel (subst0 arg body) rest
    | .proj structId fieldIdx scrut =>
      match whnfCore env mode fuel scrut [] with
      | none => none
      | some sWhnf =>
        let (sHead, sSpine) := peelAppsAux sWhnf []
        match extractProjField env structId fieldIdx sHead sSpine with
        | some fv => whnfCore env mode fuel fv spine
        | none => some (mkApps (.proj structId fieldIdx sWhnf) spine)
    | .const name =>
      match env.recs name with
      | some rinfo =>
        let majorIdx := rinfo.numParams + rinfo.numMotives + rinfo.numMinors + rinfo.numIndices
        match spine[majorIdx]? with
        | some majorExpr =>
          match whnfCore env mode fuel majorExpr [] with
          | none => none
          | some majorWhnf =>
            let (mHead, mSpine) := peelAppsAux majorWhnf []
            match tryRecStep env rinfo spine mHead mSpine with
            | some (rhsExpr, newSpine) => whnfCore env mode fuel rhsExpr newSpine
            | none => some (mkApps (.const name) spine)
        | none => some (mkApps (.const name) spine)
      | none =>
        match env.defs name with
        | some d => if shouldUnfold mode d.hint then whnfCore env mode fuel d.val spine else some (mkApps (.const name) spine)
        | none => some (mkApps (.const name) spine)
    | .bvar _ | .fvar _ | .sort _ | .forallE _ _ => some (mkApps head spine)

def whnf (env : Env) (mode : TransparencyMode) (fuel : Nat) (e : Expr) : Option Expr :=
  whnfCore env mode fuel e []

theorem shouldUnfold_mono (m1 m2 : TransparencyMode) (h : ReducibilityHint)
    (hle : m1.rank ≤ m2.rank) (hu : shouldUnfold m1 h = true) :
    shouldUnfold m2 h = true := by
  cases m1 <;> cases m2 <;> cases h <;> simp [TransparencyMode.rank, shouldUnfold] at * <;> omega

private theorem peelAppsAux_mkApps (h : Expr) (sp acc : List Expr) :
    peelAppsAux (mkApps h sp) acc = peelAppsAux h (sp ++ acc) := by
  induction sp generalizing h acc with
  | nil => rfl
  | cons a sp' ih => simp only [mkApps]; rw [ih (.app h a) acc]; rfl

private theorem peelAppsAux_not_app (e : Expr) (sp : List Expr) :
    ∀ f a, (peelAppsAux e sp).1 ≠ .app f a := by
  induction e generalizing sp with
  | app fn arg ihf _ => intro f a; exact ihf (arg :: sp) f a
  | _ => intro f a h; cases h

private theorem whnfCore_fuel_mono (env : Env) (mode : TransparencyMode) :
    ∀ f1 f2 e sp v, whnfCore env mode f1 e sp = some v → f1 ≤ f2 → whnfCore env mode f2 e sp = some v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h _; simp [whnfCore] at h
  | succ f1' ih =>
    intro f2 e sp v h hle
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hf : f1' ≤ f2' := by omega
      simp only [whnfCore] at h ⊢
      cases hhd : (peelAppsAux e sp).1 with
      | app f a => exact absurd hhd (peelAppsAux_not_app e sp f a)
      | bvar _ | fvar _ | sort _ | forallE _ _ => simp only [hhd] at h ⊢; exact h
      | mdata inner => simp only [hhd] at h ⊢; exact ih f2' inner _ v h hf
      | letE val body => simp only [hhd] at h ⊢; exact ih f2' (subst0 val body) _ v h hf
      | lam body =>
        simp only [hhd] at h ⊢
        cases hsp : (peelAppsAux e sp).2 with
        | nil => simp only [hsp] at h ⊢; exact h
        | cons arg rest => simp only [hsp] at h ⊢; exact ih f2' (subst0 arg body) rest v h hf
      | proj structId fieldIdx scrut =>
        simp only [hhd] at h ⊢
        cases hsc : whnfCore env mode f1' scrut [] with
        | none => simp only [hsc] at h; contradiction
        | some sWhnf =>
          simp only [hsc] at h
          rw [ih f2' scrut [] sWhnf hsc hf]; simp only []
          cases hex : extractProjField env structId fieldIdx (peelAppsAux sWhnf []).1 (peelAppsAux sWhnf []).2 with
          | none => simp only [hex] at h ⊢; exact h
          | some fv => simp only [hex] at h ⊢; exact ih f2' fv _ v h hf
      | const name =>
        simp only [hhd] at h ⊢
        cases hr : env.recs name with
        | some rinfo =>
          simp only [hr] at h ⊢
          cases hm : (peelAppsAux e sp).2[rinfo.numParams + rinfo.numMotives + rinfo.numMinors + rinfo.numIndices]? with
          | none => simp only [hm] at h ⊢; exact h
          | some majorExpr =>
            simp only [hm] at h ⊢
            cases hw : whnfCore env mode f1' majorExpr [] with
            | none => simp only [hw] at h; contradiction
            | some majorWhnf =>
              simp only [hw] at h; rw [ih f2' majorExpr [] majorWhnf hw hf]; simp only []
              cases ht : tryRecStep env rinfo (peelAppsAux e sp).2 (peelAppsAux majorWhnf []).1 (peelAppsAux majorWhnf []).2 with
              | none => simp only [ht] at h ⊢; exact h
              | some p => simp only [ht] at h ⊢; exact ih f2' p.1 p.2 v h hf
        | none =>
          simp only [hr] at h ⊢
          cases hd : env.defs name with
          | none => simp only [hd] at h ⊢; exact h
          | some d =>
            simp only [hd] at h ⊢
            cases huf : shouldUnfold mode d.hint <;> simp only [huf] at h ⊢
            · exact h
            · exact ih f2' d.val _ v h hf

theorem whnf_fuel_mono (env : Env) (mode : TransparencyMode) (f1 f2 : Nat) (e v : Expr)
    (h : whnf env mode f1 e = some v) (hle : f1 ≤ f2) :
    whnf env mode f2 e = some v :=
  whnfCore_fuel_mono env mode f1 f2 e [] v h hle

private theorem whnfCore_idempotent (env : Env) (mode : TransparencyMode) :
    ∀ f1 f2 e sp v, whnfCore env mode f1 e sp = some v → f1 ≤ f2 → whnfCore env mode f2 v [] = some v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h _; simp [whnfCore] at h
  | succ f1' ih =>
    intro f2 e sp v h hle
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hf : f1' ≤ f2' := by omega
      have hsucc : f1' ≤ f2' + 1 := Nat.le_trans hf (Nat.le_succ _)
      simp only [whnfCore] at h
      cases hhd : (peelAppsAux e sp).1 with
      | app f a => exact absurd hhd (peelAppsAux_not_app e sp f a)
      | bvar _ | fvar _ | sort _ | forallE _ _ =>
        simp only [hhd] at h; cases h
        simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil]
      | mdata inner => simp only [hhd] at h; exact ih (f2' + 1) inner _ v h hsucc
      | letE val body => simp only [hhd] at h; exact ih (f2' + 1) (subst0 val body) _ v h hsucc
      | lam body =>
        simp only [hhd] at h
        cases hsp : (peelAppsAux e sp).2 with
        | nil => simp only [hsp] at h; cases h; simp only [whnfCore, mkApps, peelAppsAux]
        | cons arg rest => simp only [hsp] at h; exact ih (f2' + 1) (subst0 arg body) rest v h hsucc
      | proj structId fieldIdx scrut =>
        simp only [hhd] at h
        cases hsc : whnfCore env mode f1' scrut [] with
        | none => simp only [hsc] at h; contradiction
        | some sWhnf =>
          simp only [hsc] at h
          cases hex : extractProjField env structId fieldIdx (peelAppsAux sWhnf []).1 (peelAppsAux sWhnf []).2 with
          | some fv => simp only [hex] at h; exact ih (f2' + 1) fv _ v h hsucc
          | none =>
            simp only [hex] at h; cases h
            have ihS := ih f2' scrut [] sWhnf hsc hf
            simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil, ihS, hex]
      | const name =>
        simp only [hhd] at h
        cases hr : env.recs name with
        | some rinfo =>
          simp only [hr] at h
          cases hm : (peelAppsAux e sp).2[rinfo.numParams + rinfo.numMotives + rinfo.numMinors + rinfo.numIndices]? with
          | none => simp only [hm] at h; cases h; simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil, hr, hm]
          | some majorExpr =>
            simp only [hm] at h
            cases hw : whnfCore env mode f1' majorExpr [] with
            | none => simp only [hw] at h; contradiction
            | some majorWhnf =>
              simp only [hw] at h
              cases ht : tryRecStep env rinfo (peelAppsAux e sp).2 (peelAppsAux majorWhnf []).1 (peelAppsAux majorWhnf []).2 with
              | some p => simp only [ht] at h; exact ih (f2' + 1) p.1 p.2 v h hsucc
              | none =>
                simp only [ht] at h; cases h
                have hmono := whnfCore_fuel_mono env mode f1' f2' majorExpr [] majorWhnf hw hf
                simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil, hr, hm, hmono, ht]
        | none =>
          simp only [hr] at h
          cases hd : env.defs name with
          | none => simp only [hd] at h; cases h; simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil, hr, hd]
          | some d =>
            simp only [hd] at h
            cases huf : shouldUnfold mode d.hint <;> simp only [huf] at h
            · cases h; simp only [whnfCore, peelAppsAux_mkApps, peelAppsAux, List.append_nil, hr, hd, huf]; rfl
            · exact ih (f2' + 1) d.val _ v h hsucc

theorem whnf_idempotent (env : Env) (mode : TransparencyMode) (f1 f2 : Nat) (e v : Expr)
    (h : whnf env mode f1 e = some v) (hle : f1 ≤ f2) :
    whnf env mode f2 v = some v :=
  whnfCore_idempotent env mode f1 f2 e [] v h hle

theorem whnf_beta_zeta_reduce (env : Env) (mode : TransparencyMode) (fuel : Nat) (body arg val : Expr) :
    whnf env mode (fuel + 1) (.app (.lam body) arg) = whnf env mode fuel (subst0 arg body) ∧
    whnf env mode (fuel + 1) (.letE val body) = whnf env mode fuel (subst0 val body) := by
  constructor <;> simp [whnf, whnfCore, peelAppsAux]

end LeanNative.GPU.Meta.Whnf
