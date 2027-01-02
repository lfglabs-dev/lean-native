/-!
# Opt-in GPU `MetaM` Miller Pattern Unification (`LeanNative.GPU.Meta.MillerUnify`)

Defines stage-1 Miller flex-rigid pattern spine validation (distinct local-context
`fvar`s), fuel-bounded occurs-check and scope validation, `fvar` abstraction,
and kernel-proved spine uniqueness, occurs-check soundness, and metavariable
assignment acyclicity preservation theorems.
-/

namespace LeanNative.GPU.Meta.MillerUnify

inductive Expr where
  | bvar (idx : Nat) | fvar (id : Nat) | mvar (id : Nat) | sort (lvl : Nat) | const (name : Nat)
  | app (fn arg : Expr) | lam (dom body : Expr) | forallE (dom body : Expr) | letE (ty val body : Expr)
  deriving Repr, DecidableEq, Inhabited, BEq

structure MVarSlot where
  lctx : List Nat
  assignment : Option Expr := none
  deriving Repr, DecidableEq, Inhabited, BEq

abbrev MVarEnv := Nat → Option MVarSlot

def derefMVar (env : MVarEnv) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, .mvar id =>
    match env id with
    | some s => match s.assignment with | some v => derefMVar env fuel v | none => .mvar id
    | none => .mvar id
  | _ + 1, e => e

def peelSpineAux : Expr → List Expr → Expr × List Expr
  | .app fn arg, sp => peelSpineAux fn (arg :: sp)
  | h, sp => (h, sp)

def peelSpine (e : Expr) : Expr × List Expr := peelSpineAux e []

def validateSpineAux (env : MVarEnv) (fuel : Nat) (lctx : List Nat) :
    List Expr → List Nat → Option (List Nat)
  | [], _ => some []
  | arg :: rest, seen =>
    match derefMVar env fuel arg with
    | .fvar fv =>
      if lctx.contains fv && !seen.contains fv then
        match validateSpineAux env fuel lctx rest (fv :: seen) with
        | some restFvs => some (fv :: restFvs)
        | none => none
      else none
    | _ => none

def validateMillerSpine (env : MVarEnv) (fuel : Nat) (lctx : List Nat) (args : List Expr) : Option (List Nat) :=
  validateSpineAux env fuel lctx args []

def mentionsMVar : Expr → Nat → Bool
  | .mvar id, m => id == m
  | .app f a, m => mentionsMVar f m || mentionsMVar a m
  | .lam d b, m | .forallE d b, m => mentionsMVar d m || mentionsMVar b m
  | .letE t v b, m => mentionsMVar t m || mentionsMVar v m || mentionsMVar b m
  | _, _ => false

def occursMVar (env : MVarEnv) : Nat → Nat → Expr → Bool
  | 0, _, _ => true
  | fuel + 1, target, e =>
    match e with
    | .mvar id =>
      if id == target then true
      else match env id with
        | some s => match s.assignment with | some v => occursMVar env fuel target v | none => false
        | none => false
    | .app f a => occursMVar env fuel target f || occursMVar env fuel target a
    | .lam d b | .forallE d b => occursMVar env fuel target d || occursMVar env fuel target b
    | .letE t v b => occursMVar env fuel target t || occursMVar env fuel target v || occursMVar env fuel target b
    | _ => false

def inScope (allowed : List Nat) : Expr → Bool
  | .fvar id => allowed.contains id
  | .app f a => inScope allowed f && inScope allowed a
  | .lam d b | .forallE d b => inScope allowed d && inScope allowed b
  | .letE t v b => inScope allowed t && inScope allowed v && inScope allowed b
  | _ => true

def abstractFVar (fv depth : Nat) : Expr → Expr
  | .fvar id => if id == fv then .bvar depth else .fvar id
  | .app f a => .app (abstractFVar fv depth f) (abstractFVar fv depth a)
  | .lam d b => .lam (abstractFVar fv depth d) (abstractFVar fv (depth + 1) b)
  | .forallE d b => .forallE (abstractFVar fv depth d) (abstractFVar fv (depth + 1) b)
  | .letE t v b => .letE (abstractFVar fv depth t) (abstractFVar fv depth v) (abstractFVar fv (depth + 1) b)
  | e => e

def abstractSpineRev : List Nat → Nat → Expr → Expr
  | [], _, body => body
  | fv :: rest, depth, body => abstractSpineRev rest (depth + 1) (abstractFVar fv depth body)

def wrapLams : Nat → Expr → Expr
  | 0, body => body
  | n + 1, body => wrapLams n (.lam (.sort 0) body)

def assignMVar (env : MVarEnv) (m : Nat) (sol : Expr) : MVarEnv :=
  fun k => if k = m then some { lctx := (env m).elim [] (·.lctx), assignment := some sol } else env k

def tryMiller (env : MVarEnv) (lctx : List Nat) (fuel : Nat) (lhs rhs : Expr) : Option MVarEnv :=
  let (head, args) := peelSpine lhs
  match derefMVar env fuel head with
  | .mvar mvId =>
    match env mvId with
    | some slot =>
      match slot.assignment with
      | some _ => none
      | none =>
        match validateMillerSpine env fuel lctx args with
        | none => none
        | some fvs =>
          if occursMVar env fuel mvId rhs then none
          else if !inScope (slot.lctx ++ fvs) rhs then none
          else some (assignMVar env mvId (wrapLams fvs.length (abstractSpineRev fvs.reverse 0 rhs)))
    | none => none
  | _ => none

inductive Reaches (env : MVarEnv) : Nat → Nat → Prop where
  | step (src dst : Nat) (s : MVarSlot) (v : Expr) :
      env src = some s → s.assignment = some v → mentionsMVar v dst = true → Reaches env src dst
  | trans (src mid dst : Nat) (s : MVarSlot) (v : Expr) :
      env src = some s → s.assignment = some v → mentionsMVar v mid = true → Reaches env mid dst → Reaches env src dst

def Acyclic (env : MVarEnv) : Prop := ∀ x, ¬ Reaches env x x

private theorem validateSpineAux_sound (env : MVarEnv) (fuel : Nat) (lctx : List Nat) :
    ∀ args seen fvs, validateSpineAux env fuel lctx args seen = some fvs →
      fvs.Nodup ∧ (∀ fv ∈ fvs, fv ∈ lctx ∧ fv ∉ seen) ∧ fvs.length = args.length := by
  intro args
  induction args with
  | nil =>
    intro seen fvs h; simp only [validateSpineAux] at h; cases h
    exact ⟨List.nodup_nil, (fun _ hx => by cases hx), rfl⟩
  | cons a rest ih =>
    intro seen fvs h
    simp only [validateSpineAux] at h
    cases hd : derefMVar env fuel a <;> simp only [hd] at h <;> try contradiction
    rename_i fv
    cases hc : (lctx.contains fv && !seen.contains fv) <;> simp only [hc] at h <;> try contradiction
    cases hr : validateSpineAux env fuel lctx rest (fv :: seen) <;> simp only [hr] at h <;> try contradiction
    rename_i restFvs; cases h
    simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hc
    obtain ⟨hnd, hmem, hlen⟩ := ih (fv :: seen) restFvs hr
    have hnot : fv ∉ restFvs := fun hfv => (hmem fv hfv).2 (List.mem_cons_self)
    refine ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_, by simp [hlen]⟩
    intro x hx
    cases hx with
    | head => exact hc
    | tail _ ht =>
      have hx' := hmem x ht
      exact ⟨hx'.1, fun hxs => hx'.2 (List.mem_cons_of_mem fv hxs)⟩

theorem validateMillerSpine_nodup_and_in_lctx (env : MVarEnv) (fuel : Nat) (lctx : List Nat)
    (args : List Expr) (fvs : List Nat) (h : validateMillerSpine env fuel lctx args = some fvs) :
    fvs.Nodup ∧ (∀ fv ∈ fvs, fv ∈ lctx) ∧ fvs.length = args.length := by
  obtain ⟨hnd, hmem, hlen⟩ := validateSpineAux_sound env fuel lctx args [] fvs h
  exact ⟨hnd, fun fv hfv => (hmem fv hfv).1, hlen⟩

private theorem mentionsMVar_abstractFVar (fv depth : Nat) (e : Expr) (m : Nat) :
    mentionsMVar (abstractFVar fv depth e) m = mentionsMVar e m := by
  induction e generalizing depth with
  | fvar _ => simp only [abstractFVar]; split <;> rfl
  | app _ _ ihf iha => simp only [abstractFVar, mentionsMVar, ihf, iha]
  | lam _ _ ihd ihb | forallE _ _ ihd ihb => simp only [abstractFVar, mentionsMVar, ihd, ihb]
  | letE _ _ _ iht ihv ihb => simp only [abstractFVar, mentionsMVar, iht, ihv, ihb]
  | _ => rfl

private theorem mentionsMVar_abstractSpineRev (fvs : List Nat) (depth : Nat) (e : Expr) (m : Nat) :
    mentionsMVar (abstractSpineRev fvs depth e) m = mentionsMVar e m := by
  induction fvs generalizing depth e with
  | nil => rfl
  | cons _ _ ih => simp only [abstractSpineRev, ih, mentionsMVar_abstractFVar]

private theorem mentionsMVar_wrapLams (n : Nat) (e : Expr) (m : Nat) :
    mentionsMVar (wrapLams n e) m = mentionsMVar e m := by
  induction n generalizing e with
  | zero => rfl
  | succ _ ih => simp only [wrapLams, ih, mentionsMVar, Bool.false_or]

private theorem occursMVar_false_mentions (env : MVarEnv) :
    ∀ fuel target e, occursMVar env fuel target e = false →
      ∀ m, mentionsMVar e m = true →
        m ≠ target ∧ (∀ s v, env m = some s → s.assignment = some v → ∃ f', f' < fuel ∧ occursMVar env f' target v = false) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [occursMVar] at h
  | succ f' ih =>
    intro target e h m hm
    cases e with
    | mvar id =>
      simp only [mentionsMVar, beq_iff_eq] at hm; subst hm
      simp only [occursMVar] at h
      cases heq : (id == target) <;> simp only [heq] at h <;> try contradiction
      refine ⟨by intro he; subst he; simp at heq, ?_⟩
      intro s v hs hv; rw [hs] at h; simp only [hv] at h; exact ⟨f', Nat.lt_succ_self f', h⟩
    | app f a =>
      simp only [occursMVar, Bool.or_eq_false_iff] at h
      simp only [mentionsMVar, Bool.or_eq_true] at hm
      cases hm with
      | inl hm1 => obtain ⟨hne, hsub⟩ := ih target f h.1 m hm1; exact ⟨hne, fun s v hs hv => let ⟨k, hk, hk2⟩ := hsub s v hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
      | inr hm2 => obtain ⟨hne, hsub⟩ := ih target a h.2 m hm2; exact ⟨hne, fun s v hs hv => let ⟨k, hk, hk2⟩ := hsub s v hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
    | lam d b | forallE d b =>
      simp only [occursMVar, Bool.or_eq_false_iff] at h
      simp only [mentionsMVar, Bool.or_eq_true] at hm
      cases hm with
      | inl hm1 => obtain ⟨hne, hsub⟩ := ih target d h.1 m hm1; exact ⟨hne, fun s v hs hv => let ⟨k, hk, hk2⟩ := hsub s v hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
      | inr hm2 => obtain ⟨hne, hsub⟩ := ih target b h.2 m hm2; exact ⟨hne, fun s v hs hv => let ⟨k, hk, hk2⟩ := hsub s v hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
    | letE t v b =>
      simp only [occursMVar, Bool.or_eq_false_iff] at h
      simp only [mentionsMVar, Bool.or_eq_true] at hm
      rcases hm with (hm1 | hm2) | hm3
      · obtain ⟨hne, hsub⟩ := ih target t h.1.1 m hm1; exact ⟨hne, fun s vs hs hv => let ⟨k, hk, hk2⟩ := hsub s vs hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
      · obtain ⟨hne, hsub⟩ := ih target v h.1.2 m hm2; exact ⟨hne, fun s vs hs hv => let ⟨k, hk, hk2⟩ := hsub s vs hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
      · obtain ⟨hne, hsub⟩ := ih target b h.2 m hm3; exact ⟨hne, fun s vs hs hv => let ⟨k, hk, hk2⟩ := hsub s vs hs hv; ⟨k, Nat.lt_succ_of_lt hk, hk2⟩⟩
    | _ => simp [mentionsMVar] at hm

private theorem reaches_head_some {env : MVarEnv} {a b : Nat} (hr : Reaches env a b) :
    ∃ s v, env a = some s ∧ s.assignment = some v := by
  cases hr with
  | step _ _ s v hs hv _ => exact ⟨s, v, hs, hv⟩
  | trans _ _ _ s v hs hv _ _ => exact ⟨s, v, hs, hv⟩

private theorem reaches_of_occursMVar_false (env : MVarEnv) (target m : Nat) :
    Reaches env m target → ∀ fuel s v, env m = some s → s.assignment = some v → occursMVar env fuel target v = true := by
  intro hr
  induction hr with
  | step src dst s v hs hv hm =>
    intro fuel s' v' hs' hv'
    rw [hs] at hs'; cases hs'; rw [hv] at hv'; cases hv'
    cases hocc : occursMVar env fuel dst v
    · exact False.elim ((occursMVar_false_mentions env fuel dst v hocc dst hm).1 rfl)
    · rfl
  | trans src mid dst s v hs hv hm hrest ih =>
    intro fuel s' v' hs' hv'
    rw [hs] at hs'; cases hs'; rw [hv] at hv'; cases hv'
    cases hocc : occursMVar env fuel dst v
    · obtain ⟨_, hsub⟩ := occursMVar_false_mentions env fuel dst v hocc mid hm
      obtain ⟨sm, vm, hmid, hmv⟩ := reaches_head_some hrest
      obtain ⟨k, _, hk⟩ := hsub sm vm hmid hmv
      have ht := ih k sm vm hmid hmv
      rw [ht] at hk; contradiction
    · rfl

theorem occursMVar_sound_no_reach (env : MVarEnv) (fuel target : Nat) (e : Expr)
    (h : occursMVar env fuel target e = false) (m : Nat) (hm : mentionsMVar e m = true) :
    m ≠ target ∧ ¬ Reaches env m target := by
  obtain ⟨hne, hsub⟩ := occursMVar_false_mentions env fuel target e h m hm
  refine ⟨hne, fun hr => ?_⟩
  obtain ⟨sm, vm, hsm, hvm⟩ := reaches_head_some hr
  obtain ⟨k, _, hk⟩ := hsub sm vm hsm hvm
  have ht := reaches_of_occursMVar_false env target m hr k sm vm hsm hvm
  rw [ht] at hk; contradiction

private theorem reaches_assign_cases (env : MVarEnv) (m : Nat) (sol : Expr) :
    ∀ a b, Reaches (assignMVar env m sol) a b →
      Reaches env a b ∨ (∃ k, mentionsMVar sol k = true ∧ (k = b ∨ Reaches env k b) ∧ (a = m ∨ Reaches env a m)) := by
  intro a b hr
  induction hr with
  | step src dst s v hs hv hm =>
    simp only [assignMVar] at hs
    split at hs
    · rename_i heq; subst heq; cases hs; cases hv
      exact Or.inr ⟨dst, hm, Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (Reaches.step src dst s v hs hv hm)
  | trans src mid dst s v hs hv hm _ ih =>
    simp only [assignMVar] at hs
    split at hs
    · rename_i heq; subst heq; cases hs; cases hv
      cases ih with
      | inl hrest => exact Or.inr ⟨mid, hm, Or.inr hrest, Or.inl rfl⟩
      | inr hex =>
        obtain ⟨k, hmk, hkb, _⟩ := hex
        exact Or.inr ⟨k, hmk, hkb, Or.inl rfl⟩
    · have hstep : Reaches env src mid := Reaches.step src mid s v hs hv hm
      cases ih with
      | inl hrest => exact Or.inl (Reaches.trans src mid dst s v hs hv hm hrest)
      | inr hex =>
        obtain ⟨k, hmk, hkb, hmid⟩ := hex
        refine Or.inr ⟨k, hmk, hkb, Or.inr ?_⟩
        cases hmid with
        | inl hmEq => subst hmEq; exact hstep
        | inr hmR => exact Reaches.trans src mid m s v hs hv hm hmR

private theorem reaches_trans {env : MVarEnv} {a b c : Nat} :
    Reaches env a b → Reaches env b c → Reaches env a c := by
  intro hab hbc
  induction hab with
  | step s d sl v hs hv hm => exact Reaches.trans s d c sl v hs hv hm hbc
  | trans s m d sl v hs hv hm _ ih => exact Reaches.trans s m c sl v hs hv hm (ih hbc)

theorem tryMiller_preserves_acyclic (env env' : MVarEnv) (lctx : List Nat) (fuel : Nat) (lhs rhs : Expr)
    (hacyc : Acyclic env) (htry : tryMiller env lctx fuel lhs rhs = some env') :
    Acyclic env' := by
  simp only [tryMiller] at htry
  cases hd : derefMVar env fuel (peelSpine lhs).1 <;> simp only [hd] at htry <;> try contradiction
  rename_i mvId
  cases hm : env mvId <;> simp only [hm] at htry <;> try contradiction
  rename_i slot
  cases ha : slot.assignment <;> simp only [ha] at htry <;> try contradiction
  cases hsp : validateMillerSpine env fuel lctx (peelSpine lhs).2 <;> simp only [hsp] at htry <;> try contradiction
  rename_i fvs
  cases hocc : occursMVar env fuel mvId rhs <;> simp only [hocc] at htry <;> try contradiction
  cases hsc : inScope (slot.lctx ++ fvs) rhs <;> simp only [hsc] at htry <;> try contradiction
  cases htry
  intro x hloop
  cases reaches_assign_cases env mvId _ x x hloop with
  | inl hold => exact hacyc x hold
  | inr hex =>
    obtain ⟨k, hmk, hkx, hxm⟩ := hex
    rw [mentionsMVar_wrapLams, mentionsMVar_abstractSpineRev] at hmk
    obtain ⟨hne, hno⟩ := occursMVar_sound_no_reach env fuel mvId rhs hocc k hmk
    cases hkx with
    | inl hkxEq => subst hkxEq; cases hxm with | inl hkm => exact hne hkm | inr hkr => exact hno hkr
    | inr hkxR => cases hxm with | inl hxmEq => subst hxmEq; exact hno hkxR | inr hxmR => exact hno (reaches_trans hkxR hxmR)

end LeanNative.GPU.Meta.MillerUnify
