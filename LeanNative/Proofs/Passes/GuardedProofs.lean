import LeanNative.Transform.Guarded
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Guarded replacement is sound (`LeanNative.Proofs.Passes.GuardedProofs`)

`Runs` says that a test ends, leaves the heap alone (so also every reference count) and calls only shims
that do the same: this is the purity a test needs.

* `guarded_ok`: the outcome of the test may choose between two correct continuations.
* `guarded_iff`: if `g` true implies that `Q` and `P` meet the same postconditions out of a class `K`, then
  `if g then Q else P` and `P` meet the same postconditions out of `K`. A postcondition speaks about the
  value and the whole heap: with every postcondition in `K` this is equality of result, memory, reference
  counts and calls to the outside; with `K := ObsClosed roots` it is equality up to addresses.
* `omniEval_frame`: a program does not notice variables that it never reads.
-/

namespace LeanNative.Proofs.Passes.Guarded
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.Guarded
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

variable {t : ProgEnv} {e e' : VarEnv} {ks : JPEnv} {h : Heap} {ts : List Instr} {g x : VarId}
  {fast slow k : Code} {Q : Val → Heap → Prop} {T T' : VarEnv → Prop}

/-- Every run of `ts` from `e` ends, in the heap `h` where it began, with variables that satisfy `T`. -/
def Runs (t : ProgEnv) (h : Heap) (T : VarEnv → Prop) : List Instr → VarEnv → Prop
  | [], e => T e
  | .lit d _ l :: ts, e => Runs t h T ts (e.bind d (evalLit l))
  | .op d _ o xs :: ts, e => ∃ vs v, xs.mapM e.lookup? = some vs ∧ evalPrimOp o vs h = some v ∧ Runs t h T ts (e.bind d v)
  | .read d _ f xs :: ts, e => ∃ vs v, xs.mapM e.lookup? = some vs ∧ t.decls.find? (·.name == f) = none ∧
      (∀ q : Val → Heap → Prop, q v h → t.extCall f vs h q) ∧ Runs t h T ts (e.bind d v)

theorem wrap_ok : ∀ {ts : List Instr} {e : VarEnv}, Runs t h (fun e' => OmniEval t e' ks h k Q) ts e →
    OmniEval t e ks h (wrap ts k) Q
  | [], _, r => r
  | .lit .. :: _, _, r => .letLit (wrap_ok r)
  | .op .. :: _, _, ⟨_, _, ha, hv, r⟩ => .letOp ha hv (wrap_ok r)
  | .read .. :: _, _, ⟨_, v, ha, hf, hx, r⟩ =>
    .callExtern (Qmid := fun w h' => w = v ∧ h' = h) ha hf (hx _ ⟨rfl, rfl⟩) fun _ _ ⟨hw, hh⟩ => hw ▸ hh ▸ wrap_ok r

theorem Runs.mono (hT : ∀ e', T e' → T' e') : ∀ {ts : List Instr} {e : VarEnv}, Runs t h T ts e → Runs t h T' ts e
  | [], _, r => hT _ r
  | .lit .. :: ts, _, r => Runs.mono hT (ts := ts) r
  | .op .. :: _, _, ⟨vs, v, ha, hv, r⟩ => ⟨vs, v, ha, hv, r.mono hT⟩
  | .read .. :: _, _, ⟨vs, v, ha, hf, hx, r⟩ => ⟨vs, v, ha, hf, hx, r.mono hT⟩

/-- A test runs in one way, so a run of the wrapped program passes through it. -/
theorem wrap_inv (hd : ExternDet t) (hs : ExternSerial t) : ∀ {ts : List Instr} {e : VarEnv},
    Runs t h T ts e → OmniEval t e ks h (wrap ts k) Q → ∃ e', T e' ∧ OmniEval t e' ks h k Q
  | [], _, r, he => ⟨_, r, he⟩
  | .lit .. :: ts, _, r, he => by cases he with | letLit he => exact wrap_inv hd hs (ts := ts) r he
  | .op .. :: _, _, ⟨_, _, ha, hv, r⟩, he => by
    cases he with
    | letOp ha' hv' he =>
      rw [ha] at ha'; cases ha'
      rw [hv] at hv'; cases hv'
      exact wrap_inv hd hs r he
  | .read .. :: _, _, ⟨_, v, ha, hf, hx, r⟩, he => by
    cases he with
    | callInternal _ hf' => rw [hf] at hf'; cases hf'
    | callExtern ha' _ hq he =>
      rw [ha] at ha'; cases ha'
      obtain ⟨w, h', hw, hv, hh⟩ := hs _ _ _ _ (hd _ _ _ _ _ hq (hx (fun w h' => w = v ∧ h' = h) ⟨rfl, rfl⟩))
      exact wrap_inv hd hs r (hh ▸ hv ▸ he _ _ hw)

/-- A test changes only the variables it names. -/
theorem Runs.frame : ∀ {ts : List Instr} {e : VarEnv}, Runs t h T ts e →
    Runs t h (fun e' => T e' ∧ ∀ x, (∀ s ∈ ts, x ≠ s.dst) → e'.lookup? x = e.lookup? x) ts e
  | [], _, r => ⟨r, fun _ _ => rfl⟩
  | s :: ts, e, r => by
    have step : ∀ {v}, Runs t h T ts (e.bind s.dst v) →
        Runs t h (fun e' => T e' ∧ ∀ x, (∀ s' ∈ s :: ts, x ≠ s'.dst) → e'.lookup? x = e.lookup? x) ts (e.bind s.dst v) :=
      fun r => r.frame.mono fun e' ⟨h1, h2⟩ => ⟨h1, fun x hx => by
        rw [h2 x fun s' hs' => hx s' (List.mem_cons_of_mem _ hs'), lookup_bind]
        exact ite_eq_right_iff.mpr fun h => absurd h (hx s List.mem_cons_self)⟩
    cases s with
    | lit => exact step r
    | op => obtain ⟨vs, v, ha, hv, r⟩ := r; exact ⟨vs, v, ha, hv, step r⟩
    | read => obtain ⟨vs, v, ha, hf, hx, r⟩ := r; exact ⟨vs, v, ha, hf, hx, step r⟩

/-- The byte that a test leaves. -/
abbrev byte (b : Bool) : Val := .word .i8 (if b then 1 else 0)

/-- **Guard soundness.** The outcome may choose between two continuations that are both correct. -/
theorem guarded_ok (r : Runs t h (fun e' => ∃ b, e'.lookup? g = some (byte b) ∧
      (b = true → OmniEval t e' ks h fast Q) ∧ (b = false → OmniEval t e' ks h slow Q)) ts e) :
    OmniEval t e ks h (guarded ts g fast slow) Q :=
  wrap_ok <| r.mono fun e' ⟨b, hg, hf, hs⟩ => by
    cases b with
    | true => exact .cases hg rfl (hf rfl)
    | false => exact .cases hg rfl (hs rfl)

/-! ## Unread variables -/

/-- The environments agree on every variable that `c` reads. -/
def Same (c : Code) (e e' : VarEnv) : Prop := ∀ x, c.usesVar x = true → e.lookup? x = e'.lookup? x

mutual
def JSame : JPEntry → JPEntry → Prop
  | .mk i ps ce cj b, .mk i' ps' ce' cj' b' => i = i' ∧ ps = ps' ∧ b = b' ∧ JsSame cj cj' ∧
      ∀ x, ps.any (·.id == x) = false → b.usesVar x = true → ce.lookup? x = ce'.lookup? x
def JsSame : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => JSame a b ∧ JsSame r s
  | _, _ => False
end

mutual
theorem JSame.refl : ∀ a, JSame a a
  | .mk _ _ _ cj _ => by unfold JSame; exact ⟨rfl, rfl, rfl, JsSame.refl cj, fun _ _ _ => rfl⟩
theorem JsSame.refl : ∀ l, JsSame l l
  | [] => by unfold JsSame; trivial
  | a :: r => by unfold JsSame; exact ⟨JSame.refl a, JsSame.refl r⟩
end

theorem JSame.id_eq : ∀ {a b : JPEntry}, JSame a b → a.id = b.id
  | .mk .., .mk .., h => by unfold JSame at h; exact h.1

theorem JsSame.filter (i : JoinPointId) : ∀ {l l' : List JPEntry}, JsSame l l' →
    JsSame (l.filter fun e => e.id != i) (l'.filter fun e => e.id != i)
  | [], [], h => h
  | a :: r, b :: s, h => by
    unfold JsSame at h
    simp only [List.filter_cons, h.1.id_eq]
    split
    · unfold JsSame; exact ⟨h.1, h.2.filter i⟩
    · exact h.2.filter i
  | [], _ :: _, h | _ :: _, [], h => by unfold JsSame at h; exact h.elim

theorem JsSame.find (i : JoinPointId) : ∀ {l l' : List JPEntry} {a : JPEntry}, JsSame l l' →
    l.find? (fun e => e.id == i) = some a → ∃ b, l'.find? (fun e => e.id == i) = some b ∧ JSame a b
  | [], _, _, _, hf => by simp at hf
  | a :: r, b :: s, _, h, hf => by
    unfold JsSame at h
    rw [List.find?_cons] at hf ⊢
    rw [← h.1.id_eq]
    split at hf
    · cases hf; exact ⟨b, rfl, h.1⟩
    · exact h.2.find i hf
  | _ :: _, [], _, h, _ => by unfold JsSame at h; exact h.elim

theorem mapM_eq {α β : Type} {f f' : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = f' x) → xs.mapM f = xs.mapM f'
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self, mapM_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mapM_same : ∀ {xs : List VarId}, (∀ x ∈ xs, e.lookup? x = e'.lookup? x) →
    xs.mapM e'.lookup? = xs.mapM e.lookup? := fun h => mapM_eq fun x hx => (h x hx).symm

theorem bind_same {d y : VarId} (v : Val) (h : y ≠ d → e.lookup? y = e'.lookup? y) :
    (e.bind d v).lookup? y = (e'.bind d v).lookup? y := by
  rw [lookup_bind, lookup_bind]; split
  · rfl
  · rename_i hne; exact h hne

theorem params_same : ∀ {ps : List Param} {vs : List Val} {e e' e1 : VarEnv}, bindParamList ps vs e = some e1 →
    ∃ e2, bindParamList ps vs e' = some e2 ∧
      ∀ y, (ps.any (·.id == y) = false → e.lookup? y = e'.lookup? y) → e1.lookup? y = e2.lookup? y
  | [], [], _, _, _, h => by cases h; exact ⟨_, rfl, fun y hy => hy rfl⟩
  | p :: ps, v :: vs, e, e', e1, h => by
    obtain ⟨e2, h1, h2⟩ := params_same (ps := ps) (vs := vs) (e' := e'.bind p.id v) h
    refine ⟨e2, h1, fun y hy => h2 y fun hn => bind_same v fun hne => hy ?_⟩
    simp only [List.any_cons, hn, Bool.or_false, beq_eq_false_iff_ne]
    exact fun h => hne h.symm
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by cases h

theorem fold_same : ∀ {ds : List VarId} {vs : List Val} {e e' : VarEnv} {y : VarId}, ds.length = vs.length →
    (y ∉ ds → e.lookup? y = e'.lookup? y) →
    ((ds.zip vs).foldl (fun e (x, v) => e.bind x v) e).lookup? y =
      ((ds.zip vs).foldl (fun e (x, v) => e.bind x v) e').lookup? y
  | [], [], _, _, _, _, h => h (by simp)
  | d :: ds, v :: vs, _, _, _, hl, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact fold_same (by simpa using hl) fun hn => bind_same v fun hne => h (by simp [hne, hn])
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl

theorem match_same {s : Val} : ∀ {as : List (Alt Code)} {df : Option Code} {e1 : VarEnv} {b : Code},
    matchCases s h e as df = some (e1, b) →
    (∀ x, (Code.usesVarAltList x as || (match df with | some d => d.usesVar x | none => false)) = true →
      e.lookup? x = e'.lookup? x) →
    ∃ e2, matchCases s h e' as df = some (e2, b) ∧ Same b e1 e2
  | [], none, _, _, hm, _ => by simp [matchCases] at hm
  | [], some d, _, _, hm, hs => by
    simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm ⊢
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨e', ⟨rfl, rfl⟩, fun x hx => hs x (by simp [hx])⟩
  | .litAlt l c :: as, df, e1, b, hm, hs => by
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hc
      cases hm
      exact ⟨e', by simp [hc], fun x hx => hs x (by simp [Code.usesVarAltList, Code.usesVarAlt, hx])⟩
    · rename_i hc
      obtain ⟨e2, h1, h2⟩ := match_same hm fun x hx => hs x (by
        simp only [Code.usesVarAltList, Bool.or_assoc]; rw [hx, Bool.or_true])
      exact ⟨e2, by simp [hc, h1], h2⟩
  | .ctorAlt tag ob sb c :: as, df, e1, b, hm, hs => by
    have rest : matchCases s h e as df = some (e1, b) → ∃ e2, matchCases s h e' as df = some (e2, b) ∧ Same b e1 e2 :=
      fun hm => match_same hm fun x hx => hs x (by
        simp only [Code.usesVarAltList, Bool.or_assoc]; rw [hx, Bool.or_true])
    have own : ∀ x, x ∉ ob → x ∉ sb.map Prod.fst → c.usesVar x = true → e.lookup? x = e'.lookup? x :=
      fun x h1 h2 hx => hs x (by
        have : sb.any (·.1 == x) = false := List.any_eq_false.mpr fun p hp he =>
          h2 (List.mem_map.mpr ⟨p, hp, eq_of_beq he⟩)
        simp [Code.usesVarAltList, Code.usesVarAlt, this, h1, hx])
    cases s with
    | word | unit => simp [matchCases] at hm
    | imm n =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hc
        cases hm
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨⟨h1, rfl⟩, rfl⟩ := hc
        exact ⟨e', by simp [h1], fun x hx => own x (by simp) (by simp) hx⟩
      · rename_i hc
        obtain ⟨e2, h1, h2⟩ := rest hm
        exact ⟨e2, by rw [ite_eq_right hc]; exact h1, h2⟩
    | ptr a =>
      simp only [matchCases] at hm ⊢
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · rename_i ht
          simp only [ht, ↓reduceIte]
          split at hm
          · rename_i hc
            cases hm
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
            obtain ⟨rfl, rfl⟩ := hc
            exact ⟨e', by simp, fun x hx => own x (by simp) (by simp) hx⟩
          · rename_i hc
            split at hm
            · rename_i hl
              cases hm
              simp only [hc, hl, ↓reduceIte]
              refine ⟨_, rfl, fun x hx => ?_⟩
              simp only [Bool.and_eq_true] at hl
              have hl2 := List.length_eq_of_beq hl.2
              refine fold_same (by simpa using hl2) fun h2 => fold_same (eq_of_beq hl.1) fun h1 => own x h1 h2 hx
            · cases hm
        · rename_i ht
          obtain ⟨e2, h1, h2⟩ := rest hm
          exact ⟨e2, by simp only [ht]; exact h1, h2⟩

theorem guard_same : ∀ {c : GuardCond}, (∀ x ∈ c.readVars, e.lookup? x = e'.lookup? x) → evalGuard c e' h = evalGuard c e h
  | .constBool _, _ => rfl
  | .varTrue v, hs | .nonZero _ v, hs | .hasTag v _, hs | .isUniqueObj v, hs => by
    simp only [evalGuard, hs v (by simp [GuardCond.readVars])]
  | .wordEq _ a b, hs | .wordUlt _ a b, hs | .ptrDisjoint a b, hs => by
    simp only [evalGuard, hs a (by simp [GuardCond.readVars]), hs b (by simp [GuardCond.readVars])]
  | .conj a b, hs => by
    simp only [evalGuard, guard_same (c := a) fun x hx => hs x (by simp [GuardCond.readVars, hx]),
      guard_same (c := b) fun x hx => hs x (by simp [GuardCond.readVars, hx])]

/-- A program does not notice variables that it never reads. -/
theorem omniEval_frame {c : Code} (he : OmniEval t e ks h c Q) :
    ∀ {e' : VarEnv} {ks' : JPEnv}, Same c e e' → JsSame ks ks' → OmniEval t e' ks' h c Q := by
  have after : ∀ {d : VarId} {k : Code} {e e' : VarEnv} (v : Val),
      (∀ x, (if d == x then false else k.usesVar x) = true → e.lookup? x = e'.lookup? x) →
      Same k (e.bind d v) (e'.bind d v) := fun v hs x hx => bind_same v fun hne => hs x (by
        rw [ite_eq_right (by simpa using fun h => hne h.symm)]; exact hx)
  induction he with
  | ret hl hw hq => intro e' _ hs _; exact .ret ((hs _ (by simp [Code.usesVar])).symm.trans hl) hw hq
  | letLit _ ih => intro e' _ hs hj; exact .letLit (ih (after _ fun x hx => hs x (by simpa [Code.usesVar] using hx)) hj)
  | letOp ha hv _ ih =>
    intro e' _ hs hj
    refine .letOp ?_ hv (ih (after _ fun x hx => hs x ?_) hj)
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · simp only [Code.usesVar]; rw [hx, Bool.or_true]
  | alloc ha hsc hv _ ih =>
    intro e' _ hs hj
    refine .alloc (objVals := _) (scPairs := _) ?_ ?_ hv (ih (after _ fun x hx => hs x ?_) hj)
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · refine (mapM_eq fun p hp => ?_).trans hsc
      obtain ⟨y, s⟩ := p
      have : ∀ l : List (VarId × ScalarTy), (y, s) ∈ l → l.any (·.1 == y) = true := fun l hl => List.any_eq_true.mpr ⟨_, hl, by simp⟩
      simp only [hs y (by simp only [Code.usesVar, this _ hp, Bool.or_true, Bool.true_or])]
    · simp only [Code.usesVar]; rw [hx, Bool.or_true]
  | reuse hsl ha hsc hv _ ih =>
    intro e' _ hs hj
    refine .reuse (objVals := _) (scPairs := _) ((hs _ (by simp [Code.usesVar])).symm.trans hsl) ?_ ?_ hv (ih (after _ fun x hx => hs x ?_) hj)
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · refine (mapM_eq fun p hp => ?_).trans hsc
      obtain ⟨y, s⟩ := p
      have : ∀ l : List (VarId × ScalarTy), (y, s) ∈ l → l.any (·.1 == y) = true := fun l hl => List.any_eq_true.mpr ⟨_, hl, by simp⟩
      simp only [hs y (by simp only [Code.usesVar, this _ hp, Bool.or_true, Bool.true_or])]
    · simp only [Code.usesVar]; rw [hx, Bool.or_true]
  | rcInc hl hr _ ih =>
    intro e' _ hs hj
    exact .rcInc ((hs _ (by simp [Code.usesVar])).symm.trans hl) hr (ih (fun x hx => hs x (by simp [Code.usesVar, hx])) hj)
  | rcDec hl hr _ ih =>
    intro e' _ hs hj
    exact .rcDec ((hs _ (by simp [Code.usesVar])).symm.trans hl) hr (ih (fun x hx => hs x (by simp [Code.usesVar, hx])) hj)
  | callInternal ha hf hb hbody _ _ ih =>
    intro e' _ hs hj
    refine .callInternal ?_ hf hb hbody fun v hm hq => ih v hm hq (after _ fun x hx => hs x ?_) hj
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · simp only [Code.usesVar]; rw [hx, Bool.or_true]
  | callExtern ha hf hx _ ih =>
    intro e' _ hs hj
    refine .callExtern ?_ hf hx fun v hm hq => ih v hm hq (after _ fun x hx => hs x ?_) hj
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · simp only [Code.usesVar]; rw [hx, Bool.or_true]
  | cases hl hm _ ih =>
    intro e' _ hs hj
    obtain ⟨e2, h1, h2⟩ := match_same (e' := e') hm fun x hx => hs x (by
      unfold Code.usesVar; rw [Bool.or_assoc]; exact Bool.or_eq_true_iff.mpr (.inr hx))
    exact .cases ((hs _ (by unfold Code.usesVar; simp only [beq_self_eq_true, Bool.true_or])).symm.trans hl) h1 (ih h2 hj)
  | jp _ ih =>
    intro e' _ hs hj
    refine .jp (ih (fun x hx => hs x (by simp [Code.usesVar, hx])) ?_)
    unfold JsSame JSame
    exact ⟨⟨rfl, rfl, rfl, hj, fun x h1 h2 => hs x (by simp only [Code.usesVar, h1, h2]; rfl)⟩, hj.filter _⟩
  | jmp ha hf hb _ ih =>
    intro e' _ hs hj
    obtain ⟨⟨i, ps, ce, cj, b⟩, hf', hb'⟩ := hj.find _ hf
    unfold JSame at hb'
    obtain ⟨rfl, rfl, rfl, hcj, hce⟩ := hb'
    obtain ⟨e2, h1, h2⟩ := params_same (e' := ce) hb
    refine .jmp ?_ hf' h1 (ih (fun x hx => h2 x fun hn => hce x hn hx) ?_)
    · rw [mapM_same (e := _) fun x hx => hs x ?_]; exact ha
      simp [Code.usesVar, hx]
    · unfold JsSame JSame
      exact ⟨⟨rfl, rfl, rfl, hcj, hce⟩, hcj.filter _⟩
  | guardTrue hg _ ih =>
    intro e' _ hs hj
    exact .guardTrue ((guard_same fun x hx => hs x (by simp [Code.usesVar, hx])).trans hg)
      (ih (fun x hx => hs x (by simp [Code.usesVar, hx])) hj)
  | guardFalse hg _ ih =>
    intro e' _ hs hj
    exact .guardFalse ((guard_same fun x hx => hs x (by simp [Code.usesVar, hx])).trans hg)
      (ih (fun x hx => hs x (by simp [Code.usesVar, hx])) hj)

/-! ## The theorem -/

theorem same_of_fresh (hn : fresh ts slow = true)
    (hs : ∀ x, (∀ s ∈ ts, x ≠ s.dst) → e'.lookup? x = e.lookup? x) : Same slow e' e := fun x hx =>
  hs x fun s hm eq => by
    have := List.all_eq_true.mp hn s hm
    rw [← eq, hx] at this; cases this

/-- **Guarded replacement.** `slow` is the program `P` and `fast` is `Q`, which may use what the test
    computed. Where the test is true they meet the same postconditions of `K`; then so do
    `if g then Q else P` and `P`. -/
theorem guarded_iff (K : (Val → Heap → Prop) → Prop) (hd : ExternDet t) (hs : ExternSerial t)
    (hn : fresh ts slow = true)
    (r : Runs t h (fun e' => ∃ b, e'.lookup? g = some (byte b) ∧
      (b = true → ∀ Q, K Q → (OmniEval t e' ks h fast Q ↔ OmniEval t e ks h slow Q))) ts e) :
    ∀ Q, K Q → (OmniEval t e ks h (guarded ts g fast slow) Q ↔ OmniEval t e ks h slow Q) := by
  intro Q hK
  constructor
  · intro he
    obtain ⟨e', ⟨⟨b, hg, hf⟩, hx⟩, he⟩ := wrap_inv hd hs r.frame he
    cases he with
    | cases hl hm he =>
      rw [hg] at hl; cases hl
      cases b with
      | true => cases hm; exact (hf rfl Q hK).mp he
      | false => cases hm; exact omniEval_frame he (same_of_fresh hn hx) (.refl _)
  · intro he
    refine guarded_ok (r.frame.mono fun e' ⟨⟨b, hg, hf⟩, hx⟩ => ⟨b, hg, fun hb => (hf hb Q hK).mpr he, fun _ => ?_⟩)
    exact omniEval_frame he (fun x hx' => (same_of_fresh hn hx x hx').symm) (.refl _)

/-- The direction a compiler pass needs, with no assumption on the outside. -/
theorem replace_ok {price : String → Nat} {budget : Nat} (he : OmniEval t e ks h slow Q)
    (r : fresh ts slow = true → Runs t h (fun e' => ∃ b, e'.lookup? g = some (byte b) ∧
      (b = true → OmniEval t e' ks h fast Q)) ts e) :
    OmniEval t e ks h (replace price budget ts g fast slow) Q := by
  unfold replace
  split
  · rename_i hc
    have hn := (Bool.and_eq_true _ _ ▸ hc).2
    exact guarded_ok ((r hn).frame.mono fun e' ⟨⟨b, hg, hf⟩, hx⟩ => ⟨b, hg, hf, fun _ =>
      omniEval_frame he (fun x hx' => (same_of_fresh hn hx x hx').symm) (.refl _)⟩)
  · exact he

end LeanNative.Proofs.Passes.Guarded
