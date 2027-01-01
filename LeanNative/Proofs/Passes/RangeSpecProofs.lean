import LeanNative.Proofs.Passes.OutlineProofs
import LeanNative.Proofs.Passes.RangeSpecJumps
import LeanNative.Proofs.Passes.ObjTypesProofs

/-!
# `Transform.RangeSpec` refines every module (`LeanNative.Proofs.Passes.RangeSpecProofs`)

`runModule_passSound`: for every planner, the rewritten module refines the original one. The planner
appears as a free variable, so nothing it proposes is trusted.

The simulation goes by induction on the evaluation of the original. A call of the function to itself in
tail position is, in the rewritten code, a jump to the loop header; the header's body is the translated
body of the same function, so the induction hypothesis for the call covers the jump.
-/

namespace LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Analysis.ObjTypes (typed isFnAddr objParams)
open LeanNative.Proofs.Passes.ObjTypes (Rules Objs ObjExt objAdm typed_run)
open LeanNative.Proofs.Ingest (isObjVal)
open LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.RangeFactsProofs
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp)

variable {M : Nat} {e o : VarEnv} {Γ Δ : Facts} {x y z d a b : VarId} {v : Val} {h : Heap}
  {Q : Val → Heap → Prop} {ks : JPEnv} {t : ProgEnv} {ty : LNIRType} {k : Code}

theorem ok_bind {α β : Type} {x : Out α} {f : α → Out β} {r : β} (h : (x >>= f) = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem bound_ok {xs : List VarId} {k : Out Code} {c : Code} (h : bound M xs k = .ok c) :
    xs.all (· < M) = true ∧ k = .ok c := by
  unfold bound at h; split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem wanted_ok {cfg : Cfg} {split : Bool} {ds : List VarId} {ts : List Test} (hw : wanted cfg split Γ ds = ts)
    (hne : ts ≠ []) (hv : ∀ x ∈ ds, ∃ v, e.lookup? x = some v ∧ isObjVal v = true) :
    testsOk cfg.M Γ ts [] = true ∧ ∀ t ∈ ts, Ready e h t := by
  unfold wanted at hw
  dsimp only at hw
  split at hw
  · rename_i hc
    subst hw
    refine ⟨(Bool.and_eq_true _ _ ▸ hc).2, fun t ht => ?_⟩
    obtain ⟨d, hd, hd'⟩ := List.mem_filterMap.mp ht
    obtain ⟨hi, -, rfl⟩ := Option.map_eq_some_iff.mp hd'
    split
    · trivial
    · exact hv d hd
  · exact absurd hw.symm hne

theorem gate_ok (S : Shims t) {cfg : Cfg} {split : Bool} {ds : List VarId} {go : Bool → Facts → Out Code} {c : Code}
    (hg : gate cfg split Γ ds go = .ok c) (i : Inv cfg.M Γ e o h) (hv : ∀ x ∈ ds, ∃ v, e.lookup? x = some v ∧ isObjVal v = true)
    (hgo : ∀ s Γ' c' o', go s Γ' = .ok c' → Inv cfg.M Γ' e o' h → OmniEval t o' ks h c' Q) : OmniEval t o ks h c Q := by
  unfold gate at hg
  split at hg
  · exact hgo _ _ _ _ hg i
  · rename_i t' ts hw
    obtain ⟨hok, hd⟩ := wanted_ok (h := h) hw (by simp) hv
    obtain ⟨f, hf, hg⟩ := ok_bind hg
    obtain ⟨g, hg', hg⟩ := ok_bind hg
    cases hg
    exact branch_ok S i hok hd (fun o' j => hgo _ _ _ _ hf j)
      (fun o' j => hgo _ _ _ _ hg' j)

/-! ## Join points in scope -/

/-- The body of a loop header and the join points in scope where it was bound. -/
abbrev Head := Code × JPEnv

/-- The loop header at the bottom of the rewritten program's join points. Below it may be those of an outer loop. -/
def Base (cfg : Cfg) (J : Head) (ks : JPEnv) : Prop :=
  match cfg.loop with
  | none => ks = []
  | some L => ∃ co below, ks = .mk L.id (keptParams L ++ wordParams cfg.M L.cert) co J.2 J.1 :: below

mutual
/-- A join point and its translation. It was bound under the heap `h₀`, perhaps not the present one. -/
def Entry (cfg : Cfg) (J : Head) : JPEntry → JPEntry → Header → Prop
  | .mk i ps ce cj body, k, H => ∃ co ck body' split Δc Γc h₀,
      k = .mk i (ps ++ wordParams cfg.M H.cert) co ck body' ∧ H.id = i ∧ H.params = ps ∧
      certOk cfg.M ps H.cert = true ∧ loopIs cfg i = false ∧ Inv cfg.M Γc ce co h₀ ∧ Stack cfg J cj ck Δc ∧
      gate cfg split (H.cert ++ (ps.map (·.id)).foldl kill (calm Γc)) (objs ps)
        (fun s Γ => tr cfg s (pushHeader H Δc) Γ body) = .ok body'
def Stack (cfg : Cfg) (J : Head) : List JPEntry → List JPEntry → List Header → Prop
  | [], ks, Δ => Δ = [] ∧ Base cfg J ks
  | j :: js, ks, Δ => ∃ k ks' H Δ', ks = k :: ks' ∧ Δ = H :: Δ' ∧ Entry cfg J j k H ∧ Stack cfg J js ks' Δ'
end

theorem Entry.ids {cfg : Cfg} {J : Head} : ∀ {j k : JPEntry} {H : Header}, Entry cfg J j k H →
    k.id = j.id ∧ H.id = j.id ∧ loopIs cfg j.id = false
  | .mk .., _, _, h => by
    unfold Entry at h
    obtain ⟨_, _, _, _, _, _, _, rfl, h1, _, _, h2, _⟩ := h
    exact ⟨rfl, h1, h2⟩

theorem Base.filter {cfg : Cfg} {J : Head} {i : JoinPointId} (hb : Base cfg J ks) (hi : loopIs cfg i = false) :
    Base cfg J (ks.filter (fun e => e.id != i)) := by
  unfold Base at hb ⊢; unfold loopIs at hi
  split at hb
  · subst hb; rfl
  · rename_i L hL
    obtain ⟨co, below, rfl⟩ := hb
    rw [hL] at hi
    have : (L.id != i) = true := by simpa using hi
    exact ⟨co, below.filter (fun e => e.id != i), List.filter_cons_of_pos (by simpa [JPEntry.id] using this)⟩

theorem Stack.filter {cfg : Cfg} {J : Head} {i : JoinPointId} (hi : loopIs cfg i = false) :
    ∀ {js ks : List JPEntry} {Δ : List Header}, Stack cfg J js ks Δ →
      Stack cfg J (js.filter (fun e => e.id != i)) (ks.filter (fun e => e.id != i)) (Δ.filter (·.id != i))
  | [], ks, Δ, h => by
    unfold Stack at h
    obtain ⟨rfl, hb⟩ := h
    unfold Stack; exact ⟨rfl, hb.filter hi⟩
  | j :: js, ks, Δ, h => by
    unfold Stack at h
    obtain ⟨k, ks', H, Δ', rfl, rfl, hE, hS⟩ := h
    obtain ⟨h1, h2, -⟩ := hE.ids
    have ih := Stack.filter hi hS
    simp only [List.filter_cons, h1, h2]
    split
    · unfold Stack; exact ⟨_, _, _, _, rfl, rfl, hE, ih⟩
    · exact ih

theorem Stack.find {cfg : Cfg} {J : Head} {i : JoinPointId} {j : JPEntry} :
    ∀ {js ks : List JPEntry} {Δ : List Header}, Stack cfg J js ks Δ → js.find? (fun e => e.id == i) = some j →
      ∃ k H, ks.find? (fun e => e.id == i) = some k ∧ Δ.find? (·.id == i) = some H ∧ Entry cfg J j k H
  | [], _, _, _, hf => by cases hf
  | j' :: js, ks, Δ, h, hf => by
    unfold Stack at h
    obtain ⟨k, ks', H, Δ', rfl, rfl, hE, hS⟩ := h
    obtain ⟨h1, h2, -⟩ := hE.ids
    simp only [List.find?_cons, h1, h2] at hf ⊢
    split at hf
    · cases hf; exact ⟨k, H, rfl, rfl, hE⟩
    · exact Stack.find hS hf

theorem Stack.loop {cfg : Cfg} {J : Head} {L : Loop} (hL : cfg.loop = some L) :
    ∀ {js ks : List JPEntry} {Δ : List Header}, Stack cfg J js ks Δ →
      ∃ co, ks.find? (fun e => e.id == L.id) = some (.mk L.id (keptParams L ++ wordParams cfg.M L.cert) co J.2 J.1)
  | [], ks, _, h => by
    unfold Stack Base at h
    rw [hL] at h
    obtain ⟨-, co, below, rfl⟩ := h
    exact ⟨co, by simp [JPEntry.id]⟩
  | j :: js, ks, Δ, h => by
    unfold Stack at h
    obtain ⟨k, ks', H, Δ', rfl, rfl, hE, hS⟩ := h
    obtain ⟨h1, -, h3⟩ := hE.ids
    obtain ⟨co, hco⟩ := Stack.loop hL hS
    refine ⟨co, ?_⟩
    have : (k.id == L.id) = false := by
      unfold loopIs at h3; rw [hL] at h3; rw [h1]
      simp only [beq_eq_false_iff_ne] at h3 ⊢; exact Ne.symm h3
    simp only [List.find?_cons, this, hco]

/-- The tests on entry pass the checks of `trDecl`. -/
def TestsOk (M : Nat) (ts : List Test) (d : Decl) : Prop :=
  testsOk M [] ts [] = true ∧ ts.all (fun
    | .small x _ => (objParams d.params).contains x
    | .field x i _ => (heads d.body).contains (x, i)
    | _ => true) = true

/-- `J` is the body of the loop `L` around `d`: the translated body, or the tests on entry before a jump to the shared fast
    loop, which is in scope, and the slow arm. -/
def LoopBody (cfg : Cfg) (L : Loop) (d : Decl) (J : Head) : Prop :=
  (∃ s, tr cfg s [] L.cert d.body = .ok J.1) ∨
  ∃ (c : Cfg) (F : Loop) (ts : List Test) (fast enter slow : Code), L = F.outer ∧ cfg = c.slow F ∧ F.fn = d.name ∧ F.params = d.params ∧
    certOk c.M d.params F.cert = true ∧ TestsOk c.M ts d ∧ loopOf c true F F.cert d = .ok fast ∧
    jumpLoop c.M (testFacts ts) F.shared (d.params.map (·.id)) = .ok enter ∧
    tr cfg false [] [] d.body = .ok slow ∧ J.1 = branch c.M ts enter slow ∧
    ∃ co cj, J.2.find? (fun e => e.id == F.shared.id) =
      some (.mk F.shared.id (keptParams F.shared ++ wordParams c.M F.cert) co cj fast)

/-- The loop of a configuration is a declaration of the module, and `J` its body. -/
def LoopOk (m : Module) (cfg : Cfg) (J : Head) : Prop :=
  ∀ L, cfg.loop = some L → ∃ d, m.decls.find? (·.name == L.fn) = some d ∧ d.params = L.params ∧
    certOk cfg.M L.params L.cert = true ∧ LoopBody cfg L d J ∧
    (L.dropped.all fun x => (natsOf L.cert).contains x && !J.1.usesVar x) = true

/-! ## Agreement of the remaining reads -/

theorem Inv.guard (i : Inv M Γ e o h) : ∀ {c : GuardCond} {r : Bool}, c.readVars.all (· < M) = true →
    evalGuard c e h = some r → evalGuard c o h = some r := by
  have one : ∀ {x : VarId} {r : Bool} {f : Val → Option Bool}, x < M → (e.lookup? x >>= f) = some r →
      (o.lookup? x >>= f) = some r := by
    intro x r f hx hr
    cases he : e.lookup? x with
    | none => rw [he] at hr; cases hr
    | some v => rw [i.agree x hx v he, ← he]; exact hr
  have two : ∀ {x y : VarId} {r : Bool} {f : Val → Val → Option Bool}, x < M → y < M →
      (e.lookup? x >>= fun u => e.lookup? y >>= f u) = some r → (o.lookup? x >>= fun u => o.lookup? y >>= f u) = some r := by
    intro x y r f hx hy hr
    cases he : e.lookup? x with
    | none => rw [he] at hr; cases hr
    | some v => rw [he] at hr; rw [i.agree x hx v he]; exact one hy hr
  intro c
  induction c with
  | constBool => exact fun _ h => h
  | varTrue => exact fun hM h => one (by simpa [GuardCond.readVars] using hM) h
  | nonZero => exact fun hM h => one (by simpa [GuardCond.readVars] using hM) h
  | hasTag => exact fun hM h => one (by simpa [GuardCond.readVars] using hM) h
  | isUniqueObj => exact fun hM h => one (by simpa [GuardCond.readVars] using hM) h
  | wordEq => intro r hM h; simp [GuardCond.readVars] at hM; exact two hM.1 hM.2 h
  | wordUlt => intro r hM h; simp [GuardCond.readVars] at hM; exact two hM.1 hM.2 h
  | ptrDisjoint => intro r hM h; simp [GuardCond.readVars] at hM; exact two hM.1 hM.2 h
  | conj g1 g2 ih1 ih2 =>
    intro r hM h
    rw [GuardCond.readVars, List.all_append, Bool.and_eq_true] at hM
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b1, h1, b2, h2, h3⟩ := h
    exact ⟨b1, ih1 hM.1 h1, b2, ih2 hM.2 h2, h3⟩

theorem mapM_imp {α β : Type} {f g : α → Option β} : ∀ {xs : List α} {ys : List β},
    (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) → xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => h
  | x :: xs, _, hx, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
    obtain ⟨y, h1, ys, h2, h3⟩ := h
    exact ⟨y, hx x (List.mem_cons_self ..) y h1, ys, mapM_imp (fun z hz => hx z (List.mem_cons_of_mem _ hz)) h2, h3⟩

theorem Inv.scalar (i : Inv M Γ e o h) {β : Type} {f : Val → Option β} {r : β} (hx : x < M)
    (hr : (e.lookup? x >>= f) = some r) : (o.lookup? x >>= f) = some r := by
  cases he : e.lookup? x with
  | none => rw [he] at hr; cases hr
  | some v => rw [i.agree x hx v he, ← he]; exact hr

theorem Inv.binds : ∀ {xs : List VarId} {vs : List Val} {Γ : Facts} {e o : VarEnv}, Inv M Γ e o h → xs.all (· < M) = true →
    xs.length = vs.length → Inv M (xs.foldl kill Γ) ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) e)
      ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) o) h
  | [], [], _, _, _, i, _, _ => i
  | x :: xs, v :: vs, _, _, _, i, h, hl => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Inv.binds (xs := xs) (i.both h.1) h.2 (by simpa using hl)

theorem lit_eq {l : Lit} (hl : (evalLit l.normalized == v) = true) (s : ScalarTy) (w : BitVec 64) (eq : l = .word s w) :
    num v = some (s.clamp w).toNat := by
  subst eq
  cases v <;> simp only [Lit.normalized, evalLit] at hl <;> try (cases hl; done)
  rename_i s' w'
  have : s = s' ∧ s.clamp (s.clamp w) = w' := by
    change (s == s' && s.clamp (s.clamp w) == w') = true at hl
    rw [Bool.and_eq_true] at hl
    exact ⟨beq_ty hl.1, eq_of_beq hl.2⟩
  obtain ⟨rfl, rfl⟩ := this
  simp only [RangeFactsProofs.num, clamp_idem]

theorem Inv.cases (i : Inv M Γ e o h) {cfg : Cfg} (hM : cfg.M = M) {split : Bool} {Δ : List Header} {df df' : Option Code}
    {e' : VarEnv} {br : Code} (he : e.lookup? x = some v) (hd : trOpt cfg split Δ Γ df = .ok df') :
    ∀ {as as' : List (Alt Code)}, trAlts cfg split Δ Γ x as = .ok as' → matchCases v h e as df = some (e', br) →
      ∃ o' Γ' br', matchCases v h o as' df' = some (o', br') ∧ tr cfg split Δ Γ' br = .ok br' ∧ Inv M Γ' e' o' h
  | [], _, ht, hm => by
    unfold trAlts at ht; cases ht
    cases df with
    | none => cases hm
    | some c =>
      unfold trOpt at hd
      obtain ⟨c', hc, hd⟩ := ok_bind hd
      cases hd; cases hm
      exact ⟨o, Γ, c', rfl, hc, i⟩
  | .litAlt l b :: as, _, ht, hm => by
    unfold trAlts at ht
    obtain ⟨b', hb, ht⟩ := ok_bind ht
    obtain ⟨as', has, ht⟩ := ok_bind ht
    cases ht
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hl
      cases hm
      exact ⟨o, _, b', by rw [ite_eq_left hl], hb, i.add (refine_sound i.facts i.facts fun s w eq => by
        simp only [at?, he, Option.bind_some]; exact lit_eq hl s w eq)⟩
    · rename_i hl
      rw [ite_eq_right hl]
      exact Inv.cases i hM he hd has hm
  | .ctorAlt tag ob sb b :: as, _, ht, hm => by
    unfold trAlts at ht
    dsimp only at ht
    obtain ⟨b', hb, ht⟩ := ok_bind ht
    obtain ⟨as', has, ht⟩ := ok_bind ht
    cases ht
    obtain ⟨hall, hb⟩ := bound_ok hb
    rw [hM] at hall
    have nil : (ob.isEmpty && sb.isEmpty) = true → tr cfg split Δ Γ b = .ok b' := by
      intro hn
      rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hn
      rw [hn.1, hn.2] at hb; exact hb
    have rest := Inv.cases (e' := e') (br := br) i hM he hd has
    cases v with
    | word => cases hm
    | unit => cases hm
    | imm n =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hc
        rw [ite_eq_left hc]
        cases hm
        rw [Bool.and_assoc, Bool.and_eq_true] at hc
        exact ⟨o, Γ, b', rfl, nil hc.2, i⟩
      · rename_i hc
        rw [ite_eq_right hc]; exact rest hm
    | ptr p =>
      simp only [matchCases] at hm ⊢
      split at hm
      · cases hm
      · rename_i ob' hl
        try rw [hl]
        split at hm
        · rename_i hc
          rw [ite_eq_left hc]
          split at hm
          · rename_i hn
            rw [ite_eq_left hn]
            cases hm; exact ⟨o, Γ, b', rfl, nil hn, i⟩
          · rename_i hn
            rw [ite_eq_right hn]
            split at hm
            · rename_i hs
              rw [ite_eq_left hs]
              split at hm <;> try contradiction
              rename_i vs hf
              cases hm
              rw [List.all_append, Bool.and_eq_true] at hall
              rw [List.foldl_append] at hb
              have h1 := i.binds hall.1 (vs := ob'.objs) (by simpa using hs)
              have hlen : sb.length = vs.length := by
                simpa using (ScalarLayout.scalarFields_length hf).symm
              exact ⟨_, _, b', rfl, hb, h1.binds hall.2 (by simpa using hlen)⟩
            · cases hm
        · rename_i hc
          rw [ite_eq_right hc]; exact rest hm

theorem inc_imm {a n : Nat} {h h' : Heap} (hh : heapRcInc h (.imm a) n = some h') : h' = h := by
  cases n <;> simp_all [heapRcInc, valWellFormed]

theorem dec_imm {a n : Nat} {h h' : Heap} (hh : heapRcDec h (.imm a) n = some h') : h' = h := by
  cases n <;> simp_all [heapRcDec, heapRcDecAux, valWellFormed]

/-! ## The simulation -/

variable {ext : ExtOracle} {m : Module} {plan : Decl → Option Plan}

theorem run_name (d : Decl) : (runDecl plan d).name = d.name := by
  unfold runDecl; split
  · split <;> rfl
  · rfl

theorem find_run (fn : String) : (rewrite plan m).decls.find? (·.name == fn) =
    (m.decls.find? (·.name == fn)).map (runDecl plan) := by
  rw [rewrite, List.find?_map]
  congr 2
  funext d
  exact congrArg (· == fn) (run_name d)

theorem run_params (d : Decl) : (runDecl plan d).params = d.params := by
  unfold runDecl; split
  · split <;> rfl
  · rfl

/-- The fields that `heads` lists can be read on entry, and hold objects. -/
def HeadsOk (e : VarEnv) (h : Heap) (c : Code) : Prop :=
  ∀ x i, (x, i) ∈ heads c → ∃ u v, e.lookup? x = some u ∧ evalPrimOp (.projObj i) [u] h = some v ∧ isObjVal v = true

theorem HeadsOk.none {c : Code} (hc : heads c = []) : HeadsOk e h c := fun x i hx => by rw [hc] at hx; cases hx

/-- Past a binding of `d`, as long as `x` is not `d`. -/
theorem HeadsOk.skip (H : HeadsOk (e.bind d v) h k) {x : VarId} {i : Nat} (hx : (x, i) ∈ (heads k).filter (·.1 != d)) :
    ∃ u v, e.lookup? x = some u ∧ evalPrimOp (.projObj i) [u] h = some v ∧ isObjVal v = true := by
  obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
  have := H x i hx
  rwa [lookup_bind, ite_eq_right (by simpa using hne)] at this

theorem HeadsOk.letOp {op : PrimOp} {args : List VarId} {vs : List Val} (ha : args.mapM e.lookup? = some vs)
    (hv : evalPrimOp op vs h = some v) (ho : (ty == .obj && !isFnAddr op) = true → isObjVal v = true) (H : HeadsOk (e.bind d v) h k) :
    HeadsOk e h (.letOp d ty op args k) := by
  intro x i hx
  unfold heads at hx
  split at hx
  · rename_i eq; cases eq
  · rename_i eq; cases eq
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · rename_i hty
        cases List.mem_singleton.mp hx
        obtain ⟨u, _, hu, h2, rfl⟩ := mapM_cons_some ha
        cases h2
        exact ⟨u, v, hu, hv, ho (by rw [hty]; rfl)⟩
      · cases hx
    · exact H.skip hx
  · rename_i eq; cases eq; exact H.skip hx
  · cases hx

/-- What the induction carries: the same code still runs, and so does its translation. -/
structure Sim (ext : ExtOracle) (m m' : Module) (e : VarEnv) (js : JPEnv) (h : Heap) (c : Code) (Q : Val → Heap → Prop) : Prop where
  run : OmniEval (progOf ext m') e js h c Q
  heads : HeadsOk e h c
  sim : ∀ (cfg : Cfg) (J : Head) (split : Bool) (Δ : List Header) (Γ : Facts) (c' : Code) (o : VarEnv) (ks : JPEnv),
    LoopOk m cfg J → tr cfg split Δ Γ c = .ok c' → Inv cfg.M Γ e o h → Stack cfg J js ks Δ →
    OmniEval (progOf ext m') o ks h c' Q

theorem params_bound : ∀ {ps : List Param} {vs : List Val} {E E' : VarEnv}, bindParamList ps vs E = some E' →
    ∀ x ∈ ps.map (·.id), ∃ v, E'.lookup? x = some v
  | [], _, _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, h, _, _ => by cases h
  | p :: ps, v :: vs, _, _, h, x, hx => by
    by_cases hx' : x ∈ ps.map (·.id)
    · exact params_bound (ps := ps) h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v, by rw [params_old (ps := ps) h hx']; exact hit⟩
      · exact absurd hx hx'

theorem pick_self : ∀ (ps : List Param) (x : VarId), pick ps (ps.map (·.id)) x = x
  | [], x => rfl
  | p :: ps, x => by
    by_cases hp : p.id = x
    · simp [pick, hp]
    · have := pick_self ps x
      simp only [pick, List.map_cons, List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hp] at this ⊢
      exact this

theorem mapM_bound : ∀ {xs : List VarId}, (∀ x ∈ xs, ∃ v, e.lookup? x = some v) → ∃ vs, xs.mapM e.lookup? = some vs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨v, hv⟩ := h x (List.mem_cons_self ..)
    obtain ⟨vs, hvs⟩ := mapM_bound (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨v :: vs, by simp [hv, hvs]⟩

theorem bind_total : ∀ {ps : List Param} {vs : List Val} (E : VarEnv), vs.length = ps.length → ∃ E', bindParamList ps vs E = some E'
  | [], [], E, _ => ⟨E, rfl⟩
  | p :: ps, v :: vs, E, h => bind_total (ps := ps) (E.bind p.id v) (by simpa using h)

theorem mapM_length : ∀ {xs : List VarId} {vs : List Val}, xs.mapM e.lookup? = some vs → vs.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    obtain ⟨v, vs', _, h2, rfl⟩ := mapM_cons_some h
    simp [mapM_length h2]

theorem Inv.empty : Inv M [] e e h := ⟨fun _ _ _ h => h, all_nil⟩

/-- The empty certificate fits every loop. -/
theorem certOk_nil {ps : List Param} {C : Facts} (h : certOk M ps C = true) : certOk M ps [] = true := by
  simp only [certOk, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, rfl⟩, rfl⟩

theorem find_filter {α : Type} {p q : α → Bool} (hpq : ∀ a, q a = true → p a = true) : ∀ l : List α, (l.filter p).find? q = l.find? q
  | [] => rfl
  | a :: l => by
    have ih := find_filter hpq l
    cases hq : q a <;> cases hp : p a <;> simp_all

theorem lookup_filter {p : VarId → Bool} (hx : p x = true) (e : VarEnv) :
    VarEnv.lookup? (e.filter fun u => p u.1) x = e.lookup? x := by
  unfold VarEnv.lookup?
  rw [find_filter fun u hu => by rw [eq_of_beq hu]; exact hx]

/-- A jump from the parameters of `d` to a loop around `d`, whose header was bound where the variables that are no
    parameters had the same values. -/
theorem enterLoop_ok {d : Decl} (hv : ∀ x ∈ d.params.map (·.id), ∃ v, e.lookup? x = some v) {L : Loop} {c : Code} {co : VarEnv}
    (hps : L.params = d.params) (hC : certOk M d.params L.cert = true)
    (hj : jumpLoop M Γ L (d.params.map (·.id)) = .ok c) (i : Inv M Γ e o h)
    (hco : ∀ x, x < M → x ∉ d.params.map (·.id) → ∀ v, e.lookup? x = some v → co.lookup? x = some v) :
    ∃ args' ws o_kept o_full, c = .jmp L.id args' ∧ args'.mapM o.lookup? = some ws ∧
      bindParamList (keptParams L ++ wordParams M L.cert) ws co = some o_kept ∧
      OmniEvalUnused.EnvEqExcept L.dropped o_full o_kept ∧ Inv M L.cert e o_full h := by
  let own (y : VarId) : Bool := !(d.params.map (·.id)).contains y
  obtain ⟨vs, hvs⟩ := mapM_bound hv
  obtain ⟨e', he'⟩ := bind_total (ps := d.params) (vs := vs) (e.filter fun u => own u.1) (by simpa using mapM_length hvs)
  have old {x : VarId} (hx : x ∉ d.params.map (·.id)) : VarEnv.lookup? (e.filter fun u => own u.1) x = e.lookup? x :=
    lookup_filter (p := own) (by simpa [own] using hx) e
  have ic : Inv M [] (e.filter fun u => own u.1) co h := ⟨fun x hx v hl => by
    by_cases hp : x ∈ d.params.map (·.id)
    · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hl
      have h1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hu)).2
      have h2 := List.find?_some hu
      rw [beq_iff_eq] at h2
      have h3 : own x = true := h2 ▸ h1
      simp only [own, List.contains_iff_mem.mpr hp, Bool.not_true, Bool.false_eq_true] at h3
    · exact hco x hx hp v (by rw [← old hp]; exact hl), all_nil⟩
  obtain ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, i2⟩ := jumpLoop_ok i ic (hps ▸ hC) hj hvs (hps ▸ he')
  have hsame : ∀ x, e'.lookup? x = e.lookup? x := fun x => by
    by_cases hx : x ∈ d.params.map (·.id)
    · simp only [certOk, Bool.and_eq_true] at hC
      rw [(params_new hvs he' hC.1.1.1 hx).1, pick_self]
    · rw [params_old he' hx, old hx]
  refine ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, fun x hx v hv => i2.agree x hx v (by rw [hsame, hv]), fun f hf => ?_⟩
  have := i2.facts f (List.mem_append_left _ hf)
  cases f <;> simpa only [Holds, at?, hsame] using this

/-- A declaration as a loop does what its body does, for every certificate that `Γ` establishes. -/
theorem loopOf_ok {d : Decl} (hd : m.decls.find? (·.name == d.name) = some d)
    (hv : ∀ x ∈ d.params.map (·.id), ∃ v, e.lookup? x = some v)
    (H : Sim ext m (rewrite plan m) e [] h d.body Q) {cfg : Cfg} {split : Bool} {L : Loop} {c : Code}
    (hfn : L.fn = d.name) (hps : L.params = d.params) (hC : certOk cfg.M d.params L.cert = true)
    (hb : loopOf cfg split L Γ d = .ok c) (i : Inv cfg.M Γ e o h) :
    OmniEval (progOf ext (rewrite plan m)) o ks h c Q := by
  unfold loopOf at hb
  dsimp only at hb
  obtain ⟨J, hJ, hb⟩ := ok_bind hb
  split at hb <;> try contradiction
  rename_i hdrop
  rw [Bool.not_eq_true, Bool.not_eq_false'] at hdrop
  obtain ⟨en, hen, hb⟩ := ok_bind hb
  cases hb
  obtain ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, i3⟩ := enterLoop_ok hv hps hC hen i fun x hx _ => i.agree x hx
  let cfgL : Cfg := { cfg with loop := some L, boxRet := split && d.retTy == .obj }
  have ok : LoopOk m cfgL (J, ks) := fun L' hL' => by
    cases hL'
    exact ⟨d, by rw [hfn]; exact hd, hps.symm, hps ▸ hC, .inl ⟨split, hJ⟩, hdrop⟩
  have base : ∀ below, Stack cfgL (J, ks) [] (.mk L.id (keptParams L ++ wordParams cfg.M L.cert) o ks J :: below) [] := fun below => by
    unfold Stack Base; exact ⟨rfl, o, below, rfl⟩
  have hu : ∀ x ∈ L.dropped, J.usesVar x = false := fun x hx => by
    have := List.all_eq_true.mp hdrop x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  exact .jp (.jmp h1 (by simp [JPEntry.id]) h2
    (OmniEvalUnused.omniEval_drop_list_unused hEk hu (H.sim cfgL (J, ks) _ _ _ _ _ _ ok hJ i3 (base _))))

/-- What a test on entry reads is there. -/
theorem TestsOk.ready {d : Decl} {ts : List Test} (hts : TestsOk M ts d) (ho : Objs (objParams d.params) e) (hh : HeadsOk e h d.body) :
    ∀ t ∈ ts, Ready e h t := fun t ht => by
  have := List.all_eq_true.mp hts.2 t ht
  cases t with
  | small => exact ho _ (by simpa using this)
  | field => exact hh _ _ (List.contains_iff_mem.mp this)
  | _ => trivial

/-- The jump to the shared fast loop does what the body of the declaration does. -/
theorem shared_ok {d : Decl} (hd : m.decls.find? (·.name == d.name) = some d)
    (hv : ∀ x ∈ d.params.map (·.id), ∃ v, e.lookup? x = some v)
    (H : Sim ext m (rewrite plan m) e [] h d.body Q) {cfg : Cfg} {L : Loop} {fast enter : Code} {co : VarEnv} {cj : JPEnv}
    (hfn : L.fn = d.name) (hps : L.params = d.params) (hC : certOk cfg.M d.params L.cert = true)
    (hf : loopOf cfg true L L.cert d = .ok fast) (he : jumpLoop cfg.M Γ L.shared (d.params.map (·.id)) = .ok enter)
    (hk : ks.find? (fun e => e.id == L.shared.id) =
      some (.mk L.shared.id (keptParams L.shared ++ wordParams cfg.M L.cert) co cj fast))
    (hco : ∀ x, x < cfg.M → x ∉ d.params.map (·.id) → ∀ v, e.lookup? x = some v → co.lookup? x = some v)
    (i : Inv cfg.M Γ e o h) : OmniEval (progOf ext (rewrite plan m)) o ks h enter Q := by
  obtain ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, j⟩ := enterLoop_ok (L := L.shared) hv hps hC he i hco
  exact .jmp h1 hk h2 (OmniEvalUnused.omniEval_drop_list_unused hEk (fun x hx => by cases hx)
    (loopOf_ok hd hv H hfn hps hC hf j))

/-- One round of a loop does what the body of the declaration does. `hco`: the variables that are no parameters had the
    same values where the shared fast loop was bound. -/
theorem loopBody_ok (S : Shims (progOf ext (rewrite plan m))) {d : Decl} (hd : m.decls.find? (·.name == d.name) = some d)
    (hv : ∀ x ∈ d.params.map (·.id), ∃ v, e.lookup? x = some v) (ho : Objs (objParams d.params) e)
    (H : Sim ext m (rewrite plan m) e [] h d.body Q) {cfg : Cfg} {L : Loop} {J : Head} (hloop : cfg.loop = some L)
    (hL : LoopOk m cfg J) (hJ : LoopBody cfg L d J) (i : Inv cfg.M L.cert e o h) {cl : VarEnv}
    (hco : ∀ i ps co cj b, J.2.find? (fun e => e.id == i) = some (.mk i ps co cj b) →
      ∀ x, x < cfg.M → x ∉ d.params.map (·.id) → ∀ v, e.lookup? x = some v → co.lookup? x = some v) :
    OmniEval (progOf ext (rewrite plan m)) o
      (.mk L.id (keptParams L ++ wordParams cfg.M L.cert) cl J.2 J.1 :: J.2.filter (fun e => e.id != L.id)) h J.1 Q := by
  have base : Stack cfg J [] (.mk L.id (keptParams L ++ wordParams cfg.M L.cert) cl J.2 J.1 :: J.2.filter (fun e => e.id != L.id)) [] := by
    unfold Stack Base; rw [hloop]; exact ⟨rfl, _, _, rfl⟩
  rcases hJ with ⟨s, hJ⟩ | ⟨c, F, ts, fast, enter, slow, rfl, rfl, hfn, hps, hC, hts, hf, hen, hs, hJ, co, cj, hk⟩
  · exact H.sim cfg J _ _ _ _ _ _ hL hJ i base
  · have hne : ∀ e : JPEntry, (e.id == F.shared.id) = true → (e.id != F.outer.id) = true := fun e he => by
      rw [eq_of_beq he]; simp [Loop.shared, Loop.outer]
    rw [hJ] at base ⊢
    have hk' : (JPEntry.mk F.outer.id (keptParams F.outer ++ wordParams (c.slow F).M F.outer.cert) cl J.2 (branch c.M ts enter slow) ::
        J.2.filter (fun e => e.id != F.outer.id)).find? (fun e => e.id == F.shared.id) =
          some (.mk F.shared.id (keptParams F.shared ++ wordParams c.M F.cert) co cj fast) := by
      rw [List.find?_cons_of_neg (by simp [JPEntry.id, Loop.shared, Loop.outer]), find_filter hne, hk]
    exact branch_ok S i hts.1 (hts.ready ho H.heads)
      (fun o' i => shared_ok hd hv H hfn hps hC hf hen hk' (hco _ _ _ _ _ hk) (by simpa [Loop.outer] using i))
      (fun o' i => H.sim _ _ _ _ _ _ _ _ hL hs i (hJ ▸ base))

/-- A rewritten declaration does what the original does, given the simulation for its body. -/
theorem enter_ok (S : Shims (progOf ext (rewrite plan m))) {d : Decl} (hd : m.decls.find? (·.name == d.name) = some d)
    (hv : ∀ x ∈ d.params.map (·.id), ∃ v, e.lookup? x = some v) (ho : Objs (objParams d.params) e)
    (H : Sim ext m (rewrite plan m) e [] h d.body Q) :
    OmniEval (progOf ext (rewrite plan m)) e [] h (runDecl plan d).body Q := by
  obtain ⟨A, C, B⟩ := H
  unfold runDecl
  split
  case h_2 => exact A
  rename_i p _
  split
  case h_2 => exact A
  rename_i body hb
  change OmniEval _ e [] h body Q
  unfold trDecl at hb
  dsimp only at hb
  split at hb <;> try contradiction
  rename_i hts
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, List.all_eq_true] at hts
  have hvt : ∀ t ∈ p.tests, Ready e h t := fun t ht => by
    have := hts.2 t ht
    cases t with
    | small => exact ho _ (by simpa using this)
    | field => exact C _ _ (List.contains_iff_mem.mp this)
    | _ => trivial
  split at hb
  · rename_i hL
    have base : Stack p.cfg (.unreachable, []) [] [] [] := by unfold Stack Base; rw [hL]; exact ⟨rfl, rfl⟩
    have ok : LoopOk m p.cfg (.unreachable, []) := fun L h => by rw [hL] at h; cases h
    obtain ⟨fast, hf, hb⟩ := ok_bind hb
    split at hb
    · rename_i hemp
      cases hb
      rw [List.isEmpty_iff.mp hemp] at hf
      exact B p.cfg _ _ _ _ _ _ _ ok hf .empty base
    · obtain ⟨slow, hs, hb⟩ := ok_bind hb
      cases hb
      exact branch_ok S .empty hts.1 hvt
        (fun o' i => B p.cfg _ _ _ _ _ _ _ ok hf (by simpa using i) base) (fun o' i => B p.cfg _ _ _ _ _ _ _ ok hs i base)
  · rename_i L hL
    split at hb <;> try contradiction
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hfn, hps⟩, hC⟩ := hc
    split at hb
    · obtain ⟨fast, hf, hb⟩ := ok_bind hb
      obtain ⟨slow, hs, hb⟩ := ok_bind hb
      cases hb
      exact branch_ok S .empty hts.1 hvt
        (fun o' i => loopOf_ok hd hv ⟨A, C, B⟩ hfn hps hC hf (by simpa using i))
        (fun o' i => loopOf_ok (L := { L with cert := [], dropped := [] }) hd hv ⟨A, C, B⟩ hfn hps (certOk_nil hC) hs i)
    obtain ⟨fast, hf, hb⟩ := ok_bind hb
    obtain ⟨en, hen, hb⟩ := ok_bind hb
    obtain ⟨slow, hs, hb⟩ := ok_bind hb
    obtain ⟨start, hst, hb⟩ := ok_bind hb
    cases hb
    let K : JPEnv := [.mk L.shared.id (keptParams L.shared ++ wordParams p.cfg.M L.cert) e [] fast]
    have hK : K.find? (fun e => e.id == L.shared.id) = some (.mk L.shared.id (keptParams L.shared ++ wordParams p.cfg.M L.cert) e [] fast) := by
      simp [K, JPEntry.id]
    have hco : ∀ i ps co cj b, K.find? (fun e => e.id == i) = some (.mk i ps co cj b) →
        ∀ x, x < p.cfg.M → x ∉ d.params.map (·.id) → ∀ v, e.lookup? x = some v → co.lookup? x = some v := by
      intro i ps co cj b hf x _ _ v hv
      have := List.mem_of_find?_eq_some hf
      cases List.mem_singleton.mp this
      exact hv
    let J : Head := (branch p.cfg.M p.tests en slow, K)
    have hJ : LoopBody (p.cfg.slow L) L.outer d J :=
      .inr ⟨p.cfg, L, p.tests, fast, en, slow, rfl, rfl, hfn, hps, hC, ⟨hts.1, List.all_eq_true.mpr hts.2⟩, hf, hen, hs, rfl, _, _, hK⟩
    have ok : LoopOk m (p.cfg.slow L) J := fun L' hL' => by
      cases hL'
      exact ⟨d, by rw [show L.outer.fn = d.name from hfn]; exact hd, hps.symm, by rw [show L.outer.params = d.params from hps]; exact certOk_nil hC, hJ, rfl⟩
    refine .jp (branch_ok S .empty hts.1 hvt
      (fun o' i => shared_ok hd hv ⟨A, C, B⟩ hfn hps hC hf hen hK (hco _ _ _ _ _ hK) (by simpa using i)) fun o' i => ?_)
    obtain ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, j⟩ := enterLoop_ok (L := L.outer) hv hps (certOk_nil hC) hst i fun x hx _ => i.agree x hx
    exact .jp (.jmp h1 (List.find?_cons_of_pos (by simp [JPEntry.id])) h2
      (OmniEvalUnused.omniEval_drop_list_unused hEk (fun x hx => by cases hx)
        (loopBody_ok S hd hv ho ⟨A, C, B⟩ rfl ok hJ j hco)))

theorem simulation (S : Shims (progOf ext (rewrite plan m))) :
    Rules (progOf ext m) (Sim ext m (rewrite plan m)) := by
  constructor
  case ret =>
    intro e js h x v Q hx hw hq
    refine ⟨.ret hx hw hq, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    split at ht
    · rename_i hbox
      cases ht
      simp only [Bool.and_eq_true] at hbox
      obtain ⟨-, n, hn63, he_x, ho_Mx, -⟩ := nat_get i.facts hbox.2
      rw [he_x] at hx; cases hx
      exact emit_call (one ho_Mx) (S.free _ (by decide)) (fun q => S.spec.box n hn63 h q)
        (.ret hit hw hq)
    · cases ht
      exact .ret (i.look (by simpa using hb) hx) hw hq
  case letLit =>
    intros; rename_i ih
    refine ⟨.letLit ih.1, fun _ _ hx => ih.heads.skip hx, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    obtain ⟨k', hk, ht⟩ := ok_bind ht
    cases ht
    exact litRule_ok i (by simpa using hb) fun o' j => ih.sim cfg J _ _ _ _ _ _ hL hk j hS
  case letOp =>
    intro e js h d ty op args vs v k Q ha hv ho ih
    refine ⟨.letOp ha hv ih.1, .letOp ha hv ho ih.heads, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨k', hk, ht⟩ := ok_bind ht
    cases ht
    refine opRule_ok S i (Prod.eta _).symm hb.1 hb.2 ha hv fun o' j => gate_ok S hk j ?_ ?_
    · intro x hx
      split at hx
      · rename_i hty; rw [List.mem_singleton.mp hx]; exact ⟨v, hit, ho hty⟩
      · cases hx
    · exact fun s Γ' c' o' ht j => ih.sim cfg J _ _ _ _ _ _ hL ht j hS
  case alloc =>
    intros; rename_i ho hs hh ih
    refine ⟨.alloc ho hs hh ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    rw [List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨k', hk, ht⟩ := ok_bind ht
    cases ht
    refine .alloc (i.args hb.2.1 ho) (mapM_imp (fun x hx y => i.scalar ?_) hs) hh (ih.sim cfg J _ _ _ _ _ _ hL hk (i.calm.both hb.1) hS)
    exact of_decide_eq_true (List.all_eq_true.mp hb.2.2 _ (List.mem_map_of_mem hx))
  case reuse =>
    intros; rename_i hr ho hs hh ih
    refine ⟨.reuse hr ho hs hh ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    rw [List.cons_append, List.cons_append, List.all_cons, List.all_cons, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
    obtain ⟨k', hk, ht⟩ := ok_bind ht
    cases ht
    refine .reuse (i.look hb.2.1 hr) (i.args hb.2.2.1 ho) (mapM_imp (fun x hx y => i.scalar ?_) hs) hh
      (ih.sim cfg J _ _ _ _ _ _ hL hk (i.calm.both hb.1) hS)
    exact of_decide_eq_true (List.all_eq_true.mp hb.2.2.2 _ (List.mem_map_of_mem hx))
  case rcInc =>
    intros; rename_i hx hh ih
    refine ⟨.rcInc hx hh ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    split at ht
    · rename_i hn
      obtain ⟨-, n, -, h1, -, -⟩ := nat_get i.facts hn
      rw [h1] at hx; cases hx
      have hh := inc_imm hh; subst hh
      exact ih.sim cfg J _ _ _ _ _ _ hL ht i hS
    · obtain ⟨k', hk, ht⟩ := ok_bind ht
      cases ht
      exact .rcInc (i.look (by simpa using hb) hx) hh (ih.sim cfg J _ _ _ _ _ _ hL hk i.calm hS)
  case rcDec =>
    intros; rename_i hx hh ih
    refine ⟨.rcDec hx hh ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    split at ht
    · rename_i hn
      obtain ⟨-, n, -, h1, -, -⟩ := nat_get i.facts hn
      rw [h1] at hx; cases hx
      have hh := dec_imm hh; subst hh
      exact ih.sim cfg J _ _ _ _ _ _ hL ht i hS
    · obtain ⟨k', hk, ht⟩ := ok_bind ht
      cases ht
      exact .rcDec (i.look (by simpa using hb) hx) hh (ih.sim cfg J _ _ _ _ _ _ hL hk i.calm hS)
  case callInternal =>
    intro e js h d ty fn args vs D ce k Q Qmid ha hf hp hce ihb ho ihk
    have hname : (D.name == fn) = true := by have := List.find?_some hf; exact this
    have hf' : m.decls.find? (·.name == D.name) = some D := by rw [eq_of_beq hname]; exact hf
    have hfind := find_run (m := m) (plan := plan) fn
    rw [show m.decls.find? (·.name == fn) = some D from hf, Option.map_some] at hfind
    have hbody' := enter_ok S hf' (params_bound hp) hce ihb
    have hp' : bindParamList (runDecl plan D).params vs [] = some ce := by rw [run_params]; exact hp
    refine ⟨.callInternal ha hfind hp' hbody' fun v h' hq => (ihk v h' hq).1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hnone : callRule cfg.M Γ d ty fn args = none := by
      cases hr : callRule cfg.M Γ d ty fn args with
      | none => rfl
      | some st =>
        have := S.free _ (callRule_shim hr)
        rw [show (progOf ext (rewrite plan m)).decls = (rewrite plan m).decls from rfl, hfind] at this
        cases this
    have hafter : after cfg.M Γ d ty fn args = calm Γ := by simp [after, hnone]
    simp only [hnone, hafter, Option.getD_none, List.nil_append] at ht
    have plain : ∀ {k'}, gate cfg split (kill (calm Γ) d) (if ty == .obj then [d] else []) (fun s Γ => tr cfg s Δ Γ k) = .ok k' →
        OmniEval (progOf ext (rewrite plan m)) o ks h (.call d ty fn args k') Q := by
      intro k' hg
      refine .callInternal (i.args hb.2 ha) hfind hp' hbody' fun v h' hq => gate_ok S hg (i.calm.both hb.1) ?_ ?_
      · intro x hx
        split at hx
        · rename_i hty; rw [List.mem_singleton.mp hx]; exact ⟨v, hit, ho v h' hq hty⟩
        · cases hx
      · exact fun s Γ' c' o' ht j => (ihk v h' hq).sim cfg J _ _ _ _ _ _ hL ht j hS
    have plain' : ∀ {c'}, (do return (Code.call d ty fn args) (← gate cfg split (kill (calm Γ) d) (if ty == .obj then [d] else []) fun s Γ => tr cfg s Δ Γ k) : Out Code)
        = .ok c' → OmniEval (progOf ext (rewrite plan m)) o ks h c' Q := by
      intro c' hg
      obtain ⟨k', hk', hg⟩ := ok_bind hg
      cases hg; exact plain hk'
    split at ht
    · rename_i c hT
      cases ht
      unfold tail? at hT
      split at hT <;> try contradiction
      rename_i L hLoop
      split at hT <;> try contradiction
      rename_i hcond
      rw [Bool.and_eq_true] at hcond
      obtain ⟨D', hD', hpar, hC, hJ, hdrop⟩ := hL L hLoop
      rw [← eq_of_beq hcond.1, show m.decls.find? (·.name == fn) = _ from hf] at hD'
      cases hD'
      have hp0 := hp
      rw [hpar] at hp
      obtain ⟨co, hco⟩ := Stack.loop hLoop hS
      obtain ⟨args', ws, o_kept, o_full, rfl, h1, h2, hEk, j⟩ := jumpLoop_ok (Γc := []) (h₀ := h)
        (co := co) i
        ⟨(fun _ _ _ h => by cases h), all_nil⟩ hC (Option.some.inj hT) ha hp
      have hret : ∀ v h', Qmid v h' → Q v h' := by
        intro v h' hq
        have := (ihk v h' hq).run
        have hr := hcond.2
        cases k <;> simp only [isRet, Bool.false_eq_true, beq_iff_eq] at hr
        cases this with
        | ret hx _ hq => rw [hr, hit] at hx; cases hx; exact hq
      have own : ∀ x, x ∉ D.params.map (·.id) → ∀ v, ce.lookup? x = some v → False := fun x hx v hl => by
        rw [params_old hp0 hx] at hl; cases hl
      have hu : ∀ x ∈ L.dropped, J.1.usesVar x = false := fun x hx => by
        have := List.all_eq_true.mp hdrop x hx
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
      exact OmniEval.mono (.jmp h1 hco h2
        (OmniEvalUnused.omniEval_drop_list_unused hEk hu
          (loopBody_ok S hf' (params_bound hp0) hce ihb hLoop hL hJ (j.weaken fun f hf => List.mem_append_left _ hf)
            fun _ _ _ _ _ _ x _ hx v hl => (own x hx v hl).elim))) hret
    · split at ht
      · cases ht
      · exact plain' ht
    · exact plain' ht
  case callExtern =>
    intro e js h d ty fn args vs k Q Qmid ha hf hx ho ihk
    have hfind := find_run (m := m) (plan := plan) fn
    rw [show m.decls.find? (·.name == fn) = none from hf, Option.map_none] at hfind
    refine ⟨.callExtern ha hfind hx fun v h' hq => (ihk v h' hq).1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have go : ∀ {fs k'} v h', Qmid v h' → gate cfg split (fs ++ kill (after cfg.M Γ d ty fn args) d) (if ty == .obj then [d] else []) (fun s Γ => tr cfg s Δ Γ k) = .ok k' →
        ∀ o', Inv cfg.M (fs ++ kill (after cfg.M Γ d ty fn args) d) (e.bind d v) o' h' → OmniEval (progOf ext (rewrite plan m)) o' ks h' k' Q := by
      intro fs k' v h' hq hg o' j
      refine gate_ok S hg j ?_ ?_
      · intro x hx
        split at hx
        · rename_i hty; rw [List.mem_singleton.mp hx]; exact ⟨v, hit, ho v h' hq hty⟩
        · cases hx
      · exact fun s Γ' c' o' ht j => (ihk v h' hq).sim cfg J _ _ _ _ _ _ hL ht j hS
    have plain : ∀ {c'}, (do
          return ((callRule cfg.M Γ d ty fn args).getD (.call d ty fn args, [])).1 (← gate cfg split (((callRule cfg.M Γ d ty fn args).getD (.call d ty fn args, [])).2 ++ kill (after cfg.M Γ d ty fn args) d) (if ty == .obj then [d] else [])
            fun s Γ => tr cfg s Δ Γ k) : Out Code) = .ok c' → OmniEval (progOf ext (rewrite plan m)) o ks h c' Q := by
      intro c' hg
      obtain ⟨k', hk', hg⟩ := ok_bind hg
      cases hg
      cases hr : callRule cfg.M Γ d ty fn args with
      | none =>
        rw [hr] at hk'
        exact .callExtern (i.args hb.2 ha) hfind hx fun v h' hq => go v h' hq hk' _ (by simpa [after, hr] using i.calm.both hb.1)
      | some st =>
        rw [hr] at hk'
        exact callRule_ok S i (c := st.1) (fs := st.2) hr hb.1 hb.2 ha hx fun v h' hq => go v h' hq hk'
    dsimp only at ht
    split at ht
    · rename_i c hT
      unfold tail? at hT
      split at hT <;> try contradiction
      rename_i L hLoop
      split at hT <;> try contradiction
      rename_i hcond
      rw [Bool.and_eq_true] at hcond
      obtain ⟨D', hD', -⟩ := hL L hLoop
      rw [← eq_of_beq hcond.1, show m.decls.find? (·.name == fn) = _ from hf] at hD'
      cases hD'
    · split at ht
      · cases ht
      · exact plain ht
    · exact plain ht
  case cases =>
    intro e js h x v as df e' br Q hx hm ih
    refine ⟨.cases hx hm ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    obtain ⟨as', has, ht⟩ := ok_bind ht
    obtain ⟨df', hdf, ht⟩ := ok_bind ht
    cases ht
    obtain ⟨o', Γ', br', h1, h2, h3⟩ := i.cases rfl hx hdf has hm
    exact .cases (i.look (by simpa using hb) hx) h1 (ih.sim cfg J _ _ _ _ _ _ hL h2 h3 hS)
  case jp =>
    intro e js h id ps body k Q ih
    refine ⟨.jp ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    dsimp only at ht
    split at ht <;> try contradiction
    rename_i hcond
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨body', hbody, ht⟩ := ok_bind ht
    obtain ⟨k', hk, ht⟩ := ok_bind ht
    cases ht
    refine .jp (ih.sim cfg J _ _ _ _ _ _ hL hk i ?_)
    unfold Stack pushHeader
    refine ⟨_, _, _, _, rfl, rfl, ?_, hS.filter hcond.2⟩
    unfold Entry
    exact ⟨o, ks, body', split, Δ, Γ, h, rfl, rfl, rfl, hcond.1, hcond.2, i, hS, hbody⟩
  case jmp =>
    intro e js h id args vs ps ce cj body e' Q ha hf hp ho ih
    refine ⟨.jmp ha hf hp ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨K, H, hK, hH, hE⟩ := hS.find hf
    rw [hH] at ht
    dsimp only at ht
    have hE' := hE
    unfold Entry at hE
    obtain ⟨co, ck, body', s, Δc, Γc, h₀, rfl, hid, rfl, hC, hloop, ic, hSc, hbody⟩ := hE
    obtain ⟨args', ws, o', rfl, h1, h2, j⟩ := jump_ok i ic hC ht ha hp
    refine .jmp h1 hK h2 (gate_ok S hbody j (fun x hx => ho x (List.contains_iff_mem.mp (List.mem_filter.mp hx).2)) fun s' Γ' c' o' ht j => ih.sim cfg J _ _ _ _ _ _ hL ht j ?_)
    unfold Stack pushHeader
    exact ⟨_, _, _, _, rfl, rfl, hE', by rw [hid]; exact hSc.filter hloop⟩
  case guardTrue =>
    intros; rename_i hg ih
    refine ⟨.guardTrue hg ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    obtain ⟨a', ha, ht⟩ := ok_bind ht
    obtain ⟨b', hb', ht⟩ := ok_bind ht
    cases ht
    exact .guardTrue (i.guard hb hg) (ih.sim cfg J _ _ _ _ _ _ hL ha i hS)
  case guardFalse =>
    intros; rename_i hg ih
    refine ⟨.guardFalse hg ih.1, .none rfl, fun cfg J split Δ Γ c' o ks hL ht i hS => ?_⟩
    unfold tr at ht
    obtain ⟨hb, ht⟩ := bound_ok ht
    obtain ⟨a', ha, ht⟩ := ok_bind ht
    obtain ⟨b', hb', ht⟩ := ok_bind ht
    cases ht
    exact .guardFalse (i.guard hb hg) (ih.sim cfg J _ _ _ _ _ _ hL hb' i hS)

/-- On entry every parameter has a value, and those declared `.obj`, and the object fields of the heap, hold objects. -/
def entryAdm : DeclAdmitted := fun fn ps roots e h =>
  (∀ x ∈ ps.map (·.id), ∃ v, e.lookup? x = some v) ∧ objAdm fn ps roots e h

/-- The planner is asked once for each declaration. -/
theorem runModule_eq (plan : Decl → Option Plan) (m : Module) : runModule plan m =
    if clear m && typed m then Transform.Outline.run (m.decls.map fun d => (runDecl plan d, site (outerCalls m) d (plan d))) m else m := rfl

/-- Without the cuts the pass is `rewrite`. -/
theorem decls_fst (plan : Decl → Option Plan) (m : Module) :
    { m with decls := (m.decls.map fun d => (runDecl plan d, site (outerCalls m) d (plan d))).map (·.1) } = rewrite plan m := by
  simp only [rewrite, List.map_map, Function.comp_def]

/-- The rewriting changes no signature. -/
theorem runModule_externSigs (plan : Decl → Option Plan) (m : Module) : (runModule plan m).externSigs = m.externSigs := by
  unfold runModule; split
  · exact OutlineProofs.run_externSigs _ _
  · rfl

/-- The declarations rewritten, each still in one piece. -/
theorem rewrite_modRefines (spec : RangeShimSpec ext) (plan : Decl → Option Plan) (hc : clear m = true) (ht : typed m = true)
    (X : ObjExt m.externSigs ext) : ModRefines ext entryAdm m (rewrite plan m) := by
  have S : Shims (progOf ext (rewrite plan m)) := ⟨spec, fun f hf => by
    change (rewrite plan m).decls.find? _ = none
    rw [find_run, Option.map_eq_none_iff, List.find?_eq_none]
    intro d hd hn
    have := List.all_eq_true.mp hc d hd
    rw [eq_of_beq hn] at this
    simp [hf] at this⟩
  intro fn d hd
  refine ⟨runDecl plan d, by rw [find_run, hd]; rfl, run_params d, fun roots e h Q hA _ H => ?_⟩
  have hname : (d.name == fn) = true := by have := List.find?_some hd; exact this
  exact (enter_ok S (by rw [eq_of_beq hname]; exact hd) hA.1 hA.2.1
    (typed_run (simulation S) ht X (List.mem_of_find?_eq_some hd) hA.2 H)).mono fun _ _ hq => hq.1

/-- **The pass is sound for every planner.** `ObjExt`: the functions outside the module keep to their signatures. -/
theorem runModule_passSound (spec : RangeShimSpec ext) (plan : Decl → Option Plan) :
    PassSound ext entryAdm (fun m => ObjExt m.externSigs ext) (runModule plan) := by
  refine fun m X => ⟨by show ObjExt (runModule plan m).externSigs ext; rw [runModule_externSigs]; exact X, ?_⟩
  rw [runModule_eq]
  split
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    exact (rewrite_modRefines spec plan hc.1 hc.2 X).trans (decls_fst plan m ▸ OutlineProofs.run_modRefines ext entryAdm _ m)
  · exact ModRefines.refl _ _ _

/-- No declaration has a plan, so the pass changes nothing. -/
def idle (plan : Decl → Option Plan) (m : Module) : Bool := m.decls.all fun d => (plan d).isNone

theorem runModule_idle (h : idle plan m = true) : runModule plan m = m := by
  have same : (m.decls.map fun d => (runDecl plan d, site (outerCalls m) d (plan d))) = m.decls.map (·, none) :=
    List.map_congr_left fun d hd => by
      have := List.all_eq_true.mp h d hd
      rw [Option.isNone_iff_eq_none] at this
      simp [runDecl, site, this]
  rw [runModule_eq, same, OutlineProofs.run_idle]
  split <;> rfl

end LeanNative.Proofs.Passes.RangeSpecRules
