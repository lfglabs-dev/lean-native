import LeanNative.Driver.ReplaceGate
import LeanNative.Proofs.Replace.InstallProof

/-! # `callsWithWords` gives the premise of `install_source`

`installed_program`: what holds for the program in which `f` is the source function, and in which nothing at all is known
about a call of `f` with something else than one word for each parameter, holds for the module with the kernel. -/

namespace LeanNative.Replace
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics Gate

/-- A scalar type fixes the form of the value. Nothing is said about the value of an `.obj` or `.unit`. -/
def HasTy (v : Semantics.Val) : LNIRType → Prop
  | .scalar s => ∃ b, v = .word s b
  | _ => True

/-- Two lists of one length, with `R` between the elements. -/
def Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Each R as bs
  | _, _ => False

def Fits (v : Semantics.Val) (t : Option LNIRType) : Prop := ∀ ty, t = some ty → HasTy v ty

def EnvOK (ts : Types) (env : VarEnv) : Prop := ∀ x v, env.lookup? x = some v → Fits v (ts.lookup x)

mutual

/-- A join point has its declared types, and its body is checked in its own scope. -/
def JoinOK (m : Module) (ret : LNIRType) : JoinPointId × List LNIRType → JPEntry → Prop
  | e, .mk j ps env jps b => e = (j, ps.map (·.ty)) ∧ ∃ ts js', EnvOK ts env ∧ JoinsOK m ret js' jps ∧
      wordCalls m ret ((j, ps.map (·.ty)) :: js'.filter (·.1 != j)) (bound ts (paramTys ps)) b = true

/-- So have those in scope, one by one. -/
def JoinsOK (m : Module) (ret : LNIRType) : Joins → List JPEntry → Prop
  | [], [] => True
  | e :: js, x :: rest => JoinOK m ret e x ∧ JoinsOK m ret js rest
  | [], _ :: _ | _ :: _, [] => False

end

theorem EnvOK.bind {ts env x v ty} (h : EnvOK ts env) (hv : HasTy v ty) : EnvOK ((x, ty) :: ts) (env.bind x v) := by
  intro y w hw t ht
  rw [lookup_bind] at hw
  by_cases e : y = x
  · subst e; simp at hw ht; subst hw ht; exact hv
  · have : (y == x) = false := by simpa using e
    simp only [List.lookup, this] at ht
    exact h y w (by simpa [e] using hw) t ht

theorem bound_cons (ts : Types) (a) (l : Types) : bound ts (a :: l) = bound (a :: ts) l := by simp [bound]

/-- Values looked up have the types looked up. -/
theorem EnvOK.args {ts env} (h : EnvOK ts env) : ∀ {xs : List VarId} {vs}, xs.mapM env.lookup? = some vs →
    Each Fits vs (xs.map (List.lookup · ts))
  | [], _, e => by simp at e; subst e; exact trivial
  | x :: xs, _, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨v, hv, vs, hvs, rfl⟩ := e
    exact ⟨h x v hv, h.args hvs⟩

theorem EnvOK.params {ts env} (h : EnvOK ts env) : ∀ {ps : List Param} {vs env'},
    Each Fits vs (ps.map (some ·.ty)) → bindParamList ps vs env = some env' → EnvOK (bound ts (paramTys ps)) env'
  | [], [], _, _, e => by simp [bindParamList] at e; subst e; simpa [bound, paramTys] using h
  | p :: ps, _ :: _, _, ⟨hv, hvs⟩, e => by
    rw [paramTys, List.map_cons, bound_cons]
    exact (h.bind (hv _ rfl)).params hvs e

theorem HasTy.prim {op vs heap v ts ty} (e : evalPrimOp op vs heap = some v) (h : Each Fits vs ts)
    (t : primTy? op ts = some ty) : HasTy v ty := by
  unfold evalPrimOp at e
  split at e
  case h_1 =>
    match ts, h with
    | [_], ⟨a, _⟩ => simp only [primTy?] at t; split at e <;> cases e; exact a _ t
  all_goals first
    | (cases e; done)
    | (simp only [primTy?, Option.some.injEq] at t
       subst t
       first
       | exact trivial
       | (simp only [HasTy]
          first
          | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; grind)
          | grind
          | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
             obtain ⟨_, _, e⟩ := e
             split at e
             · cases e
             · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e; exact ⟨_, (Option.some.inj e).symm⟩)))

theorem HasTy.lit (l : Lit) : HasTy (evalLit l) (litTy l) := by
  cases l <;> simp [evalLit, litTy, HasTy]

theorem JoinsOK.filter {m ret js jps} (h : JoinsOK m ret js jps) (j : JoinPointId) :
    JoinsOK m ret (js.filter (·.1 != j)) (jps.filter (·.id != j)) := by
  induction jps generalizing js with
  | nil => cases js with | nil => simp [JoinsOK] | cons => simp [JoinsOK] at h
  | cons x rest ih =>
    obtain ⟨j', ps, env, jps', b⟩ := x
    cases js with
    | nil => simp [JoinsOK] at h
    | cons e js =>
      simp only [JoinsOK, JoinOK] at h
      obtain ⟨⟨rfl, hb⟩, hr⟩ := h
      by_cases e : j' = j
      · simpa [JPEntry.id, e] using ih hr
      · simp only [JPEntry.id, List.filter_cons, bne_iff_ne.mpr e, ite_true, JoinsOK, JoinOK]; exact ⟨⟨trivial, hb⟩, ih hr⟩

theorem JoinsOK.find {m ret js jps j ps env jps' b} (h : JoinsOK m ret js jps)
    (e : jps.find? (·.id == j) = some (.mk j ps env jps' b)) :
    js.find? (·.1 == j) = some (j, ps.map (·.ty)) ∧ ∃ ts js', EnvOK ts env ∧ JoinsOK m ret js' jps' ∧
      wordCalls m ret ((j, ps.map (·.ty)) :: js'.filter (·.1 != j)) (bound ts (paramTys ps)) b = true := by
  induction jps generalizing js with
  | nil => cases e
  | cons x rest ih =>
    obtain ⟨j', ps', env', jps₁, b'⟩ := x
    cases js with
    | nil => simp [JoinsOK] at h
    | cons d js =>
      simp only [JoinsOK, JoinOK] at h
      obtain ⟨⟨rfl, hb⟩, hr⟩ := h
      by_cases c : j' = j
      · subst c
        simp only [List.find?_cons, JPEntry.id, beq_self_eq_true, Option.some.injEq, JPEntry.mk.injEq, true_and] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨by simp, hb⟩
      · simp only [List.find?_cons, JPEntry.id, beq_eq_false_iff_ne.mpr c] at e ⊢
        exact ih hr e

theorem EnvOK.objs {ts env} (h : EnvOK ts env) : ∀ (os : List VarId) (vs : List Semantics.Val), os.length = vs.length →
    EnvOK (bound ts (os.map (·, .obj))) ((os.zip vs).foldl (fun e (x, v) => e.bind x v) env)
  | [], [], _ => by simpa [bound] using h
  | o :: os, v :: vs, l => by
    rw [List.map_cons, bound_cons]
    exact (h.bind (ty := .obj) trivial).objs os vs (by simpa using l)

theorem EnvOK.fields {ts env} (h : EnvOK ts env) : ∀ (ss : List (VarId × ScalarTy)) (vs : List (ScalarTy × BitVec 64)),
    ss.map Prod.snd = vs.map Prod.fst →
    EnvOK (bound ts (ss.map fun (x, s) => (x, .scalar s)))
      (((ss.map Prod.fst).zip (vs.map fun (s, bv) => Semantics.Val.word s (s.clamp bv))).foldl (fun e (x, v) => e.bind x v) env)
  | [], [], _ => by simpa [bound] using h
  | (x, s) :: ss, (s', bv) :: vs, l => by
    simp only [List.map_cons, List.cons.injEq] at l
    obtain ⟨rfl, l⟩ := l
    rw [List.map_cons, bound_cons]
    exact (h.bind (ty := .scalar s) ⟨_, rfl⟩).fields ss vs l

theorem EnvOK.branch {m ret js ts env v heap env' b d} (h : EnvOK ts env) (hd : ∀ c, d = some c → wordCalls m ret js ts c = true) :
    ∀ {alts : List (Alt Code)}, wordCallsAlts m ret js ts alts = true → matchCases v heap env alts d = some (env', b) →
    ∃ ts', EnvOK ts' env' ∧ wordCalls m ret js ts' b = true
  | [], _, e => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨c, hc, rfl, rfl⟩ := e
    exact ⟨ts, h, hd c hc⟩
  | .litAlt _ c :: rest, w, e => by
    simp only [wordCallsAlts, Bool.and_eq_true] at w
    simp only [matchCases] at e
    split at e
    · cases e; exact ⟨ts, h, w.1⟩
    · exact h.branch hd w.2 e
  | .ctorAlt tag os ss c :: rest, w, e => by
    simp only [wordCallsAlts, Bool.and_eq_true] at w
    simp only [matchCases] at e
    split at e
    · split at e
      · next g =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at g
        cases e
        obtain ⟨⟨_, rfl⟩, rfl⟩ := g
        exact ⟨ts, h, by simpa [bound] using w.1⟩
      · exact h.branch hd w.2 e
    · split at e
      · cases e
      · split at e
        · split at e
          · next g =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at g
            cases e
            obtain ⟨rfl, rfl⟩ := g
            exact ⟨ts, h, by simpa [bound] using w.1⟩
          · split at e
            · next g =>
              split at e <;> try contradiction
              next hf =>
              cases e
              obtain ⟨m, hm, rfl⟩ := ScalarLayout.scalarFields_words hf
              exact ⟨_, (h.objs os _ (beq_iff_eq.mp g)).fields ss m hm.symm, w.1⟩
            · cases e
        · exact h.branch hd w.2 e
    · cases e

/-- Words come from values of type `i64`. -/
theorem words_of {vs : List Semantics.Val} : ∀ {n : Nat}, Each Fits vs ((List.replicate n i64).map some) →
    ∃ xs : List UInt64, xs.length = n ∧ vs = xs.map word
  | 0, h => by
    cases vs with | nil => exact ⟨[], rfl, rfl⟩ | cons => exact h.elim
  | n + 1, h => by
    rw [List.replicate_succ, List.map_cons] at h
    cases vs with
    | nil => exact h.elim
    | cons =>
      obtain ⟨hv, hs⟩ := h
      obtain ⟨b, rfl⟩ := hv _ rfl
      obtain ⟨xs, l, rfl⟩ := words_of hs
      exact ⟨⟨b⟩ :: xs, by simp [l], rfl⟩

/-- The program before the replacement, with the source function `g` for `f`: a call of `f` with one word for each
    parameter gives the value of `g`. Any other call of `f` may do anything: every postcondition holds after it. -/
def sourceProg (P : ProgEnv) (f : String) (k : K) (g : Fn k.params) : ProgEnv where
  decls := P.decls.filter (·.name != f)
  extCall fn vs heap Q := if fn = f then
      ∀ xs : List UInt64, xs.length = k.params.length → vs = xs.map word → Q (word (apply k.params g xs)) heap
    else P.extCall fn vs heap Q

/-- Not checked: a function outside the module that is called with words of its scalar argument types returns a word of its
    type, if that is a scalar type. For objects `HasTy` says nothing, neither here nor below. -/
def OutsideOK (m : Module) (P : ProgEnv) : Prop := ∀ fn vs heap Q s, outsideSig? m fn = some s → Each HasTy vs s.1 →
  P.extCall fn vs heap Q → P.extCall fn vs heap fun v t => Q v t ∧ HasTy v s.2

theorem Each.hasTy {vs : List Semantics.Val} : ∀ {ts : List LNIRType}, Each Fits vs (ts.map some) → Each HasTy vs ts
  | [], h => by cases vs with | nil => trivial | cons => exact h.elim
  | _ :: _, h => by cases vs with | nil => exact h.elim | cons => exact ⟨h.1 _ rfl, Each.hasTy h.2⟩

theorem find_filter {ds : List Decl} {f fn : String} (h : fn ≠ f) :
    (ds.filter (·.name != f)).find? (·.name == fn) = ds.find? (·.name == fn) := by
  rw [List.find?_filter]
  congr 1
  funext d
  by_cases e : d.name = fn <;> simp [e, h]

theorem find_removed (ds : List Decl) (f : String) : (ds.filter (·.name != f)).find? (·.name == f) = none := by
  simp [List.find?_eq_none]

/-- For any program `P'` that has the functions of `P` besides `f`, and in which a call of `f` with words does what `k` says. -/
theorem checked_eval {m : Module} {P P' : ProgEnv} {f : String} {k : K} {g : Fn k.params} (sc : k.scalar = true)
    (hg : g = K.denote k) (hP : P.decls = m.decls) (hd' : ∀ fn, fn ≠ f → P'.decls.find? (·.name == fn) = P.decls.find? (·.name == fn))
    (hx' : ∀ fn, fn ≠ f → P'.extCall fn = P.extCall fn) (ok : CallOK P' f k) (chk : callsWithWords f k m = true)
    (out : OutsideOK m P) {env jps heap c Q} (h : OmniEval (sourceProg P f k g) env jps heap c Q) :
    ∀ {ret js ts}, EnvOK ts env → JoinsOK m ret js jps → wordCalls m ret js ts c = true →
      OmniEval P' env jps heap c fun v t => Q v t ∧ HasTy v ret := by
  simp only [callsWithWords, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, beq_iff_eq] at chk
  obtain ⟨⟨df, hf, pf, rf⟩, chk⟩ := chk
  induction h with
  | ret hx hw hq =>
    intro ret js ts he _ w
    simp only [wordCalls, beq_iff_eq] at w
    exact .ret hx hw ⟨hq, he _ _ hx _ w⟩
  | letLit _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls, Bool.and_eq_true, beq_iff_eq] at w
    exact .letLit (ih (he.bind (w.1 ▸ HasTy.lit _)) hj w.2)
  | letOp ha ho _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls, Bool.and_eq_true, beq_iff_eq] at w
    exact .letOp ha ho (ih (he.bind (HasTy.prim ho (he.args ha) w.1)) hj w.2)
  | alloc a b c _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls] at w
    exact .alloc a b c (ih (he.bind (ty := .obj) trivial) hj w)
  | reuse a b c d _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls] at w
    exact .reuse a b c d (ih (he.bind (ty := .obj) trivial) hj w)
  | rcInc a b _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls] at w
    exact .rcInc a b (ih he hj w)
  | rcDec a b _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls] at w
    exact .rcDec a b (ih he hj w)
  | @callInternal env jps heap dst ty fn args vs d env' c Q Qmid ha hd hb _ _ ih ihk =>
    intro ret js ts he hj w
    have nf : fn ≠ f := by rintro rfl; rw [sourceProg, find_removed] at hd; cases hd
    rw [sourceProg, find_filter nf, hP] at hd
    simp only [wordCalls, callFits, hd, Bool.and_eq_true, beq_iff_eq] at w
    obtain ⟨⟨wa, wt⟩, w⟩ := w
    have e0 : EnvOK [] [] := by intro x v hv; simp [VarEnv.lookup?] at hv
    have a := he.args ha
    rw [wa] at a
    refine .callInternal ha (by rw [hd' _ nf, hP]; exact hd) hb (ih (e0.params a hb) (by simp [JoinsOK]) (chk d (List.mem_of_find?_eq_some hd))) ?_
    intro v t hq
    exact ihk v t hq.1 (he.bind (wt ▸ hq.2)) hj w
  | @callExtern env jps heap dst ty fn args vs c Q Qmid ha hd hx _ ihk =>
    intro ret js ts he hj w
    by_cases e : fn = f
    · subst e
      simp only [wordCalls, callFits, hf, Bool.and_eq_true, beq_iff_eq] at w
      obtain ⟨⟨wa, wt⟩, w⟩ := w
      have a := he.args ha
      have : df.params.map (some ·.ty) = (df.params.map (·.ty)).map some := by simp
      rw [wa, this, pf] at a
      obtain ⟨xs, l, rfl⟩ := words_of a
      simp only [sourceProg, ite_true] at hx
      have q := hx xs l rfl
      rw [hg, K.denote, apply_curry _ _ _ sc l] at q
      rw [wt, rf] at w ⊢
      exact ok env jps heap args xs dst c _ l ha (ihk _ _ q (he.bind (ty := .scalar .i64) ⟨_, rfl⟩) hj w)
    · rw [sourceProg, find_filter e, hP] at hd
      simp only [wordCalls, callFits, hd, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at w
      obtain ⟨⟨s, hs, wa, rfl⟩, w⟩ := w
      have a := he.args ha
      rw [wa] at a
      simp only [sourceProg, ite_eq_right e] at hx
      refine .callExtern ha (by rw [hd' _ e, hP]; exact hd) (by rw [hx' _ e]; exact out _ _ _ _ _ hs a.hasTy hx) ?_
      intro v t hq
      exact ihk v t hq.1 (he.bind hq.2) hj w
  | @cases env jps heap x v alts d env' b Q hx hm _ ih =>
    intro ret js ts he hj w
    have ⟨wa, wd⟩ : wordCallsAlts m ret js ts alts = true ∧ ∀ c, d = some c → wordCalls m ret js ts c = true := by
      cases d with
      | none => simp only [wordCalls] at w; exact ⟨w, by simp⟩
      | some c => simp only [wordCalls, Bool.and_eq_true] at w; exact ⟨w.1, by rintro _ ⟨⟩; exact w.2⟩
    obtain ⟨ts', he', w'⟩ := he.branch wd wa hm
    exact .cases hx hm (ih he' hj w')
  | jp _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls, Bool.and_eq_true] at w
    exact .jp (ih he (by simp only [JoinsOK, JoinOK]; exact ⟨⟨trivial, _, _, he, hj, w.1⟩, hj.filter _⟩) w.2)
  | jmp ha hf' hb _ ih =>
    intro ret js ts he hj w
    obtain ⟨hjs, ts', js', he', hj', w'⟩ := hj.find hf'
    simp only [wordCalls, hjs, Option.any_some, beq_iff_eq] at w
    have a := he.args ha
    rw [w, List.map_map] at a
    exact .jmp ha hf' hb (ih (he'.params a hb) (by simp only [JoinsOK, JoinOK]; exact ⟨⟨trivial, _, _, he', hj', w'⟩, hj'.filter _⟩) w')
  | guardTrue a _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls, Bool.and_eq_true] at w
    exact .guardTrue a (ih he hj w.1)
  | guardFalse a _ ih =>
    intro ret js ts he hj w
    simp only [wordCalls, Bool.and_eq_true] at w
    exact .guardFalse a (ih he hj w.2)

theorem Each.fits {vs : List Semantics.Val} : ∀ {ps : List Param}, Each HasTy vs (ps.map (·.ty)) → Each Fits vs (ps.map (some ·.ty))
  | [], h => by cases vs with | nil => trivial | cons => exact h.elim
  | _ :: _, h => by cases vs with | nil => exact h.elim | cons => exact ⟨by rintro _ ⟨⟩; exact h.1, Each.fits h.2⟩

theorem EnvOK.start {ps : List Param} {vs env} (args : Each HasTy vs (ps.map (·.ty))) (h : bindParamList ps vs [] = some env) :
    EnvOK (bound [] (paramTys ps)) env :=
  EnvOK.params (ts := []) (by intro x v hv; simp [VarEnv.lookup?] at hv) args.fits h

/-- `P` where a call of `f` has a result only if it passes one `.word .i64` for each parameter: after any other call no
    postcondition holds. -/
def wordsProg (P : ProgEnv) (f : String) (k : K) (g : Fn k.params) : ProgEnv where
  decls := P.decls.filter (·.name != f)
  extCall fn vs heap Q := if fn = f then
      ∃ xs : List UInt64, xs.length = k.params.length ∧ vs = xs.map word ∧ Q (word (apply k.params g xs)) heap
    else P.extCall fn vs heap Q

/-- The check implies the premise of `install_source` at every call: a run of a function of the module that assumes nothing
    about a call of `f` with other arguments is a run in which each call of `f` passes one `.word .i64` for each parameter. -/
theorem every_call_words {m : Module} {P : ProgEnv} {f : String} {k : K} {g : Fn k.params}
    (sc : k.scalar = true) (accepted : g = K.denote k) (hP : P.decls = m.decls)
    (chk : callsWithWords f k m = true) (out : OutsideOK m P)
    {d : Decl} (hd : d ∈ m.decls) {vs env heap Q} (args : Each HasTy vs (d.params.map (·.ty)))
    (start : bindParamList d.params vs [] = some env) (h : OmniEval (sourceProg P f k g) env [] heap d.body Q) :
    OmniEval (wordsProg P f k g) env [] heap d.body fun v t => Q v t ∧ HasTy v d.retTy := by
  have c := chk
  simp only [callsWithWords, Bool.and_eq_true, List.all_eq_true] at c
  refine checked_eval sc accepted hP (fun _ n => find_filter n) (fun _ n => by simp [wordsProg, n]) ?_ chk out h
    (.start args start) (by simp [JoinsOK]) (c.2 d hd)
  intro env jps heap vars xs dst rest Q l hv hr
  refine .callExtern (Qmid := fun v t => v = word (apply k.params g xs) ∧ t = heap) hv (find_removed _ _) ?_ ?_
  · simp only [wordsProg, ite_true]
    exact ⟨xs, l, rfl, rfl, trivial⟩
  · rintro _ _ ⟨rfl, rfl⟩
    have e : apply k.params g xs = k.value xs := by rw [accepted, K.denote, apply_curry _ _ _ sc l]; rfl
    rw [e]; exact hr

/-- The whole program. `m` is the module that goes to `LLVMLower`; it has `lower f k` as its declaration `f`. A declaration
    `d` is started with words of its scalar parameter types, and functions outside the module return words of theirs. The
    result is a word of the declared type if that is a scalar type; about an object nothing is said. -/
theorem installed_program {m : Module} {P : ProgEnv} {f : String} {k : K} {g : Fn k.params} (wf : k.wf = true)
    (sc : k.scalar = true) (accepted : g = K.denote k) (hP : P.decls = m.decls)
    (there : m.decls.find? (·.name == f) = some (lower f k)) (chk : callsWithWords f k m = true) (out : OutsideOK m P)
    {d : Decl} (hd : d ∈ m.decls) {vs env heap Q} (args : Each HasTy vs (d.params.map (·.ty)))
    (start : bindParamList d.params vs [] = some env) (h : OmniEval (sourceProg P f k g) env [] heap d.body Q) :
    OmniEval P env [] heap d.body fun v t => Q v t ∧ HasTy v d.retTy := by
  have c := chk
  simp only [callsWithWords, Bool.and_eq_true, List.all_eq_true] at c
  exact checked_eval sc accepted hP (fun _ _ => rfl) (fun _ _ => rfl) ((lower_ok f k wf sc).2 P (hP ▸ there)) chk out h
    (.start args start) (by simp [JoinsOK]) (c.2 d hd)

end LeanNative.Replace
