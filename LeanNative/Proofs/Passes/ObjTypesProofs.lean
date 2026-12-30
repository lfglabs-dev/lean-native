import LeanNative.Analysis.ObjTypes
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Ingest.LCNFConform

/-!
# Variables declared `.obj` hold objects (`LeanNative.Proofs.Passes.ObjTypesProofs`)

A law about a C function must hold for every argument that it quantifies over. `lean_is_scalar` looks at the
lowest bit of its argument, so its law can only speak of objects, and whoever applies the law has to show
that the argument is one. `typed_run` shows it for a module that passes `ObjTypes.typed`. It is an induction
principle for the runs of `OmniEval`, stronger than the plain one: its steps (`Rules`) also get the fact that
variables declared `.obj` hold objects, at each place where a pass may insert a test.

Two things come from outside. `objAdm`: a function is entered with objects in its object parameters.
`ObjExt`: a function outside the module that gets objects where its C signature has them returns an object
if its signature says so, and leaves only objects in the object fields of the heap.
-/

namespace LeanNative.Proofs.Passes.ObjTypes
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Analysis.ObjTypes
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Ingest (isObjVal HeapConf)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-- Every variable of `G` holds an object: a `Nat` (`.imm`) or a pointer. -/
def Objs (G : List VarId) (e : VarEnv) : Prop := ∀ x ∈ G, ∃ v, e.lookup? x = some v ∧ isObjVal v = true

/-- Values that fit a signature: one for each parameter, and an object where the parameter is one. -/
def Fit : List Bool → List Val → Prop
  | [], [] => True
  | b :: bs, v :: vs => (b = true → isObjVal v = true) ∧ Fit bs vs
  | _, _ => False

/-- Assumed, not checked: the C functions outside the module keep to their signatures, as far as these say
    what is an object. It holds for all arguments that fit; about others nothing is assumed.
    A slot that C has allocated but not yet set is no exception: an odd content reads as `.imm`, an even one as
    `.ptr`, and `isObjVal` does not ask that the pointer is live. -/
def ObjExt (sigs : List (String × List LNIRType × LNIRType)) (ext : ExtOracle) : Prop :=
  ∀ f s, outside sigs f = some s → ∀ vs h Q, Fit s.1 vs → HeapConf h → ext f vs h Q →
    ext f vs h fun v h' => Q v h' ∧ (s.2 = true → isObjVal v = true) ∧ HeapConf h'

/-- `ObjExt` for two oracles: on arguments that fit, `ext'` can do what `ext` does. It serves a proof that knows only
    of `ext'` what a checked module can ask of it. -/
def ObjExtTo (sigs : List (String × List LNIRType × LNIRType)) (ext ext' : ExtOracle) : Prop :=
  ∀ f s, outside sigs f = some s → ∀ vs h Q, Fit s.1 vs → HeapConf h → ext f vs h Q →
    ext' f vs h fun v h' => Q v h' ∧ (s.2 = true → isObjVal v = true) ∧ HeapConf h'

/-- On entry the parameters declared `.obj` hold objects, and so do the object fields of the heap. -/
def objAdm : DeclAdmitted := fun _ ps _ e h => Objs (objParams ps) e ∧ HeapConf h

/-- `P` is closed under the steps of `OmniEval`. Where a value is bound under the type `.obj`, or a parameter
    list is bound, the step may also use that the variables declared `.obj` hold objects. -/
structure Rules (prog : ProgEnv) (P : VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop) : Prop where
  ret {env jps h x v Q} : env.lookup? x = some v → valWellFormed h v = true → Q v h → P env jps h (.ret x) Q
  letLit {env jps h dst ty lit k Q} : P (env.bind dst (evalLit lit)) jps h k Q →
      P env jps h (.letLit dst ty lit k) Q
  letOp {env jps h dst ty op args argVals v k Q} : args.mapM env.lookup? = some argVals →
      evalPrimOp op argVals h = some v → ((ty == .obj && !isFnAddr op) = true → isObjVal v = true) →
      P (env.bind dst v) jps h k Q → P env jps h (.letOp dst ty op args k) Q
  alloc {env jps h h' dst tag objs scalars objVals scPairs v k Q} : objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapAlloc h tag objVals (layoutScalars scPairs) = some (v, h') → P (env.bind dst v) jps h' k Q →
      P env jps h (.alloc dst tag objs scalars k) Q
  reuse {env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q} : env.lookup? slot = some slotVal →
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapReuse h slotVal tag objVals (layoutScalars scPairs) = some (v, h') → P (env.bind dst v) jps h' k Q →
      P env jps h (.reuse dst slot tag objs scalars k) Q
  rcInc {env jps h h' src v n k Q} : env.lookup? src = some v → heapRcInc h v n = some h' →
      P env jps h' k Q → P env jps h (.rcInc src n k) Q
  rcDec {env jps h h' src v n k Q} : env.lookup? src = some v → heapRcDec h v n = some h' →
      P env jps h' k Q → P env jps h (.rcDec src n k) Q
  callInternal {env jps h dst ty fn args argVals d calleeEnv k Q Qmid} : args.mapM env.lookup? = some argVals →
      prog.decls.find? (·.name == fn) = some d → bindParamList d.params argVals [] = some calleeEnv →
      Objs (objParams d.params) calleeEnv → P calleeEnv [] h d.body Qmid →
      (∀ v hMid, Qmid v hMid → (ty == .obj) = true → isObjVal v = true) →
      (∀ v hMid, Qmid v hMid → P (env.bind dst v) jps hMid k Q) →
      P env jps h (.call dst ty fn args k) Q
  callExtern {env jps h dst ty fn args argVals k Q Qmid} : args.mapM env.lookup? = some argVals →
      prog.decls.find? (·.name == fn) = none → prog.extCall fn argVals h Qmid →
      (∀ v hMid, Qmid v hMid → (ty == .obj) = true → isObjVal v = true) →
      (∀ v hMid, Qmid v hMid → P (env.bind dst v) jps hMid k Q) →
      P env jps h (.call dst ty fn args k) Q
  cases {env jps h scrut scrutVal alts default? env' branch Q} : env.lookup? scrut = some scrutVal →
      matchCases scrutVal h env alts default? = some (env', branch) → P env' jps h branch Q →
      P env jps h (.cases scrut alts default?) Q
  jp {env jps h id params body k Q} :
      P env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k Q →
      P env jps h (.jp id params body k) Q
  jmp {env jps h id args argVals params capEnv capJps body env' Q} : args.mapM env.lookup? = some argVals →
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) →
      bindParamList params argVals capEnv = some env' → Objs (objParams params) env' →
      P env' (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q →
      P env jps h (.jmp id args) Q
  guardTrue {env jps h cond fast refFallback Q} : evalGuard cond env h = some true →
      P env jps h fast Q → P env jps h (.guard cond fast refFallback) Q
  guardFalse {env jps h cond fast refFallback Q} : evalGuard cond env h = some false →
      P env jps h refFallback Q → P env jps h (.guard cond fast refFallback) Q

/-! ## Environments -/

variable {G : List VarId} {e : VarEnv} {x y : VarId} {v : Val}

theorem mem_bindTy {b : Bool} (h : y ∈ bindTy G x b) : (y = x ∧ b = true) ∨ (y ≠ x ∧ y ∈ G) := by
  unfold bindTy at h
  by_cases e : y = x
  · subst e
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i hc; exact absurd (List.contains_iff_mem.mpr h) hc
    · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨e, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact (List.mem_filter.mp h).1
      · exact h
    · exact (List.mem_cons.mp h).resolve_left e

theorem Objs.bind (h : Objs G e) {b : Bool} (hv : b = true → isObjVal v = true) : Objs (bindTy G x b) (e.bind x v) := by
  intro y hy
  rcases mem_bindTy hy with ⟨rfl, hb⟩ | ⟨hn, hy⟩
  · exact ⟨v, by rw [lookup_bind, ite_eq_left rfl], hv hb⟩
  · obtain ⟨w, hw, ho⟩ := h y hy
    exact ⟨w, by rw [lookup_bind, ite_eq_right hn, hw], ho⟩

theorem Objs.nil : Objs [] e := fun _ h => by cases h

theorem Objs.args (h : Objs G e) : ∀ {bs : List Bool} {xs : List VarId} {vs : List Val}, argsOk G bs xs = true →
    xs.mapM e.lookup? = some vs → Fit bs vs
  | [], [], _, _, hm => by cases hm; trivial
  | [], _ :: _, _, ha, _ => by cases ha
  | _ :: _, [], _, ha, _ => by cases ha
  | b :: bs, x :: xs, _, ha, hm => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := mapM_cons_some hm
    simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
    refine ⟨fun hb => ?_, h.args ha.2 h2⟩
    rcases ha.1 with hf | hc
    · rw [hf] at hb; cases hb
    · obtain ⟨w, hw, ho⟩ := h x (List.contains_iff_mem.mp hc)
      rw [h1] at hw; cases hw; exact ho

theorem Objs.params : ∀ {ps : List Param} {vs : List Val} {G : List VarId} {e e' : VarEnv}, Objs G e →
    Fit (ps.map (·.ty == .obj)) vs → bindParamList ps vs e = some e' → Objs (bindParams G ps) e'
  | [], [], _, _, _, h, _, hb => by cases hb; exact h
  | [], _ :: _, _, _, _, _, hf, _ => hf.elim
  | _ :: _, [], _, _, _, _, hf, _ => hf.elim
  | p :: ps, v :: vs, _, _, _, h, hf, hb => Objs.params (ps := ps) (h.bind hf.1) hf.2 hb

theorem Objs.all (h : Objs G e) {xs : List VarId} {vs : List Val} (ha : xs.all G.contains = true)
    (hm : xs.mapM e.lookup? = some vs) : ∀ v ∈ vs, isObjVal v = true := by
  induction xs generalizing vs with
  | nil => cases hm; intro v hv; cases hv
  | cons x xs ih =>
    obtain ⟨v, vs, h1, h2, rfl⟩ := mapM_cons_some hm
    simp only [List.all_cons, Bool.and_eq_true] at ha
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨u, hu, ho⟩ := h x (List.contains_iff_mem.mp ha.1)
      rw [h1] at hu; cases hu; exact ho
    · exact ih ha.2 h2 w hw

theorem Objs.binds (b : Bool) : ∀ {xs : List VarId} {vs : List Val} {G : List VarId} {e : VarEnv}, Objs G e →
    xs.length = vs.length → (b = true → ∀ v ∈ vs, isObjVal v = true) →
    Objs (xs.foldl (bindTy · · b) G) ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) e)
  | [], [], _, _, h, _, _ => h
  | [], _ :: _, _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _ => by cases hl
  | x :: xs, v :: vs, _, _, h, hl, hv =>
    Objs.binds b (xs := xs) (h.bind (fun hb => hv hb v (List.mem_cons_self ..))) (by simpa using hl)
      fun hb w hw => hv hb w (List.mem_cons_of_mem _ hw)

/-! ## Values and heaps -/

theorem objOp_obj {op : PrimOp} {xs : List VarId} {vs : List Val} {h : Heap} (hG : Objs G e) (hh : HeapConf h)
    (ho : objOp G op xs = true) (hm : xs.mapM e.lookup? = some vs) (hv : evalPrimOp op vs h = some v) :
    isObjVal v = true := by
  match op, xs, ho with
  | .copy, [x], ho =>
    have := hG.all (xs := [x]) (by simpa [objOp] using ho) hm
    obtain ⟨w, ws, _, h2, rfl⟩ := mapM_cons_some hm
    obtain rfl : ws = [] := by simpa [eq_comm] using h2
    simp only [evalPrimOp, Option.ite_none_right_eq_some, Option.some.injEq] at hv
    exact hv.2 ▸ this _ (List.mem_cons_self ..)
  | .box s, _, _ =>
    rcases vs with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> try cases w
    all_goals simp only [evalPrimOp, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at hv
    exact hv.2 ▸ rfl
  | .projObj i, _, _ =>
    rcases vs with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> try cases w
    all_goals simp only [evalPrimOp, reduceCtorEq] at hv
    obtain ⟨o, hl, hi⟩ := Option.bind_eq_some_iff.mp hv
    exact HeapConf.lookup hh hl _ (List.mem_of_getElem? hi)

theorem alloc_obj {h h' : Heap} {t : Nat} {os ss} (ha : heapAlloc h t os ss = some (v, h')) : isObjVal v = true := by
  unfold heapAlloc at ha
  split at ha <;> cases ha
  rfl

theorem reuse_conf {h h' : Heap} {s : Val} {t : Nat} {os ss} (hh : HeapConf h) (ho : ∀ v ∈ os, isObjVal v = true)
    (hr : heapReuse h s t os ss = some (v, h')) : isObjVal v = true ∧ HeapConf h' := by
  unfold heapReuse at hr
  split at hr
  · exact ⟨alloc_obj hr, hh.alloc ho hr⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨o, hl, hr⟩ := hr
    split at hr
    · obtain ⟨g, hg, hr⟩ := Option.bind_eq_some_iff.mp hr
      have hg := (LeanNative.Proofs.Lowering.ObjRel.heapRcDec_preservesW HeapConf
        (fun h b o k hl _ hp => hp.writeCell b (fun v hv => hp.lookup hl v hv))
        (fun h b o _ hp => hp.eraseCell b) h.cells.length).2 _ _ _ hg (hh.eraseCell _)
      split at hr
      · cases hr
      · split at hr
        · cases hr; exact ⟨rfl, hg.writeCell _ ho⟩
        · exact ⟨alloc_obj hr, hg.alloc ho hr⟩
    · obtain ⟨g, hg, hr⟩ := Option.bind_eq_some_iff.mp hr
      exact ⟨alloc_obj hr, (hh.rcDec hg).alloc ho hr⟩
  · cases hr

/-! ## Join points and branches -/

/-- The join points in scope passed the check, each in its own scope. -/
def Scope (sg : String → Option Sig) (ret : Bool) : Joins → JPEnv → Prop
  | [], [] => True
  | (j, ps) :: js, .mk i qs env jps b :: rest => (j = i ∧ ps = qs) ∧ (∃ G js', Objs G env ∧ Scope sg ret js' jps ∧
      check sg ret ((i, qs) :: js'.filter (·.1 != i)) (bindParams G qs) b = true) ∧ Scope sg ret js rest
  | _, _ => False
termination_by _ jps => sizeOf jps

variable {sg : String → Option Sig} {ret : Bool} {js : Joins} {jps : JPEnv}

theorem Scope.nil : Scope sg ret [] [] := by rw [Scope]; trivial

theorem Scope.cons {js' G env rest j ps b} (h1 : Objs G env) (h2 : Scope sg ret js' jps)
    (h3 : check sg ret ((j, ps) :: js'.filter (·.1 != j)) (bindParams G ps) b = true) (h4 : Scope sg ret js rest) :
    Scope sg ret ((j, ps) :: js) (.mk j ps env jps b :: rest) := by
  rw [Scope]; exact ⟨⟨rfl, rfl⟩, ⟨G, js', h1, h2, h3⟩, h4⟩

theorem Scope.filter (j : JoinPointId) : ∀ {jps : JPEnv} {js : Joins}, Scope sg ret js jps →
    Scope sg ret (js.filter (·.1 != j)) (jps.filter (·.id != j))
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp [Scope] at h
  | .mk i qs env jps b :: rest, (i', ps) :: js, h => by
    rw [Scope] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨G, js', h1, h2, h3⟩, h4⟩ := h
    have ih := Scope.filter j h4
    by_cases c : i' = j
    · simpa [JPEntry.id, c] using ih
    · simp only [JPEntry.id, List.filter_cons, bne_iff_ne.mpr c, ite_true]
      exact .cons h1 h2 h3 ih

theorem Scope.find {j ps env jps' b} : ∀ {jps : JPEnv} {js : Joins}, Scope sg ret js jps →
    jps.find? (·.id == j) = some (.mk j ps env jps' b) →
    js.find? (·.1 == j) = some (j, ps) ∧ ∃ G js', Objs G env ∧ Scope sg ret js' jps' ∧
      check sg ret ((j, ps) :: js'.filter (·.1 != j)) (bindParams G ps) b = true
  | [], _, _, hf => by cases hf
  | _ :: _, [], h, _ => by simp [Scope] at h
  | .mk i qs env jps b :: rest, (i', ps) :: js, h, hf => by
    rw [Scope] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨G, js', h1, h2, h3⟩, h4⟩ := h
    by_cases c : i' = j
    · subst c
      simp only [List.find?_cons, JPEntry.id, beq_self_eq_true, Option.some.injEq, JPEntry.mk.injEq, true_and] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨by simp, _, _, h1, h2, h3⟩
    · simp only [List.find?_cons, JPEntry.id, beq_eq_false_iff_ne.mpr c] at hf ⊢
      exact Scope.find h4 hf

theorem branch {h : Heap} (hh : HeapConf h) (hG : Objs G e) {d : Option Code} {e' : VarEnv} {b : Code}
    (hd : ∀ c, d = some c → check sg ret js G c = true) : ∀ {alts : List (Alt Code)},
    checkAlts sg ret js G alts = true → matchCases v h e alts d = some (e', b) →
    ∃ G', Objs G' e' ∧ check sg ret js G' b = true := by
  intro alts w m
  induction alts with
  | nil =>
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at m
    obtain ⟨c, hc, rfl, rfl⟩ := m
    exact ⟨G, hG, hd c hc⟩
  | cons a rest ih =>
  cases a with
  | litAlt _ c =>
    simp only [checkAlts, Bool.and_eq_true] at w
    simp only [matchCases] at m
    split at m
    · cases m; exact ⟨G, hG, w.1⟩
    · exact ih w.2 m
  | ctorAlt tag os ss c =>
    simp only [checkAlts, Bool.and_eq_true] at w
    simp only [matchCases] at m
    split at m
    · split at m
      · next g =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at g
        cases m
        obtain ⟨⟨_, rfl⟩, rfl⟩ := g
        exact ⟨G, hG, by simpa using w.1⟩
      · exact ih w.2 m
    · split at m
      · cases m
      · next hl =>
        split at m
        · split at m
          · next g =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at g
            cases m
            obtain ⟨rfl, rfl⟩ := g
            exact ⟨G, hG, by simpa using w.1⟩
          · split at m
            · next g =>
              simp only [beq_iff_eq] at g
              split at m <;> try contradiction
              rename_i vs hf
              cases m
              refine ⟨_, (hG.binds true g fun _ => hh.lookup hl).binds false ?_ (by simp), w.1⟩
              simpa using (ScalarLayout.scalarFields_length hf).symm
            · cases m
        · exact ih w.2 m
    · cases m

/-! ## Runs -/

/-- **In a module that passes the check, variables declared `.obj` hold objects in every run**: a property that
    is closed under `Rules`, which hand out this fact, holds of the run. -/
theorem typed_eval {m : Module} {ext ext' : ExtOracle} {P : VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop}
    (R : Rules (progOf ext' m) P) (T : typed m = true) (X : ObjExtTo m.externSigs ext ext')
    {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} (H : OmniEval (progOf ext m) e jps h c Q) :
    ∀ {ret js G}, Objs G e → Scope (sigOf m) ret js jps → HeapConf h → check (sigOf m) ret js G c = true →
      P e jps h c fun v t => Q v t ∧ (ret = true → isObjVal v = true) ∧ HeapConf t := by
  induction H with
  | @ret env jps h x v Q hx hw hq =>
    intro ret js G hG _ hh w
    refine R.ret hx hw ⟨hq, fun hr => ?_, hh⟩
    simp only [check, hr, Bool.not_true, Bool.false_or] at w
    obtain ⟨u, hu, ho⟩ := hG x (List.contains_iff_mem.mp w)
    rw [hx] at hu; cases hu; exact ho
  | @letLit env jps h x ty l k Q _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    refine R.letLit (ih (hG.bind fun ht => ?_) hS hh w.2)
    have w1 := w.1
    simp only [bne, ht, Bool.not_true, Bool.false_or] at w1
    cases l <;> first | rfl | cases w1
  | @letOp env jps h x ty op xs vs v k Q ha ho _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    have hv : (ty == .obj && !isFnAddr op) = true → isObjVal v = true := fun hb => by
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
      have w1 := w.1
      simp only [bne, hb.1, hb.2, Bool.not_true, Bool.false_or] at w1
      exact objOp_obj hG hh w1 ha ho
    exact R.letOp ha ho hv (ih (hG.bind hv) hS hh w.2)
  | alloc a b c _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    exact R.alloc a b c (ih (hG.bind fun _ => alloc_obj c) hS (hh.alloc (hG.all w.1 a) c) w.2)
  | reuse a b c d _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    have r := reuse_conf hh (hG.all w.1 b) d
    exact R.reuse a b c d (ih (hG.bind fun _ => r.1) hS r.2 w.2)
  | rcInc a b _ ih =>
    intro ret js G hG hS hh w
    simp only [check] at w
    exact R.rcInc a b (ih hG hS (hh.rcInc b) w)
  | rcDec a b _ ih =>
    intro ret js G hG hS hh w
    simp only [check] at w
    exact R.rcDec a b (ih hG hS (hh.rcDec b) w)
  | @callInternal env jps h dst ty fn args vs d ce k Q Qmid ha hd hb _ _ ih ihk =>
    intro ret js G hG hS hh w
    have sig : sigOf m fn = some (d.params.map (·.ty == .obj), d.retTy == .obj) := by
      simp only [sigOf, show m.decls.find? (·.name == fn) = some d from hd]
    simp only [check, sig, Bool.and_eq_true] at w
    have hp := Objs.nil.params (hG.args w.1.1 ha) hb
    have hv : ∀ v t, (Qmid v t ∧ ((d.retTy == .obj) = true → isObjVal v = true) ∧ HeapConf t) →
        (ty == .obj) = true → isObjVal v = true := fun v t hq ht => by
      have w1 := w.1.2
      simp only [bne, ht, Bool.not_true, Bool.false_or] at w1
      exact hq.2.1 w1
    refine R.callInternal ha hd hb hp (ih hp .nil hh ?_) hv fun v t hq =>
      ihk v t hq.1 (hG.bind (hv v t hq)) hS hq.2.2 w.2
    exact List.all_eq_true.mp T d (List.mem_of_find?_eq_some hd)
  | @callExtern env jps h dst ty fn args vs k Q Qmid ha hd hx _ ihk =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    split at w
    · next s hs =>
      have hs : outside m.externSigs fn = some s := by
        simpa only [sigOf, show m.decls.find? (·.name == fn) = none from hd] using hs
      rw [Bool.and_eq_true] at w
      have hv : ∀ v t, (Qmid v t ∧ (s.2 = true → isObjVal v = true) ∧ HeapConf t) →
          (ty == .obj) = true → isObjVal v = true := fun v t hq ht => by
        have w1 := w.1.2
        simp only [bne, ht, Bool.not_true, Bool.false_or] at w1
        exact hq.2.1 w1
      exact R.callExtern ha hd (X fn s hs vs h Qmid (hG.args w.1.1 ha) hh hx) hv fun v t hq =>
        ihk v t hq.1 (hG.bind (hv v t hq)) hS hq.2.2 w.2
    · simp at w
  | @cases env jps h x v alts d e' b Q hx hm _ ih =>
    intro ret js G hG hS hh w
    have ⟨wa, wd⟩ : checkAlts (sigOf m) ret js G alts = true ∧ ∀ c, d = some c → check (sigOf m) ret js G c = true := by
      cases d with
      | none => simp only [check] at w; exact ⟨w, by simp⟩
      | some c => simp only [check, Bool.and_eq_true] at w; exact ⟨w.1, by rintro _ ⟨⟩; exact w.2⟩
    obtain ⟨G', hG', w'⟩ := branch hh hG wd wa hm
    exact R.cases hx hm (ih hG' hS hh w')
  | jp _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    exact R.jp (ih hG (.cons hG hS w.1 (hS.filter _)) hh w.2)
  | jmp ha hf hb _ ih =>
    intro ret js G hG hS hh w
    obtain ⟨hj, G', js', hG', hS', w'⟩ := hS.find hf
    simp only [check, hj] at w
    have a := hG.args w ha
    exact R.jmp ha hf hb (Objs.nil.params a hb) (ih (hG'.params a hb) (.cons hG' hS' w' (hS'.filter _)) hh w')
  | guardTrue a _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    exact R.guardTrue a (ih hG hS hh w.1)
  | guardFalse a _ ih =>
    intro ret js G hG hS hh w
    simp only [check, Bool.and_eq_true] at w
    exact R.guardFalse a (ih hG hS hh w.2)

/-- The run of a declaration of a checked module, entered as `objAdm` says. -/
theorem typed_run {m : Module} {ext ext' : ExtOracle} {P : VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop}
    (R : Rules (progOf ext' m) P) (T : typed m = true) (X : ObjExtTo m.externSigs ext ext') {d : Decl}
    (hd : d ∈ m.decls) {f : String} {roots : List Addr} {h : Heap} {Q : Val → Heap → Prop}
    (A : objAdm f d.params roots e h) (H : OmniEval (progOf ext m) e [] h d.body Q) :
    P e [] h d.body fun v t => Q v t ∧ ((d.retTy == .obj) = true → isObjVal v = true) ∧ HeapConf t :=
  typed_eval R T X H A.1 .nil A.2 (List.all_eq_true.mp T d hd)

end LeanNative.Proofs.Passes.ObjTypes
