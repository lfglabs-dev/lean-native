import LeanNative.Proofs.Passes.EnvCongr
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Transform.JoinSink

/-! Moving the first steps of a join body to its jumps keeps every run.
The steps read the same values from the same heap, so the theorem needs no fact about
the object, its fields or its reference count. It holds for any number of steps, any
operations and any types; the steps are an abstract list. -/
namespace LeanNative.Proofs.Passes.JoinSinkProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform LeanNative.Transform.ScalarJoinArgs
open LeanNative.Transform.CopyForward (binders altBinders optBinders)
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)
open LeanNative.Proofs.Passes.EnvCongr (Reads bindParams_other mapM_agree)

variable {ext : ExtOracle} {m : Module} {prog : ProgEnv} {e o a cap : VarEnv} {js ks : JPEnv}
  {h : Heap} {Q : Val → Heap → Prop} {fresh : VarId → Bool} {S : Splits} {n : Nat} {x : VarId}
  {s : Split} {P : List Step} {r c : Code} {σ : ScalarJoinArgs.Rename} {scope : List VarId}

def results (P : List Step) : List VarId := (P.flatMap Step.binds).map Param.id
def reads (P : List Step) : List VarId := P.flatMap Step.reads

/-! ### The prefix as a list of steps -/

theorem build_take : ∀ w c, build (take w c).1 (take w c).2 = c := by
  intro w c; induction w, c using take.induct <;> simp_all [take, build, Step.code]

theorem build_split (P : List Step) (n : Nat) (r : Code) :
    build (P.take n) (build (P.drop n) r) = build P r := by
  simp only [build, ← List.foldr_append, List.take_append_drop]

theorem drop_build : dropSteps P.length (build P r) = r := by
  induction P with
  | nil => rfl
  | cons s P ih => cases s <;> exact ih

theorem sink_build : sink fresh S n (build P r) = (build P (sink fresh S n r).1, (sink fresh S n r).2) := by
  induction P with
  | nil => rfl
  | cons s P ih => cases s <;> simp only [build, List.foldr_cons, Step.code, sink] at ih ⊢ <;> rw [ih]

theorem results_binders : x ∈ results P → x ∈ binders (build P r) := by
  induction P with
  | nil => simp [results]
  | cons s P ih => cases s <;> simp_all [results, build, Step.code, Step.binds, binders] <;> grind

theorem size_build : sizeOf r ≤ sizeOf (build P r) := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons s P ih =>
    cases s <;> simp only [build, List.foldr_cons, Step.code, Code.letLit.sizeOf_spec, Code.letOp.sizeOf_spec,
      Code.rcInc.sizeOf_spec, Code.rcDec.sizeOf_spec] at ih ⊢ <;> omega

theorem uses_build (hx : x ∉ results P) (h : x ∈ reads P ∨ r.usesVar x = true) :
    (build P r).usesVar x = true := by
  induction P with
  | nil => simpa [reads, build] using h
  | cons s P ih =>
    cases s <;> simp_all [results, reads, build, Step.code, Step.binds, Step.reads, Code.usesVar] <;> grind

/-! ### What a checked split gives -/

structure Valid (s : Split) : Prop where
  nodup : (ids s.params).Nodup
  closed : closed s.outer (ids s.params) s.steps = true
  params : ∀ x ∈ s.outer, x ∉ ids s.params
  results : ∀ x ∈ s.outer, x ∉ results s.steps
  reads : ∀ x ∈ s.outer, x ∈ reads s.steps
  kept : s.kept = keep s.params s.steps s.rest

mutual
theorem bindersTo_eq : ∀ (c : Code) (acc : List VarId), bindersTo acc c = binders c ++ acc
  | .letLit _ _ _ k, acc | .letOp _ _ _ _ k, acc | .alloc _ _ _ _ k, acc | .reuse _ _ _ _ _ k, acc
  | .call _ _ _ _ k, acc | .rcInc _ _ k, acc | .rcDec _ _ k, acc => by
    simp [bindersTo, binders, bindersTo_eq k]
  | .cases _ as df, acc => by simp [bindersTo, binders, altBindersTo_eq as, optBindersTo_eq df]
  | .jp _ _ b k, acc => by simp [bindersTo, binders, ids, bindersTo_eq b, bindersTo_eq k]
  | .guard _ f r, acc => by simp [bindersTo, binders, bindersTo_eq f, bindersTo_eq r]
  | .ret _, _ | .unreachable, _ | .jmp .., _ => by simp [bindersTo, binders]
theorem altBindersTo_eq : ∀ (as : List (Alt Code)) (acc : List VarId), altBindersTo acc as = altBinders as ++ acc
  | [], _ => by simp [altBindersTo, altBinders]
  | .litAlt _ b :: as, acc => by simp [altBindersTo, altBinders, bindersTo_eq b, altBindersTo_eq as]
  | .ctorAlt _ _ _ b :: as, acc => by simp [altBindersTo, altBinders, bindersTo_eq b, altBindersTo_eq as]
theorem optBindersTo_eq : ∀ (df : Option Code) (acc : List VarId), optBindersTo acc df = optBinders df ++ acc
  | none, _ => by simp [optBindersTo, optBinders]
  | some b, acc => by simp [optBindersTo, optBinders, bindersTo_eq b]
end

theorem split_valid {ps : List Param} {b k : Code} (hs : split fresh ps b k = some s) :
    Valid s ∧ s.params = ps ∧ b = build s.steps s.rest ∧
      ∀ x ∈ s.outer, x ∉ ids ps ++ binders b ++ binders k := by
  rw [split_eq] at hs
  split at hs <;> try contradiction
  rename_i steps rest hc
  dsimp only at hs
  split at hs <;> try contradiction
  rename_i ok
  obtain ⟨nd, cl, out, _, _⟩ := ok
  cases hs
  have hb : b = build steps rest := by
    rw [candidate_eq] at hc
    split at hc <;> try contradiction
    dsimp only at hc
    split at hc <;> try contradiction
    cases hc
    exact ((build_split _ _ _).trans (build_take _ b)).symm
  simp only [bindersTo_eq, List.append_nil, ← List.append_assoc, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at out
  have sub : ∀ x ∈ results steps, x ∈ binders b := by
    intro x hx
    have := results_binders (r := rest) hx
    rwa [← hb] at this
  exact ⟨⟨nd, cl, fun x hx hp => out x hx (by simp [hp]), fun x hx hp => out x hx (by simp [sub x hp]),
    fun x hx => (List.mem_filter.mp hx).1, rfl⟩, rfl, hb, out⟩

theorem mem_kept (v : Valid s) (hx : x ∈ ids s.params ∨ x ∈ results s.steps) (hu : s.rest.usesVar x = true) :
    x ∈ ids s.kept := by
  rw [v.kept]
  simp only [ids, results, List.mem_map] at hx ⊢
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    exact ⟨p, List.mem_filter.mpr ⟨by simp [hp], hu⟩, rfl⟩

theorem kept_mem (v : Valid s) (hx : x ∈ ids s.kept) : x ∈ ids s.params ∨ x ∈ results s.steps := by
  rw [v.kept] at hx
  simp only [ids, results, List.mem_map] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
  · exact .inl ⟨p, h, rfl⟩
  · exact .inr ⟨p, h, rfl⟩

/-! ### The prefix at a jump -/

/-- The renamed environment `o` shows every name of the prefix the value it has in `a`. -/
def Shows (n : Nat) (a o : VarEnv) (σ : ScalarJoinArgs.Rename) (xs : List VarId) :=
  ∀ y ∈ xs, σ y < n ∧ o.lookup? (σ y) = a.lookup? y

theorem Shows.args {xs ys : List VarId} (w : Shows n a o σ xs) (hy : ∀ y ∈ ys, y ∈ xs) :
    (ys.map σ).mapM o.lookup? = ys.mapM a.lookup? := by
  rw [List.mapM_map]
  exact mapM_agree fun y m => (w y (hy y m)).2

theorem Shows.bind {xs : List VarId} (w : Shows n a o σ xs) (d : VarId) (v : Val) :
    Shows (n+1) (a.bind d v) (o.bind n v) (σ.set d n) (d :: xs) := by
  intro y hy
  by_cases hd : y = d
  · subst hd; exact ⟨by simp [Rename.set], by simp [lookup_bind, Rename.set]⟩
  · obtain ⟨lt, look⟩ := w y ((List.mem_cons.mp hy).resolve_left hd)
    refine ⟨by simp only [Rename.set, hd, ↓reduceIte]; exact Nat.lt_succ_of_lt lt, ?_⟩
    have : σ y ≠ n := Nat.ne_of_lt lt
    simp [lookup_bind, Rename.set, hd, this, look]

/-- Bound to the values that `a` gives them, parameters look as they do in `a`. -/
theorem bind_values : ∀ {ps : List Param} {vs : List Val} {e : VarEnv},
    (ps.map Param.id).mapM a.lookup? = some vs →
    ∃ e', bindParamList ps vs e = some e' ∧
      ∀ x, e'.lookup? x = if x ∈ ps.map Param.id then a.lookup? x else e.lookup? x
  | [], _, e, hv => by cases hv; exact ⟨e, rfl, by simp⟩
  | p :: ps, _, e, hv => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := mapM_cons_some hv
    obtain ⟨e', hb, look⟩ := bind_values (ps := ps) (e := e.bind p.id v) h2
    refine ⟨e', hb, fun x => ?_⟩
    rw [look, lookup_bind]
    by_cases hp : x = p.id
    · subst hp; simp [h1]
    · simp [hp]

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ v, f x = some v) →
    ∃ vs, xs.mapM f = some vs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, a => by
    obtain ⟨v, hv⟩ := a x List.mem_cons_self
    obtain ⟨vs, hs⟩ := mapM_some fun y hy => a y (List.mem_cons_of_mem _ hy)
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hs]⟩

theorem bound_bind {xs : List VarId} {d : VarId} {v : Val} (w : ∀ y ∈ xs, ∃ v, a.lookup? y = some v) :
    ∀ y ∈ d :: xs, ∃ u, (a.bind d v).lookup? y = some u := by
  intro y hy
  by_cases hd : y = d
  · exact ⟨v, by simp [lookup_bind, hd]⟩
  · obtain ⟨u, hu⟩ := w y ((List.mem_cons.mp hy).resolve_left hd)
    exact ⟨u, by simp [lookup_bind, hd, hu]⟩

/-- The steps run at the jump as they ran in the body; then the smaller join takes over. -/
theorem hoist {j : JoinPointId} {ps : List Param} {outer : List VarId} {cs : JPEnv} {R : Code}
    (hj : ks.find? (·.id == j) = some (.mk j ps cap cs R)) :
    ∀ (P : List Step) {h : Heap} {scope : List VarId} {σ : ScalarJoinArgs.Rename} {n : Nat} {a o : VarEnv},
      closed outer scope P = true → (∀ x ∈ outer, x ∉ results P) →
      (∀ x ∈ ids ps, x ∈ scope ∨ x ∈ results P) →
      (∀ x, x ∈ scope ∨ x ∈ results P → R.usesVar x = true → x ∈ ids ps) →
      Shows n a o σ (scope ++ outer) → (∀ y ∈ scope, ∃ v, a.lookup? y = some v) →
      (∀ x, x ∉ scope → a.lookup? x = cap.lookup? x) →
      OmniEval prog a (.mk j ps cap cs R :: cs.filter (·.id != j)) h (build P R) Q →
      OmniEval prog o ks h (site j (ids ps) σ n P) Q
  | [], h, scope, σ, n, a, o, _, _, hk, hu, w, hd, hc, he => by
    simp only [results, List.flatMap_nil, List.map_nil, List.not_mem_nil, or_false] at hk hu
    have in_scope : ∀ y ∈ ids ps, y ∈ scope ++ outer := fun y hy => by simp [hk y hy]
    obtain ⟨vs, hv⟩ := mapM_some fun y hy => hd y (hk y hy)
    obtain ⟨e', hb, look⟩ := bind_values (e := cap) hv
    refine .jmp ((w.args in_scope).trans hv) hj hb (EnvCongr.congr he _ _ (fun x hx => ?_) (EnvCongr.stack_refl _))
    rw [look]
    split
    · rfl
    · rename_i miss; exact (hc x fun hs => miss (hu x hs hx)).symm
  | .inc x k :: P, h, scope, σ, n, a, o, cl, no, hk, hu, w, hv, hc, he => by
    simp only [closed, Step.reads, Step.binds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.map_nil, List.nil_append] at cl
    have look := (w x (List.mem_append.mpr cl.1)).2
    cases he with
    | rcInc hx hh he =>
      exact .rcInc (look.trans hx) hh (hoist hj P cl.2 no hk hu w hv hc he)
  | .dec x k :: P, h, scope, σ, n, a, o, cl, no, hk, hu, w, hv, hc, he => by
    simp only [closed, Step.reads, Step.binds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.map_nil, List.nil_append] at cl
    have look := (w x (List.mem_append.mpr cl.1)).2
    cases he with
    | rcDec hx hh he =>
      exact .rcDec (look.trans hx) hh (hoist hj P cl.2 no hk hu w hv hc he)
  | .lit d t l :: P, h, scope, σ, n, a, o, cl, no, hk, hu, w, hv, hc, he => by
    simp only [closed, Bool.and_eq_true] at cl
    have rs : results (.lit d t l :: P) = d :: results P := rfl
    simp only [rs, List.mem_cons] at no hk hu
    cases he with
    | letLit he =>
      refine .letLit (hoist hj P (scope := d :: scope) cl.2 (fun x hx hr => no x hx (.inr hr))
        (fun x hx => by have := hk x hx; simp only [List.mem_cons]; grind)
        (fun x hx => hu x (by simp only [List.mem_cons] at hx; grind)) (w.bind d _)
        (bound_bind hv) (fun x hx => ?_) he)
      simp only [List.mem_cons, not_or] at hx
      simp [lookup_bind, hx.1, hc x hx.2]
  | .op d t p args :: P, h, scope, σ, n, a, o, cl, no, hk, hu, w, hv, hc, he => by
    simp only [closed, Bool.and_eq_true] at cl
    have rs : results (.op d t p args :: P) = d :: results P := rfl
    simp only [rs, List.mem_cons] at no hk hu
    have known : ∀ y ∈ args, y ∈ scope ++ outer := by
      have := cl.1.1
      simpa [Step.reads, List.all_eq_true] using this
    cases he with
    | letOp ha ho he =>
      refine .letOp ((w.args known).trans ha) ho
        (hoist hj P (scope := d :: scope) cl.2 (fun x hx hr => no x hx (.inr hr))
        (fun x hx => by have := hk x hx; simp only [List.mem_cons]; grind)
        (fun x hx => hu x (by simp only [List.mem_cons] at hx; grind)) (w.bind d _)
        (bound_bind hv) (fun x hx => ?_) he)
      simp only [List.mem_cons, not_or] at hx
      simp [lookup_bind, hx.1, hc x hx.2]

theorem above_spec : ∀ (xs : List VarId) (n : Nat), n ≤ above xs n ∧ ∀ x ∈ xs, x < above xs n
  | [], n => ⟨Nat.le_refl _, by simp⟩
  | y :: xs, n => by
    obtain ⟨h1, h2⟩ := above_spec xs (max n (y+1))
    simp only [above, List.foldl_cons] at h1 h2 ⊢
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)) h1
    · exact h2 x hx

theorem bindArgs_other : ∀ {ps args : List VarId}, x ∉ ps → bindArgs ps args x = x
  | [], _, _ | _ :: _, [], _ => rfl
  | p :: ps, y :: args, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp [bindArgs, Rename.set, hx.1, bindArgs_other hx.2]

theorem bindArgs_mem : ∀ {ps args : List VarId}, args.length = ps.length → x ∈ ps → bindArgs ps args x ∈ args
  | [], _, _, hx => by cases hx
  | _ :: _, [], hl, _ => by cases hl
  | p :: ps, y :: args, hl, hx => by
    by_cases hp : x = p
    · simp [bindArgs, Rename.set, hp]
    · simp only [bindArgs, Rename.set, hp, ↓reduceIte, List.mem_cons]
      exact .inr (bindArgs_mem (by simpa using hl) ((List.mem_cons.mp hx).resolve_left hp))

theorem bindArgs_value : ∀ {ps : List Param} {args : List VarId} {vs : List Val} {cap a : VarEnv},
    (ids ps).Nodup → args.mapM e.lookup? = some vs → bindParamList ps vs cap = some a → x ∈ ids ps →
    ∃ v, a.lookup? x = some v ∧ e.lookup? (bindArgs (ids ps) args x) = some v
  | [], _, _, _, _, _, _, _, hx => by cases hx
  | p :: ps, [], _, _, _, _, hv, hb, _ => by cases hv; cases hb
  | p :: ps, y :: args, _, cap, a, nd, hv, hb, hx => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := mapM_cons_some hv
    simp only [ids, List.map_cons, List.nodup_cons] at nd
    by_cases hp : x = p.id
    · subst hp
      refine ⟨v, ?_, by simp [ids, bindArgs, Rename.set, h1]⟩
      rw [bindParams_other (ps := ps) hb nd.1]; simp [lookup_bind]
    · obtain ⟨w, h3, h4⟩ := bindArgs_value (ps := ps) nd.2 h2 hb ((List.mem_cons.mp hx).resolve_left hp)
      exact ⟨w, h3, by simpa [ids, bindArgs, Rename.set, hp] using h4⟩

theorem bindParams_length : ∀ {ps : List Param} {vs : List Val} {e e' : VarEnv},
    bindParamList ps vs e = some e' → vs.length = ps.length
  | [], [], _, _, _ => rfl
  | p :: ps, v :: vs, _, _, hb => by simp [bindParams_length (ps := ps) hb]
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by cases hb

theorem mapM_length {f : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val},
    xs.mapM f = some vs → vs.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by obtain ⟨_, _, _, h2, rfl⟩ := mapM_cons_some h; simp [mapM_length h2]

/-! ### The result reads no new names -/

theorem uses_site {j : JoinPointId} {kept outer : List VarId} : ∀ (P : List Step) {scope : List VarId}
    {σ : ScalarJoinArgs.Rename} {n : Nat}, closed outer scope P = true →
    (∀ y ∈ kept, y ∈ scope ∨ y ∈ results P) → (site j kept σ n P).usesVar x = true →
    ∃ y, (y ∈ scope ∨ y ∈ outer) ∧ σ y = x
  | [], scope, σ, n, _, hk, hu => by
    simp only [site, Code.usesVar, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    exact ⟨y, .inl (by simpa [results] using hk y hy), rfl⟩
  | .inc y k :: P, scope, σ, n, cl, hk, hu | .dec y k :: P, scope, σ, n, cl, hk, hu => by
    simp only [closed, Step.reads, Step.binds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.map_nil, List.nil_append] at cl
    simp only [site, Code.usesVar, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with rfl | hu
    · exact ⟨y, cl.1, rfl⟩
    · exact uses_site P cl.2 hk hu
  | .lit d t l :: P, scope, σ, n, cl, hk, hu => by
    simp only [closed, Bool.and_eq_true] at cl
    simp only [site, Code.usesVar, beq_iff_eq] at hu
    split at hu <;> try contradiction
    rename_i hn
    have rs : results (.lit d t l :: P) = d :: results P := rfl
    simp only [rs, List.mem_cons] at hk
    obtain ⟨y, hy, he⟩ := uses_site P (scope := d :: scope) cl.2 (fun y hy => by have := hk y hy; simp only [List.mem_cons]; grind) hu
    by_cases hd : y = d
    · simp [Rename.set, hd] at he; exact absurd he hn
    · exact ⟨y, by simpa [hd] using hy, by simpa [Rename.set, hd] using he⟩
  | .op d t p args :: P, scope, σ, n, cl, hk, hu => by
    simp only [closed, Bool.and_eq_true] at cl
    simp only [site, Code.usesVar, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq,
      List.mem_map] at hu
    rcases hu with ⟨y, hy, rfl⟩ | hu
    · have := cl.1.1
      simp only [Step.reads, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact ⟨y, this y hy, rfl⟩
    split at hu <;> try contradiction
    rename_i hn
    have rs : results (.op d t p args :: P) = d :: results P := rfl
    simp only [rs, List.mem_cons] at hk
    obtain ⟨y, hy, he⟩ := uses_site P (scope := d :: scope) cl.2 (fun y hy => by have := hk y hy; simp only [List.mem_cons]; grind) hu
    by_cases hd : y = d
    · simp [Rename.set, hd] at he; exact absurd he hn
    · exact ⟨y, by simpa [hd] using hy, by simpa [Rename.set, hd] using he⟩

def Good (S : Splits) := ∀ i s, S i = some s → Valid s
def Outer (S : Splits) (x : VarId) := ∃ i s, S i = some s ∧ x ∈ s.outer

theorem Good.set {j : JoinPointId} {t : Option Split} (g : Good S) (ht : ∀ s, t = some s → Valid s) :
    Good (S.set j t) := by
  intro i s hs
  unfold Splits.set at hs
  split at hs
  · exact ht s hs
  · exact g i s hs

theorem Outer.unset {j : JoinPointId} {t : Option Split} (w : Outer (S.set j t) x) :
    Outer S x ∨ ∃ s, t = some s ∧ x ∈ s.outer := by
  obtain ⟨i, s, hs, hx⟩ := w
  unfold Splits.set at hs
  split at hs
  · exact .inr ⟨s, hs, hx⟩
  · exact .inl ⟨i, s, hs, hx⟩

theorem uses_jump {j : JoinPointId} {args : List VarId} (v : Valid s)
    (hu : (jump s j args n).1.usesVar x = true) : x ∈ args ∨ x ∈ s.outer := by
  unfold jump at hu
  split at hu
  · rename_i hl
    obtain ⟨y, hy, rfl⟩ := uses_site s.steps v.closed (fun y hy => kept_mem v hy) hu
    rcases hy with hy | hy
    · exact .inl (bindArgs_mem (by simpa [ids] using hl) hy)
    · rw [bindArgs_other (v.params y hy)]; exact .inr hy
  · exact .inl (by simpa [Code.usesVar] using hu)

theorem uses_jp {j : JoinPointId} {ps : List Param} {b k : Code} :
    (Code.jp j ps b k).usesVar x = true ↔ (x ∉ ids ps ∧ b.usesVar x = true) ∨ k.usesVar x = true := by
  have : ps.any (fun p : Param => p.id == x) = decide (x ∈ ids ps) := by
    rw [Bool.eq_iff_iff]; simp [ids, List.any_eq_true]
  simp only [Code.usesVar, this]
  by_cases hx : x ∈ ids ps <;> simp [hx]

mutual
theorem uses_sink : ∀ (c : Code) (S : Splits) (n : Nat), Good S → (sink fresh S n c).1.usesVar x = true →
    c.usesVar x = true ∨ Outer S x
  | .letLit d _ _ k, S, n, g, h | .letOp d _ _ _ k, S, n, g, h | .alloc d _ _ _ k, S, n, g, h
  | .reuse d _ _ _ _ k, S, n, g, h | .call d _ _ _ k, S, n, g, h => by
    have := uses_sink k S n g
    by_cases hd : d = x <;> simp_all [sink, Code.usesVar] <;> grind
  | .rcInc _ _ k, S, n, g, h | .rcDec _ _ k, S, n, g, h => by
    have := uses_sink k S n g
    simp_all [sink, Code.usesVar] <;> grind
  | .cases y as df, S, n, g, h => by
    have h1 := uses_sinkAlts as S n g
    have h2 := uses_sinkOpt df S (sinkAlts fresh S n as).2 g
    rw [sink, EnvCongr.uses_cases] at h
    rw [EnvCongr.uses_cases]
    grind
  | .jp j ps b k, S, n, g, h => by
    rw [uses_jp]
    rw [sink] at h
    dsimp only at h
    have back : ∀ s, split fresh ps b k = some s → x ∈ s.outer → x ∉ ids ps ∧ b.usesVar x = true := by
      intro s hs hx
      obtain ⟨v, _, hb, out⟩ := split_valid hs
      refine ⟨fun hp => out x hx (by simp [hp]), ?_⟩
      rw [hb]; exact uses_build (v.results x hx) (.inl (v.reads x hx))
    have g' := g.set (j := j) (t := split fresh ps b k) fun s hs => (split_valid hs).1
    have lift : Outer (S.set j (split fresh ps b k)) x → (x ∉ ids ps ∧ b.usesVar x = true) ∨ Outer S x :=
      fun w => w.unset.elim .inr fun ⟨s, hs, hx⟩ => .inl (back s hs hx)
    have hk := uses_sink k _ (sink fresh (S.set j (split fresh ps b k)) n b).2 g'
    have hb := uses_sink b _ n g'
    split at h
    · rename_i s hs
      obtain ⟨v, rfl, eb, out⟩ := split_valid hs
      have small : sizeOf s.rest ≤ sizeOf b := by
        have := size_build (P := s.steps) (r := s.rest); rwa [← eb] at this
      have hr := uses_sink s.rest _ n g'
      rw [uses_jp, show dropSteps s.steps.length (sink fresh (S.set j (split fresh s.params b k)) n b).1 =
        (sink fresh (S.set j (split fresh s.params b k)) n s.rest).1 by
          conv => lhs; rw [show sink fresh (S.set j (split fresh s.params b k)) n b = _ from
            (congrArg (sink fresh _ n) eb).trans sink_build]
          exact drop_build] at h
      rcases h with ⟨hx, h⟩ | h
      · rcases hr h with h | h
        · have away : x ∉ ids s.params ∧ x ∉ results s.steps := not_or.mp fun w => hx (mem_kept v w h)
          refine .inl (.inl ⟨away.1, ?_⟩)
          rw [eb]; exact uses_build away.2 (.inr h)
        · rcases lift h with h | h
          · exact .inl (.inl h)
          · exact .inr h
      · rcases hk h with h | h
        · exact .inl (.inr h)
        · rcases lift h with h | h
          · exact .inl (.inl h)
          · exact .inr h
    · rw [uses_jp] at h
      rcases h with ⟨hx, h⟩ | h
      · rcases hb h with h | h
        · exact .inl (.inl ⟨hx, h⟩)
        · rcases lift h with h | h
          · exact .inl (.inl h)
          · exact .inr h
      · rcases hk h with h | h
        · exact .inl (.inr h)
        · rcases lift h with h | h
          · exact .inl (.inl h)
          · exact .inr h
  | .jmp j args, S, n, g, h => by
    rw [sink] at h
    split at h
    · rename_i s hs
      rcases uses_jump (g j s hs) h with h | h
      · exact .inl (by simpa [Code.usesVar] using h)
      · exact .inr ⟨j, s, hs, h⟩
    · exact .inl h
  | .guard _ f r, S, n, g, h => by
    have h1 := uses_sink f S n g
    have h2 := uses_sink r S (sink fresh S n f).2 g
    simp only [sink, Code.usesVar, Bool.or_eq_true] at h ⊢
    grind
  | .ret _, _, _, _, h | .unreachable, _, _, _, h => .inl h
termination_by c => sizeOf c
decreasing_by all_goals (simp_wf; try omega)
theorem uses_sinkAlts : ∀ (as : List (Alt Code)) (S : Splits) (n : Nat), Good S →
    Code.usesVarAltList x (sinkAlts fresh S n as).1 = true → Code.usesVarAltList x as = true ∨ Outer S x
  | [], _, _, _, h => .inl h
  | .litAlt _ b :: as, S, n, g, h => by
    have h1 := uses_sink b S n g
    have h2 := uses_sinkAlts as S (sink fresh S n b).2 g
    simp only [sinkAlts, Code.usesVarAltList, Code.usesVarAlt, Bool.or_eq_true] at h ⊢
    grind
  | .ctorAlt _ os ss b :: as, S, n, g, h => by
    have h1 := uses_sink b S n g
    have h2 := uses_sinkAlts as S (sink fresh S n b).2 g
    simp only [sinkAlts, Code.usesVarAltList, Code.usesVarAlt, Bool.or_eq_true] at h ⊢
    grind
termination_by as => sizeOf as
decreasing_by all_goals (simp_wf; try omega)
theorem uses_sinkOpt : ∀ (df : Option Code) (S : Splits) (n : Nat), Good S →
    (sinkOpt fresh S n df).1.any (·.usesVar x) = true → df.any (·.usesVar x) = true ∨ Outer S x
  | none, _, _, _, h => .inl h
  | some b, S, n, g, h => uses_sink b S n g h
termination_by df => sizeOf df
decreasing_by all_goals (simp_wf; try omega)
end

/-! ### Runs -/

def capOf : JPEntry → VarEnv
  | .mk _ _ e _ _ => e

/-- Code with these binders cannot change a name that a moved prefix reads. -/
def Clear (S : Splits) (xs : List VarId) := ∀ x, Outer S x → x ∉ xs

/-- Each jump sees the values that the join captured. -/
def Sees (S : Splits) (e : VarEnv) (js : JPEnv) :=
  ∀ r ∈ js, ∀ s, S r.id = some s → ∀ x ∈ s.outer, (capOf r).lookup? x = e.lookup? x

mutual
def Entry (fresh : VarId → Bool) (t : Option Split) : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' e' ks b' => ∃ (S : Splits) (n : Nat), i = i' ∧ e = e' ∧
    Stack fresh S js ks ∧ Good (S.set i t) ∧ Clear (S.set i t) (ids ps ++ binders b) ∧ Sees S e js ∧
    match t with
    | none => ps' = ps ∧ b' = (sink fresh (S.set i t) n b).1
    | some s => s.params = ps ∧ b = build s.steps s.rest ∧ ps' = s.kept ∧ b' = (sink fresh (S.set i t) n s.rest).1
def Stack (fresh : VarId → Bool) (S : Splits) : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry fresh (S r.id) r s ∧ Stack fresh S rs ss
  | _, _ => False
end

private theorem sameId {t : Option Split} {r r' : JPEntry} (w : Entry fresh t r r') : r.id = r'.id := by
  cases r; cases r'; simp only [Entry] at w
  obtain ⟨_, _, hi, _⟩ := w; exact hi

theorem filterStack (j : JoinPointId) (t : Option Split) : ∀ {js ks : JPEnv}, Stack fresh S js ks →
    Stack fresh (S.set j t) (js.filter (·.id != j)) (ks.filter (·.id != j))
  | [], [], _ => trivial
  | r :: rs, r' :: rs', w => by
    simp only [Stack] at w
    simp only [List.filter_cons, sameId w.1]
    split
    · rename_i ne
      have : S.set j t r.id = S r.id := by simp only [Splits.set]; rw [ite_eq_right]; simpa [sameId w.1] using ne
      exact ⟨by rw [this]; exact w.1, filterStack j t w.2⟩
    · exact filterStack j t w.2
  | [], _ :: _, w | _ :: _, [], w => by simp only [Stack] at w

theorem findStack (j : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack fresh S js ks →
    js.find? (·.id == j) = some r → ∃ r', ks.find? (·.id == j) = some r' ∧ Entry fresh (S j) r r'
  | [], _, _, _, h => by cases h
  | r :: rs, r' :: rs', _, w, h => by
    simp only [Stack] at w
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId w.1]
    split at h
    · rename_i hit
      cases h; refine ⟨_, rfl, ?_⟩
      have := w.1; rwa [show r.id = j by simpa using hit] at this
    · exact findStack j w.2 h
  | _ :: _, [], _, w, _ => by simp only [Stack] at w

theorem Sees.filter (w : Sees S e js) (j : JoinPointId) (t : Option Split) :
    Sees (S.set j t) e (js.filter (·.id != j)) := by
  intro r hr s hs
  obtain ⟨m, ne⟩ := List.mem_filter.mp hr
  have ne : r.id ≠ j := by simpa using ne
  exact w r m s (by simpa [Splits.set, ne] using hs)

theorem Sees.env (w : Sees S e js) (same : ∀ x, Outer S x → o.lookup? x = e.lookup? x) : Sees S o js :=
  fun r hr s hs x hx => (w r hr s hs x hx).trans (same x ⟨_, s, hs, hx⟩).symm

theorem Sees.bind {d : VarId} (w : Sees S e js) (v : Val) {xs : List VarId} (c : Clear S (d :: xs)) :
    Sees S (e.bind d v) js :=
  w.env fun x hx => by
    have := c x hx
    simp only [List.mem_cons, not_or] at this
    simp [lookup_bind, this.1]

theorem Clear.sub {xs ys : List VarId} (c : Clear S xs) (h : ∀ x ∈ ys, x ∈ xs) : Clear S ys :=
  fun x hx hy => c x hx (h x hy)

theorem Clear.tail {d : VarId} {xs : List VarId} (c : Clear S (d :: xs)) : Clear S xs :=
  c.sub fun _ => List.mem_cons_of_mem _

theorem branch_sink {v : Val} {e' : VarEnv} {b : Code} {df : Option Code} : ∀ {as : List (Alt Code)} {n k : Nat},
    matchCases v h e as df = some (e', b) →
    (∃ i, matchCases v h e (sinkAlts fresh S n as).1 (sinkOpt fresh S k df).1 = some (e', (sink fresh S i b).1)) ∧
      (∀ x ∈ binders b, x ∈ altBinders as ++ optBinders df) ∧
      ∀ x, x ∉ altBinders as ++ optBinders df → e'.lookup? x = e.lookup? x
  | [], n, k, hm => by
    cases df <;> cases hm
    exact ⟨⟨k, rfl⟩, fun x hx => by simpa [altBinders, optBinders] using hx, fun _ _ => rfl⟩
  | .litAlt l body :: as, n, k, hm => by
    simp only [matchCases] at hm
    simp only [sinkAlts, matchCases, altBinders]
    split at hm
    · rename_i hit
      cases hm
      exact ⟨⟨n, by rw [ite_eq_left hit]⟩, fun x hx => by simp [hx], fun _ _ => rfl⟩
    · rename_i miss
      rw [ite_eq_right miss]
      obtain ⟨a, b, c⟩ := branch_sink (n := (sink fresh S n body).2) (k := k) hm
      refine ⟨a, fun x hx => ?_, fun x hx => c x fun h => hx ?_⟩
      · have := b x hx; simp only [List.mem_append] at this ⊢; grind
      · simp only [List.mem_append] at h ⊢; grind
  | .ctorAlt t os ss body :: as, n, k, hm => by
    have rest : matchCases v h e as df = some (e', b) →
        (∃ i, matchCases v h e (sinkAlts fresh S (sink fresh S n body).2 as).1 (sinkOpt fresh S k df).1 =
          some (e', (sink fresh S i b).1)) ∧
        (∀ x ∈ binders b, x ∈ os ++ ss.map Prod.fst ++ binders body ++ altBinders as ++ optBinders df) ∧
        ∀ x, x ∉ os ++ ss.map Prod.fst ++ binders body ++ altBinders as ++ optBinders df →
          e'.lookup? x = e.lookup? x := by
      intro hm
      obtain ⟨a, b, c⟩ := branch_sink (n := (sink fresh S n body).2) (k := k) hm
      refine ⟨a, fun x hx => ?_, fun x hx => c x fun h => hx ?_⟩
      · have := b x hx; simp only [List.mem_append] at this ⊢; grind
      · simp only [List.mem_append] at h ⊢; grind
    cases v with
    | imm w =>
      simp only [matchCases] at hm
      simp only [sinkAlts, matchCases, altBinders]
      split at hm
      · rename_i hit
        cases hm
        exact ⟨⟨n, by rw [ite_eq_left hit]⟩, fun x hx => by simp [hx], fun _ _ => rfl⟩
      · rename_i miss; rw [ite_eq_right miss]; exact rest hm
    | ptr p =>
      simp only [matchCases] at hm
      simp only [sinkAlts, matchCases, altBinders]
      split at hm <;> try contradiction
      split at hm
      · rename_i hit
        simp only [hit, ↓reduceIte]
        split at hm
        · rename_i nil
          rw [ite_eq_left nil]
          cases hm
          exact ⟨⟨n, rfl⟩, fun x hx => by simp [hx], fun _ _ => rfl⟩
        · rename_i nil
          rw [ite_eq_right nil]
          split at hm <;> try contradiction
          rename_i len
          rw [ite_eq_left len]
          split at hm <;> try contradiction
          cases hm
          refine ⟨⟨n, rfl⟩, fun x hx => by simp [hx], fun x hx => ?_⟩
          simp only [List.mem_append, not_or] at hx
          rw [EnvCongr.fold_other _ hx.1.1.1.2, EnvCongr.fold_other _ hx.1.1.1.1]
      · rename_i miss; rw [ite_eq_right miss]; exact rest hm
    | word _ _ => simp only [matchCases] at hm; contradiction
    | unit => simp only [matchCases] at hm; contradiction

theorem find_sink (fn : String) : (sinkModule m).decls.find? (·.name == fn) =
    (m.decls.find? (·.name == fn)).map sinkDecl := by
  simp only [sinkModule, List.find?_map]; rfl

/-- A run of the original code is a run of the result in `OmniEval`, from the same environment and
heap and with the same postcondition. The premises relate the two stacks of joins (`Stack`), the
chosen splits (`Good`) and the names that they capture (`Clear`, `Sees`). They hold at the entry
of a declaration, where both stacks are empty; `sink_refines` uses the theorem only there. -/
theorem sink_sim (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ fresh S n ks, Stack fresh S js ks → Good S → Clear S (binders c) → Sees S e js →
      OmniEval (progOf ext (sinkModule m)) e ks h (sink fresh S n c).1 Q := by
  induction he <;> intro fresh S n ks j g c w
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih _ _ _ _ j g c.tail (w.bind _ c))
  case letOp ha hv _ ih => exact .letOp ha hv (ih _ _ _ _ j g c.tail (w.bind _ c))
  case alloc ha hs hh _ ih => exact .alloc ha hs hh (ih _ _ _ _ j g c.tail (w.bind _ c))
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih _ _ _ _ j g c.tail (w.bind _ c))
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih _ _ _ _ j g c w)
  case rcDec hx hh _ ih => exact .rcDec hx hh (ih _ _ _ _ j g c w)
  case callInternal ha hd hp _ _ ib ik =>
    have none : ∀ x, ¬ Outer (fun _ => Option.none) x := fun _ ⟨_, _, h, _⟩ => by cases h
    refine .callInternal (d := sinkDecl _) ha ((find_sink _).trans (congrArg (Option.map sinkDecl) hd)) hp
      (ib _ (fun _ => Option.none) _ [] trivial (fun _ _ h => by cases h) (fun x hx => (none x hx).elim)
        (fun r hr => by cases hr)) ?_
    exact fun v h q => ik v h q _ _ _ _ j g c.tail (w.bind _ c)
  case callExtern ha hd hx _ ik =>
    refine .callExtern ha ((find_sink _).trans (congrArg (Option.map sinkDecl) hd)) hx ?_
    exact fun v h q => ik v h q _ _ _ _ j g c.tail (w.bind _ c)
  case cases as df _ _ _ hx hm _ ih =>
    rw [sink]
    obtain ⟨⟨i, hm'⟩, sub, same⟩ := branch_sink (fresh := fresh) (S := S) (n := n)
      (k := (sinkAlts fresh S n as).2) hm
    exact .cases hx hm' (ih _ _ _ _ j g (c.sub sub) (w.env fun x hx => same x (c x hx)))
  case guardTrue hg _ ih =>
    exact .guardTrue hg (ih _ _ _ _ j g (c.sub fun x hx => by simp [binders, hx]) w)
  case guardFalse hg _ ih =>
    exact .guardFalse hg (ih _ _ _ _ j g (c.sub fun x hx => by simp [binders, hx]) w)
  case jp env jps _ i ps b k _ _ ih =>
    have valid : ∀ s, split fresh ps b k = some s → Valid s := fun s hs => (split_valid hs).1
    have g' := g.set (j := i) valid
    have c' : Clear (S.set i (split fresh ps b k)) (ids ps ++ binders b ++ binders k) := by
      intro x hx
      rcases hx.unset with hx | ⟨s, hs, hx⟩
      · exact c x hx
      · exact (split_valid hs).2.2.2 x hx
    have here : S.set i (split fresh ps b k) i = split fresh ps b k := by simp [Splits.set]
    have own : Sees (S.set i (split fresh ps b k)) env
        (.mk i ps env jps b :: jps.filter (·.id != i)) := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun _ _ _ _ => rfl
      · exact w.filter i _ r hr
    rw [sink]
    dsimp only
    split
    · rename_i s hs
      obtain ⟨_, hp, hb, _⟩ := split_valid hs
      refine .jp (ih _ _ _ _ ⟨?_, filterStack i _ j⟩ g' (c'.sub fun x hx => by simp [hx]) own)
      rw [show (JPEntry.mk i ps env jps b).id = i from rfl, here]
      refine ⟨S, n, rfl, rfl, j, g', c'.sub fun x hx => by simp only [List.mem_append] at hx ⊢; exact .inl hx, w, ?_⟩
      rw [hs]
      refine ⟨hp, hb, rfl, ?_⟩
      conv => lhs; rw [show sink fresh (S.set i (some s)) n b = _ from (congrArg (sink fresh _ n) hb).trans sink_build]
      exact drop_build
    · rename_i hs
      refine .jp (ih _ _ _ _ ⟨?_, filterStack i _ j⟩ g' (c'.sub fun x hx => by simp [hx]) own)
      rw [show (JPEntry.mk i ps env jps b).id = i from rfl, here]
      refine ⟨S, n, rfl, rfl, j, g', c'.sub fun x hx => by simp only [List.mem_append] at hx ⊢; exact .inl hx, w, ?_⟩
      rw [hs]
      exact ⟨rfl, rfl⟩
  case jmp env jps _ i args vals ps cap cj b a _ ha hj hp _ ih =>
    obtain ⟨⟨i', ps', cap', ck, b'⟩, hf, en⟩ := findStack i j hj
    have entry := en
    simp only [Entry] at en
    obtain ⟨S', k, rfl, rfl, jc, g', c', w', shape⟩ := en
    have here : S'.set i (S i) i = S i := by simp [Splits.set]
    have run := fun n => ih fresh (S'.set i (S i)) n (.mk i ps' cap ck b' :: ck.filter (·.id != i))
      ⟨by rw [show (JPEntry.mk i ps cap cj b).id = i from rfl, here]; exact entry, filterStack i _ jc⟩ g'
      (c'.sub fun x hx => by simp [hx]) (by
        have far : ∀ x, Outer (S'.set i (S i)) x → a.lookup? x = cap.lookup? x := fun x hx =>
          bindParams_other hp fun hm => c' x hx (List.mem_append_left _ hm)
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact fun s hs x hx => (far x ⟨_, s, hs, hx⟩).symm
        · exact ((w'.filter i (S i)).env far) r hr)
    rw [sink]
    split
    · rename_i s hs
      rw [hs] at shape
      obtain ⟨rfl, hb, rfl, rfl⟩ := shape
      have v := g i s hs
      have len : args.length = s.params.length := (mapM_length ha).symm.trans (bindParams_length hp)
      have run := run k
      rw [show sink fresh (S'.set i (S i)) k b = _ from (congrArg (sink fresh _ k) hb).trans sink_build] at run
      rw [jump, ite_eq_left len]
      obtain ⟨_, small⟩ := above_spec (args ++ s.outer) n
      have look : ∀ y ∈ ids s.params, ∃ u, a.lookup? y = some u ∧
          env.lookup? (bindArgs (ids s.params) args y) = some u := fun y hy => bindArgs_value v.nodup ha hp hy
      rw [hs] at run
      refine hoist hf s.steps v.closed v.results (fun x hx => kept_mem v hx) (fun x hx hu => ?_)
        (fun y hy => ?_) (fun y hy => (look y hy).imp fun _ => And.left)
        (fun x hx => bindParams_other hp hx) run
      · rcases uses_sink _ _ _ (by rw [← hs]; exact g') hu with hu | hu
        · exact mem_kept v hx hu
        · refine (c' x (by rw [hs]; exact hu) ?_).elim
          rcases hx with hx | hx
          · exact List.mem_append_left _ hx
          · rw [hb]; exact List.mem_append_right _ (results_binders hx)
      · by_cases hy' : y ∈ ids s.params
        · obtain ⟨u, h1, h2⟩ := look y hy'
          exact ⟨small _ (List.mem_append_left _ (bindArgs_mem (by simpa [ids] using len) hy')), h2.trans h1.symm⟩
        · have hy := (List.mem_append.mp hy).resolve_left hy'
          rw [bindArgs_other hy']
          refine ⟨small _ (List.mem_append_right _ hy), ?_⟩
          rw [bindParams_other hp hy']
          exact (w _ (List.mem_of_find?_eq_some hj) s hs y hy).symm
    · rename_i hs
      rw [hs] at shape
      obtain ⟨rfl, hb⟩ := shape
      have run := run k
      rw [hs, ← hb] at run
      exact .jmp ha hf hp run

theorem sink_refines (Adm : DeclAdmitted) (m : Module) : ModRefines ext Adm m (sinkModule m) := by
  intro fn d hd
  refine ⟨sinkDecl d, by rw [find_sink, hd]; rfl, rfl, ?_⟩
  intro roots env h Q _ _ he
  exact sink_sim he _ _ _ [] trivial (fun _ _ h => by cases h) (fun x ⟨_, _, h, _⟩ => by cases h)
    (fun r hr => by cases hr)

theorem set_none (j : JoinPointId) : Splits.set (fun _ => none) j none = fun _ => none := by
  funext i; simp [Splits.set]

mutual
/-- Without a fresh object the pass changes nothing. -/
theorem sink_idle : ∀ (c : Code) (n : Nat), sink (fun _ => false) (fun _ => none) n c = (c, n)
  | .letLit _ _ _ k, n | .letOp _ _ _ _ k, n | .alloc _ _ _ _ k, n | .reuse _ _ _ _ _ k, n
  | .rcInc _ _ k, n | .rcDec _ _ k, n | .call _ _ _ _ k, n => by simp only [sink, sink_idle k]
  | .cases _ as df, n => by simp only [sink, sinkAlts_idle as, sinkOpt_idle df]
  | .jp j ps b k, n => by
    have h : split (fun _ => false) ps b k = none := by simp [split_eq, candidate_eq]
    simp only [sink, h, set_none, sink_idle b, sink_idle k]
  | .guard _ f r, n => by simp only [sink, sink_idle f, sink_idle r]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [sink]
theorem sinkAlts_idle : ∀ (as : List (Alt Code)) (n : Nat),
    sinkAlts (fun _ => false) (fun _ => none) n as = (as, n)
  | [], _ => rfl
  | .litAlt _ b :: as, n | .ctorAlt _ _ _ b :: as, n => by
    simp only [sinkAlts, sink_idle b, sinkAlts_idle as]
theorem sinkOpt_idle : ∀ (df : Option Code) (n : Nat),
    sinkOpt (fun _ => false) (fun _ => none) n df = (df, n)
  | none, _ => rfl
  | some b, n => by simp only [sinkOpt, sink_idle b]
end

theorem idle_decl {d : Decl} (h : freshNames d = 0) : sinkDecl d = d := by
  simp only [sinkDecl, h, show Nat.testBit 0 = fun _ => false from funext Nat.zero_testBit, sink_idle]

theorem idle_decls {d : Decl} (h : freshNames d = 0) : ∀ n, sinkDecls n d = d
  | 0 => rfl
  | _+1 => ite_eq_left h

theorem rounds_step (n : Nat) (d : Decl) : sinkDecls (n+1) d = sinkDecls n (sinkDecl d) := by
  by_cases h : freshNames d = 0
  · rw [idle_decl h, idle_decls h, idle_decls h]
  · exact ite_eq_right h

theorem rounds_refine (Adm : DeclAdmitted) : ∀ n m, ModRefines ext Adm m (sinkRounds n m)
  | 0, m => by
    rw [show sinkRounds 0 m = m by simp [sinkRounds, show sinkDecls 0 = id from rfl]]
    exact .refl ext Adm m
  | n+1, m => by
    rw [show sinkRounds (n+1) m = sinkRounds n (sinkModule m) by
      simp [sinkRounds, sinkModule, Function.comp_def, rounds_step]]
    exact (sink_refines Adm m).trans (rounds_refine Adm n _)

end LeanNative.Proofs.Passes.JoinSinkProofs
