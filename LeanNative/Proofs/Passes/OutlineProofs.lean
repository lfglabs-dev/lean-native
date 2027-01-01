import LeanNative.Transform.Outline
import LeanNative.Proofs.Passes.EnvCongr
import LeanNative.Proofs.Passes.ExtOn
import LeanNative.Proofs.Passes.NatCountdownSpecProofs

/-!
# The arm of a failed test as a function of its own: soundness (`LeanNative.Transform.Outline`)

`run_modRefines`: whatever functions and join points `Outline.run` gets, the cut module does what the module with these
functions does. No premise on the functions: `run` checks that the new names are free, and `cut` that the arm reads only the
parameters. `cut_form` says what a cut declaration looks like, and `cut_calls` that the new function never calls the old one.
-/

namespace LeanNative.Proofs.Passes.OutlineProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.Outline
open LeanNative.Transform.Guarded
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

variable {P : ProgEnv} {e : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}

/-- A result is well-formed in its heap: `ret` checks it. -/
theorem omni_wf {c : Code} (H : OmniEval P e js h c Q) : OmniEval P e js h c fun v h => Q v h ∧ valWellFormed h v = true := by
  induction H with
  | ret a b q => exact .ret a b ⟨q, b⟩
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b d _ ih => exact .alloc a b d ih
  | reuse a b d e _ ih => exact .reuse a b d e ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | callInternal a hf b hb _ _ ihk => exact .callInternal a hf b hb ihk
  | callExtern a hf hx _ ihk => exact .callExtern a hf hx ihk
  | cases a hm _ ih => exact .cases a hm ih
  | jp _ ih => exact .jp ih
  | jmp a hf b _ ih => exact .jmp a hf b ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

/-- The parameters, called with their own values, have these values. -/
theorem bind_self : ∀ {ps : List Param} {vs : List Val}, (ps.map (·.id)).mapM e.lookup? = some vs → ∀ E : VarEnv,
    ∃ E', bindParamList ps vs E = some E' ∧ ∀ x, x ∈ ps.map (·.id) ∨ E.lookup? x = e.lookup? x → E'.lookup? x = e.lookup? x
  | [], _, ha, E => by cases ha; exact ⟨E, rfl, fun _ hx => hx.resolve_left List.not_mem_nil⟩
  | p :: ps, _, ha, E => by
    obtain ⟨v, vs, hv, ht, rfl⟩ := mapM_cons_some ha
    obtain ⟨E', hE, a⟩ := bind_self ht (E.bind p.id v)
    refine ⟨E', hE, fun x hx => a x ?_⟩
    rw [lookup_bind]
    split
    · rename_i h; exact .inr (h ▸ hv.symm)
    · rename_i h
      exact hx.imp_left fun hx => (List.mem_cons.mp hx).resolve_left h

theorem readsOnly_mem {xs : List VarId} {c : Code} (hr : readsOnly xs c = true) {x : VarId} (hx : c.usesVar x = true) : x ∈ xs := by
  have hle : x < c.maxVar + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt fun h => by
    rw [NatCountdownSpecProofs.maxVar_lt_usesVar c h] at hx; cases hx)
  have := List.all_eq_true.mp hr x (List.mem_range.mpr hle)
  simpa [hx] using this

/-- A case does not depend on the default, or it is the default. -/
theorem cases_default {v : Val} {s b : Code} {e' : VarEnv} (t : Code) : ∀ {as : List (Alt Code)},
    matchCases v h e as (some s) = some (e', b) → matchCases v h e as (some t) = some (e', b) ∨
      matchCases v h e as (some t) = some (e', t) ∧ e' = e ∧ b = s
  | [], hm => by cases hm; exact .inr ⟨rfl, rfl, rfl⟩
  | .litAlt l c :: as, hm => by
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hit; rw [ite_eq_left hit]; exact .inl hm
    · rename_i hit; rw [ite_eq_right hit]; exact cases_default t hm
  | .ctorAlt n os ss c :: as, hm => by
    cases v with
    | imm k =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hit; rw [ite_eq_left hit]; exact .inl hm
      · rename_i hit; rw [ite_eq_right hit]; exact cases_default t hm
    | ptr a =>
      simp only [matchCases] at hm ⊢
      split at hm <;> try contradiction
      split at hm
      · rename_i hit; simp only [hit, ↓reduceIte]; exact .inl hm
      · rename_i hit; rw [ite_eq_right hit]; exact cases_default t hm
    | word | unit => simp only [matchCases] at hm; contradiction

/-- The cut code does what the code does. `hK`: the callee `D` does what the default that was cut out does behind the join
    points `js`, from every environment with the same parameters. -/
theorem cutCode_run {i : JoinPointId} {f : String} {ps : List Param} {ty : LNIRType} {r : VarId} {D : Decl}
    (hD : P.decls.find? (·.name == f) = some D) (hp : D.params = ps) :
    ∀ {c c' s : Code} {e : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}, cutCode i f (ps.map (·.id)) ty r c = some (c', s) →
    (∀ x, s.usesVar x = true → x ∈ ps.map (·.id)) →
    (∀ {o E : VarEnv} {h Q}, (∀ x ∈ ps.map (·.id), o.lookup? x = e.lookup? x) → (∀ x ∈ ps.map (·.id), E.lookup? x = e.lookup? x) →
      OmniEval P o js h s Q → OmniEval P E [] h D.body Q) →
    OmniEval P e js h c Q → OmniEval P e js h c' Q
  | .jp j qs b k, c', s, e, js, h, Q, hc, hs, hK, H => by
    simp only [cutCode, Option.map_eq_some_iff] at hc
    obtain ⟨⟨k', s'⟩, hk, hc⟩ := hc
    cases hc
    have hs' : ∀ x, s'.usesVar x = true → x ∈ ps.map (·.id) := fun x hx => hs x (by simp [Code.usesVar, hx])
    cases H with
    | jp H =>
      refine .jp (cutCode_run hD hp hk hs' (fun {o E h Q} ho hE H => ?_) H)
      exact hK (fun _ _ => rfl) hE (.jp (EnvCongr.congr H e _ (fun x hx => (ho x (hs' x hx)).symm) (EnvCongr.stack_refl _)))
  | .letLit d t l k, c', s, e, js, h, Q, hc, hs, hK, H => by
    simp only [cutCode] at hc
    split at hc <;> try contradiction
    rename_i hd
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨⟨k', s'⟩, hk, hc⟩ := hc
    cases hc
    cases H with | letLit H => exact .letLit (cutCode_run hD hp hk hs (fun ho hE => hK (bound hd ho) (bound hd hE)) H)
  | .letOp d t o xs k, c', s, e, js, h, Q, hc, hs, hK, H => by
    simp only [cutCode] at hc
    split at hc <;> try contradiction
    rename_i hd
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨⟨k', s'⟩, hk, hc⟩ := hc
    cases hc
    cases H with | letOp a b H => exact .letOp a b (cutCode_run hD hp hk hs (fun ho hE => hK (bound hd ho) (bound hd hE)) H)
  | .call d t g xs k, c', s, e, js, h, Q, hc, hs, hK, H => by
    simp only [cutCode] at hc
    split at hc <;> try contradiction
    rename_i hd
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨⟨k', s'⟩, hk, hc⟩ := hc
    cases hc
    cases H with
    | callInternal a b c d H =>
      exact .callInternal a b c d fun v h' q => cutCode_run hD hp hk hs (fun ho hE => hK (bound hd ho) (bound hd hE)) (H v h' q)
    | callExtern a b c H =>
      exact .callExtern a b c fun v h' q => cutCode_run hD hp hk hs (fun ho hE => hK (bound hd ho) (bound hd hE)) (H v h' q)
  | .cases x as df, c', s, e, js, h, Q, hc, hs, hK, H => by
    unfold cutCode at hc
    split at hc <;> try contradiction
    rename_i heq
    cases heq
    rename_i j qs b j' args
    split at hc <;> try contradiction
    rename_i hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases H with | cases hx hm H =>
    rcases cases_default (.call r ty f (ps.map (·.id)) (.ret r)) hm with hm' | ⟨hm', he, hb⟩
    · exact .cases hx hm' H
    rw [he] at hm' H
    rw [hb] at H
    refine .cases hx hm' ?_
    have args : ∃ vs, (ps.map (·.id)).mapM e.lookup? = some vs := by
      cases H with | jp H => cases H with | jmp ha => exact ⟨_, ha⟩
    obtain ⟨vs, ha⟩ := args
    obtain ⟨E, hE, a⟩ := bind_self ha []
    refine .callInternal ha hD (hp ▸ hE) (omni_wf (hK (fun _ _ => rfl) (fun x hx => a x (.inl hx)) H)) ?_
    exact fun v h' q => .ret (by rw [lookup_bind, ite_eq_left rfl]) q.2 q.1
  | .alloc .., _, _, _, _, _, _, hc, _, _, _ | .reuse .., _, _, _, _, _, _, hc, _, _, _ | .rcInc .., _, _, _, _, _, _, hc, _, _, _
  | .rcDec .., _, _, _, _, _, _, hc, _, _, _ | .jmp .., _, _, _, _, _, _, hc, _, _, _ | .guard .., _, _, _, _, _, _, hc, _, _, _
  | .ret .., _, _, _, _, _, _, hc, _, _, _ | .unreachable, _, _, _, _, _, _, hc, _, _, _ => by cases hc
where
  bound {xs : List VarId} {d : VarId} {v : Val} {o e : VarEnv} (hd : ¬ xs.contains d = true)
      (ho : ∀ x ∈ xs, o.lookup? x = (e.bind d v).lookup? x) : ∀ x ∈ xs, o.lookup? x = e.lookup? x := fun x hx => by
    rw [ho x hx, lookup_bind, ite_eq_right]
    rintro rfl
    exact hd (List.contains_iff_mem.mpr hx)

/-- The cut code does what the code does, where its callee is what was cut out. -/
theorem cutCode_ok {i : JoinPointId} {f : String} {ps : List Param} {ty : LNIRType} {r : VarId} {D : Decl}
    (hD : P.decls.find? (·.name == f) = some D) (hp : D.params = ps) (hr : readsOnly (ps.map (·.id)) D.body = true)
    {c c' : Code} (hc : cutCode i f (ps.map (·.id)) ty r c = some (c', D.body)) (H : OmniEval P e [] h c Q) : OmniEval P e [] h c' Q :=
  cutCode_run hD hp hc (fun _ => readsOnly_mem hr)
    (fun ho hE H => EnvCongr.congr H _ [] (fun x hx => (hE x (readsOnly_mem hr hx)).trans (ho x (readsOnly_mem hr hx)).symm) (EnvCongr.stack_refl [])) H

/-- What a test binds. -/
def dst : Instr → VarId
  | .lit d .. | .op d .. | .read d .. => d

theorem cutCode_wrap {i : JoinPointId} {f : String} {args : List VarId} {ty : LNIRType} {r : VarId} {k : Code} : ∀ ts : List Instr,
    (∀ t ∈ ts, dst t ∉ args) →
    cutCode i f args ty r (wrap ts k) = (cutCode i f args ty r k).map fun (k, s) => (wrap ts k, s)
  | [], _ => by simp [wrap]
  | .lit .. :: ts, h | .op .. :: ts, h | .read .. :: ts, h => by
    have h1 := h _ List.mem_cons_self
    simp only [dst] at h1
    simp [wrap, cutCode, h1, cutCode_wrap ts fun t ht => h t (List.mem_cons_of_mem _ ht), Function.comp_def]

/-- What is cut: the join point `F`, the tests and the code for tests that hold stay, and a call takes the place of the loop
    `slow`. The new function is that loop behind `F`. -/
theorem cut_form {i F : JoinPointId} {d : Decl} {ts : List Instr} {g : VarId} {shared fast b slow : Code} {qs ps : List Param}
    (hs : slow = .jp i ps b (.jmp i (d.params.map (·.id)))) (hb : d.body = .jp F qs shared (guarded ts g fast slow))
    (ht : ∀ t ∈ ts, dst t ∉ d.params.map (·.id)) (hr : readsOnly (d.params.map (·.id)) (.jp F qs shared slow) = true)
    (hf : d.name ∉ (Code.jp F qs shared slow).callees) :
    cut i d = some
      ({ d with body := .jp F qs shared (guarded ts g fast
                 (.call (d.maxVar + 1) d.retTy (coldName d.name) (d.params.map (·.id)) (.ret (d.maxVar + 1)))) },
       { d with name := coldName d.name, body := .jp F qs shared slow, recursive := true }) := by
  subst hs
  unfold cut
  rw [hb, cutCode, guarded, cutCode_wrap ts ht]
  simp [cutCode, hr, hf, guarded]

/-- The new function never calls the old one. So no round goes through both, and the stack does not grow with the rounds. -/
theorem cut_calls {i : JoinPointId} {d a b : Decl} (h : cut i d = some (a, b)) : d.name ∉ b.body.callees := by
  unfold cut at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hr
  cases h
  rw [Bool.and_eq_true] at hr
  simpa using hr.2

/-! ## The module -/

mutual
theorem callsIn_callees {A : String → Bool} : ∀ c : Code, c.callees.all A = true → callsIn A c = true
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h
  | .rcDec _ _ k, h => by
    simpa only [callsIn] using callsIn_callees k (by simpa only [Code.callees] using h)
  | .call _ _ f _ k, h => by
    simp only [Code.callees, List.all_cons, Bool.and_eq_true] at h
    simp only [callsIn, h.1, callsIn_callees k h.2, Bool.and_self]
  | .cases _ as none, h => by
    simp only [Code.callees, List.append_nil] at h
    simp only [callsIn, callsInAlts_callees as h, callsInOpt, Bool.and_self]
  | .cases _ as (some c), h => by
    simp only [Code.callees, List.all_append, Bool.and_eq_true] at h
    simp only [callsIn, callsInAlts_callees as h.1, callsInOpt, callsIn_callees c h.2, Bool.and_self]
  | .jp _ _ a b, h | .guard _ a b, h => by
    simp only [Code.callees, List.all_append, Bool.and_eq_true] at h
    simp only [callsIn, callsIn_callees a h.1, callsIn_callees b h.2, Bool.and_self]
  | .jmp .., _ | .ret .., _ | .unreachable, _ => by simp only [callsIn]

theorem callsInAlts_callees {A : String → Bool} : ∀ as : List (Alt Code), (Code.calleesAltList as).all A = true →
    callsInAlts A as = true
  | [], _ => by simp only [callsInAlts]
  | .ctorAlt _ _ _ b :: as, h | .litAlt _ b :: as, h => by
    simp only [Code.calleesAltList, Code.calleesAlt, List.all_append, Bool.and_eq_true] at h
    simp only [callsInAlts, callsIn_callees b h.1, callsInAlts_callees as h.2, Bool.and_self]
end

theorem callsIn_imp {A B : String → Bool} (hAB : ∀ f, A f = true → B f = true) {c : Code} (h : c.callees.all A = true) :
    callsIn B c = true := callsIn_callees c (List.all_eq_true.mpr fun f hf => hAB f (List.all_eq_true.mp h f hf))

/-- What `parts` makes of a declaration. -/
theorem parts_cases (d : Decl × Option JoinPointId) : parts d = (d.1, none) ∨ ∃ i body slow,
    cutCode i (coldName d.1.name) (d.1.params.map (·.id)) d.1.retTy (d.1.maxVar + 1) d.1.body = some (body, slow) ∧
    readsOnly (d.1.params.map (·.id)) slow = true ∧
    parts d = ({ d.1 with body }, some { d.1 with name := coldName d.1.name, body := slow, recursive := true }) := by
  unfold parts
  split
  · rename_i a b h
    obtain ⟨i, -, hc⟩ := Option.bind_eq_some_iff.mp h
    unfold cut at hc
    split at hc <;> try contradiction
    rename_i body slow hk
    split at hc <;> try contradiction
    rename_i hr
    rw [Bool.and_eq_true] at hr
    cases hc
    exact .inr ⟨i, body, slow, hk, hr.1, rfl⟩
  · exact .inl rfl

theorem parts_name (d : Decl × Option JoinPointId) : (parts d).1.name = d.1.name ∧ (parts d).1.params = d.1.params := by
  rcases parts_cases d with h | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩

theorem parts_slow {d : Decl × Option JoinPointId} {b : Decl} (h : (parts d).2 = some b) : b.name = coldName d.1.name := by
  rcases parts_cases d with h' | ⟨_, _, _, _, _, h'⟩ <;> rw [h'] at h <;> cases h
  rfl

variable {ds : List (Decl × Option JoinPointId)} {f : String}

/-- A name of the old module finds the first part. -/
theorem find_old (hf : isCold f = false) : (ds.map (parts · |>.1) ++ ds.filterMap (parts · |>.2)).find? (·.name == f) =
    (ds.find? (·.1.name == f)).map (parts · |>.1) := by
  have hn : (ds.filterMap (parts · |>.2)).find? (·.name == f) = none := List.find?_eq_none.mpr fun b hb he => by
    obtain ⟨d, _, hb⟩ := List.mem_filterMap.mp hb
    rw [← beq_iff_eq.mp he, parts_slow hb, isCold_coldName] at hf
    cases hf
  rw [List.find?_append, hn, Option.or_none, List.find?_map]
  congr 2
  funext d
  simp only [Function.comp, (parts_name d).1]

/-- The name of the second part of the first declaration with its name finds this part. -/
theorem find_new (hc : ∀ d ∈ ds, isCold d.1.name = false) {d : Decl × Option JoinPointId} {b : Decl}
    (hd : ds.find? (·.1.name == d.1.name) = some d) (hb : (parts d).2 = some b) :
    (ds.map (parts · |>.1) ++ ds.filterMap (parts · |>.2)).find? (·.name == coldName d.1.name) = some b := by
  have hn : (ds.map (parts · |>.1)).find? (·.name == coldName d.1.name) = none := List.find?_eq_none.mpr fun a ha he => by
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp ha
    have := hc c hm
    rw [← (parts_name c).1, beq_iff_eq.mp he, isCold_coldName] at this
    cases this
  rw [List.find?_append, hn, Option.none_or]
  clear hn hc
  induction ds with
  | nil => cases hd
  | cons c cs ih =>
    rw [List.find?_cons] at hd
    split at hd
    · cases hd
      rw [List.filterMap_cons_some (f := (parts · |>.2)) hb, List.find?_cons_of_pos (by rw [parts_slow hb]; exact beq_self_eq_true _)]
    · rename_i hne
      cases h2 : (parts c).2 with
      | none => rw [List.filterMap_cons_none (f := (parts · |>.2)) h2]; exact ih hd
      | some b' =>
        rw [List.filterMap_cons_some (f := (parts · |>.2)) h2, List.find?_cons_of_neg]
        · exact ih hd
        · rw [parts_slow h2, beq_iff_eq]
          intro he
          rw [coldName_inj he, beq_self_eq_true] at hne
          cases hne

/-- **Cutting is sound, for all functions and all join points.** -/
theorem run_modRefines (ext : ExtOracle) (Adm : DeclAdmitted) (ds : List (Decl × Option JoinPointId)) (m : Module) :
    ModRefines ext Adm { m with decls := ds.map (·.1) } (run ds m) := by
  unfold run
  dsimp only
  split
  case isFalse => exact ModRefines.refl _ _ _
  rename_i hu
  simp only [unused, Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.not_eq_true'] at hu
  have cold : ∀ d ∈ ds, isCold d.1.name = false := fun d hd => (hu.1 d hd).1
  refine modRefines_of_extOn (A := fun f => !isCold f) ?_ fun fn d hd => ?_
  · refine List.all_eq_true.mpr fun D hD => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (show D ∈ ds.map (·.1) from hD)
    exact callsIn_imp (A := fun f => !isCold f) (fun f hf => by simp [declOr, hf])
      (List.all_eq_true.mpr fun f hf => by simpa using (hu.1 d hd).2 f hf)
  let P' := progOf (extOn (fun f => !isCold f) ext) { m with decls := ds.map (parts · |>.1) ++ ds.filterMap (parts · |>.2) }
  -- the first part of a function does what the function did
  have part : ∀ {d : Decl × Option JoinPointId}, ds.find? (·.1.name == d.1.name) = some d → ∀ {e h Q},
      OmniEval P' e [] h d.1.body Q → OmniEval P' e [] h (parts d).1.body Q := fun {d} hd {e h Q} H => by
    rcases parts_cases d with hp | ⟨i, body, slow, hk, hr, hp⟩
    · rw [hp]; exact H
    · rw [hp]
      exact cutCode_ok (D := { d.1 with name := coldName d.1.name, body := slow, recursive := true })
        (find_new cold hd (by rw [hp])) rfl hr hk H
  have find : ∀ {fn : String} {D : Decl}, (ds.map (·.1)).find? (·.name == fn) = some D → ∃ d, d.1 = D ∧
      ds.find? (·.1.name == d.1.name) = some d ∧
      (ds.map (parts · |>.1) ++ ds.filterMap (parts · |>.2)).find? (·.name == fn) = some (parts d).1 := fun {fn D} h => by
    rw [List.find?_map, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    have hn : (d.1.name == fn) = true := by have := List.find?_some hd; exact this
    have hd : ds.find? (·.1.name == fn) = some d := hd
    exact ⟨d, rfl, by rw [beq_iff_eq.mp hn]; exact hd,
      by rw [find_old (beq_iff_eq.mp hn ▸ cold d (List.mem_of_find?_eq_some hd)), hd]; rfl⟩
  have all : ∀ {e js h c Q}, OmniEval (progOf (extOn (fun f => !isCold f) ext) { m with decls := ds.map (·.1) }) e js h c Q →
      OmniEval P' e js h c Q := fun H => by
    induction H with
    | ret a b q => exact .ret a b q
    | letLit _ ih => exact .letLit ih
    | letOp a b _ ih => exact .letOp a b ih
    | alloc a b d _ ih => exact .alloc a b d ih
    | reuse a b d e _ ih => exact .reuse a b d e ih
    | rcInc a b _ ih => exact .rcInc a b ih
    | rcDec a b _ ih => exact .rcDec a b ih
    | callInternal a hf b _ _ ihb ihk =>
      obtain ⟨d, rfl, hd, hf'⟩ := find hf
      exact .callInternal a hf' (by rw [(parts_name d).2]; exact b) (part hd ihb) ihk
    | callExtern a hf hx _ ihk =>
      refine .callExtern a ?_ hx ihk
      have hc := hx.1
      simp only [Bool.not_eq_true'] at hc
      have hf : (ds.map (·.1)).find? _ = none := hf
      rw [List.find?_map, Option.map_eq_none_iff] at hf
      exact (find_old hc).trans (congrArg (Option.map (parts · |>.1)) hf)
    | cases a hm _ ih => exact .cases a hm ih
    | jp _ ih => exact .jp ih
    | jmp a hf b _ ih => exact .jmp a hf b ih
    | guardTrue a _ ih => exact .guardTrue a ih
    | guardFalse a _ ih => exact .guardFalse a ih
  obtain ⟨d, rfl, hd, hf'⟩ := find hd
  exact ⟨_, hf', (parts_name d).2, fun _ _ _ _ _ _ H => part hd (all H)⟩

theorem run_externSigs (ds : List (Decl × Option JoinPointId)) (m : Module) : (run ds m).externSigs = m.externSigs := by
  unfold run; dsimp only; split <;> rfl

/-- Nothing is cut where no join point is named. -/
theorem run_idle (ds : List Decl) (m : Module) : run (ds.map (·, none)) m = { m with decls := ds } := by
  have h1 : (ds.map (·, (none : Option JoinPointId))).map (·.1) = ds := by simp [Function.comp_def]
  have h2 : (ds.map (·, (none : Option JoinPointId))).map (parts · |>.1) = ds := by simp [Function.comp_def, parts]
  have h3 : (ds.map (·, (none : Option JoinPointId))).filterMap (parts · |>.2) = [] := by
    simp [List.filterMap_eq_nil_iff, parts]
  unfold run
  rw [h1, h2, h3, List.append_nil]
  dsimp only
  split <;> rfl

end LeanNative.Proofs.Passes.OutlineProofs
