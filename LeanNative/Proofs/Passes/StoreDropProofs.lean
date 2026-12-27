import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Semantics.Wave1Specs
import LeanNative.Transform.StoreDrop

/-!
# `StoreDrop` refines (`LeanNative.Proofs.Passes.StoreDropProofs`)

`storeDrop_modRefines` holds for every module under one law, `StoreDropSpec`: the runtime function
`lean_native_rt_ctor_set_dec` does what a store followed by `dec` does. The law says nothing about exclusive or blank
cells, so the pass has nothing to show about them. `store_drop_firing` is a run in which the cell is freed.
-/

namespace LeanNative.Proofs.Passes.StoreDropProofs

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.StoreDrop
open LeanNative.Proofs.Passes.ModRefines

/-- **The law.** Whenever the store has an outcome and the `dec` of the same cell has one after it, the one call has the
outcome of both. -/
def StoreDropSpec (ext : ExtOracle) : Prop :=
  ∀ (o i z : Val) (h : Heap) (Q : Val → Heap → Prop), ext store [o, i, z] h Q →
    (∀ r h', Q r h' → ∃ h'', heapRcDec h' o 1 = some h'') →
    ext storeDrop [o, i, z] h fun r h'' => ∃ h', Q r h' ∧ heapRcDec h' o 1 = some h''

theorem dropped_inv {zs : List VarId} {d : VarId} {f : String} {args : List VarId} {k r : Code}
    (h : dropped? zs d f args k = some r) :
    ∃ t i z, k = .rcDec t 1 r ∧ args = [t, i, z] ∧ f = store ∧ d ≠ t := by
  unfold dropped? at h
  split at h
  · split at h
    · split at h
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c
        obtain ⟨⟨⟨rfl, rfl⟩, ne⟩, _⟩ := c
        cases h; exact ⟨_, _, _, rfl, rfl, rfl, ne⟩
      · cases h
    · cases h
  · cases h

theorem match_code {zs : List VarId} {s : Val} {h : Heap} {env env' : VarEnv} {b : Code} {df : Option Code} :
    ∀ {as : List (Alt Code)}, matchCases s h env as df = some (env', b) →
      matchCases s h env (codeAlts zs as) (codeOpt zs df) = some (env', code zs b)
  | [], hm => by
    cases df <;> simp only [matchCases, codeAlts, codeOpt, Option.map_eq_some_iff, Prod.mk.injEq] at hm ⊢
    · obtain ⟨c, hc, _⟩ := hm; cases hc
    · obtain ⟨c, hc, rfl, rfl⟩ := hm; cases hc; exact ⟨_, rfl, rfl, rfl⟩
  | .litAlt l c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    split at hm
    · rename_i e; simp only [e, ↓reduceIte]; cases hm; rfl
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm
  | .ctorAlt t os ss c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    cases s with
    | word _ _ => cases hm
    | unit => cases hm
    | imm n =>
      simp only at hm ⊢
      split at hm
      · rename_i e; simp only [e, ↓reduceIte]; cases hm; rfl
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm
    | ptr a =>
      simp only at hm ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at hm
      | some o =>
        simp only [hl] at hm ⊢
        split at hm
        · rename_i e0
          split at hm
          · rename_i e; simp only [e0, e, ↓reduceIte]; cases hm; rfl
          · rename_i e1
            split at hm
            · rename_i e; simp only [e0, e1, e, Bool.false_eq_true, ↓reduceIte]; cases hm; rfl
            · cases hm
        · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm

mutual
/-- A join in scope, before and after the pass. -/
def Entry : JPEntry → JPEntry → Prop
  | .mk i ps env jps b, .mk i' ps' env' jps' b' => i' = i ∧ ps' = ps ∧ env' = env ∧ Entries jps jps' ∧ ∃ zs, b' = code zs b
def Entries : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | e :: es, e' :: es' => Entry e e' ∧ Entries es es'
  | _, _ => False
end

theorem entry_id : ∀ {e e' : JPEntry}, Entry e e' → e'.id = e.id
  | .mk .., .mk .., h => by rw [Entry] at h; exact h.1

theorem entries_filter (i : JoinPointId) : ∀ {l l' : List JPEntry}, Entries l l' →
    Entries (l.filter (fun e => e.id != i)) (l'.filter (fun e => e.id != i))
  | [], [], _ => by simp only [List.filter_nil, Entries]
  | [], _ :: _, h | _ :: _, [], h => by simp only [Entries] at h
  | e :: l, e' :: l', h => by
    rw [Entries] at h
    simp only [List.filter_cons, entry_id h.1]
    split
    · rw [Entries]; exact ⟨h.1, entries_filter i h.2⟩
    · exact entries_filter i h.2

theorem entries_find (i : JoinPointId) {e : JPEntry} : ∀ {l l' : List JPEntry}, Entries l l' →
    l.find? (fun e => e.id == i) = some e → ∃ e', l'.find? (fun e => e.id == i) = some e' ∧ Entry e e'
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => by simp only [Entries] at h
  | a :: l, a' :: l', h, hf => by
    rw [Entries] at h
    simp only [List.find?_cons, entry_id h.1] at hf ⊢
    split at hf
    · cases hf; exact ⟨a', rfl, h.1⟩
    · exact entries_find i h.2 hf

theorem find_runDecl {fn : String} : ∀ {l : List Decl},
    (l.map runDecl).find? (·.name == fn) = (l.find? (·.name == fn)).map runDecl
  | [] => rfl
  | d :: l => by
    simp only [List.map_cons, List.find?_cons, runDecl]
    split
    · rfl
    · exact find_runDecl

theorem lookup_bind_ne {env : VarEnv} {x y : VarId} {v : Val} (ne : x ≠ y) :
    (env.bind x v).lookup? y = env.lookup? y := by
  have hf : ∀ l : VarEnv, ((l.filter fun p => p.1 != x).find? fun p => p.1 == y) = l.find? fun p => p.1 == y := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      by_cases e : p.1 = x
      · have gone : (p.1 != x) = false := by rw [e]; exact bne_self_eq_false x
        have other : (p.1 == y) = false := by rw [e]; exact beq_false_of_ne ne
        simp only [List.filter_cons, gone, Bool.false_eq_true, ↓reduceIte, ih, List.find?_cons, other]
      · simp only [List.filter_cons, bne_iff_ne.2 e, ↓reduceIte, List.find?_cons, ih]
  simp only [VarEnv.bind, VarEnv.lookup?, List.find?_cons, beq_false_of_ne ne, hf]

theorem code_sim {ext : ExtOracle} {m m' : Module} (law : StoreDropSpec ext) (hm : m'.decls = m.decls.map runDecl)
    (free : ∀ f, f = store ∨ f = storeDrop → m.decls.find? (·.name == f) = none)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} (hE : OmniEval (progOf ext m) env jps h c Q) :
    ∀ zs {jps'}, Entries jps jps' → OmniEval (progOf ext m') env jps' h (code zs c) Q := by
  have find (f : String) : (progOf ext m').decls.find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl := by
    show m'.decls.find? _ = _
    rw [hm]; exact find_runDecl
  induction hE with
  | ret h1 h2 h3 => intro _ _ _; rw [code]; exact .ret h1 h2 h3
  | @letLit _ _ _ _ _ l _ _ _ ih =>
    intro _ _ hj
    by_cases e : l = .imm 0
    · subst e; rw [code]; exact .letLit (ih _ hj)
    · rw [code]
      · exact .letLit (ih _ hj)
      · exact e
  | letOp h1 h2 _ ih => intro _ _ hj; rw [code]; exact .letOp h1 h2 (ih _ hj)
  | alloc h1 h2 h3 _ ih => intro _ _ hj; rw [code]; exact .alloc h1 h2 h3 (ih _ hj)
  | reuse h1 h2 h3 h4 _ ih => intro _ _ hj; rw [code]; exact .reuse h1 h2 h3 h4 (ih _ hj)
  | rcInc h1 h2 _ ih => intro _ _ hj; rw [code]; exact .rcInc h1 h2 (ih _ hj)
  | rcDec h1 h2 _ ih => intro _ _ hj; rw [code]; exact .rcDec h1 h2 (ih _ hj)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    intro zs _ hj; rw [code]
    simp only
    split
    · rename_i r hr
      obtain ⟨_, _, _, _, _, rfl, _⟩ := dropped_inv hr
      cases (free _ (.inl rfl)).symm.trans h2
    · exact .callInternal h1 (d := runDecl _) ((find _).trans (congrArg _ h2)) h3
        (show OmniEval _ _ [] _ (code _ _) _ from ih1 _ (by rw [Entries]; trivial)) fun v h' q => ih2 v h' q _ hj
  | @callExtern env jps h dst ty fn args vals k Q Qmid h1 h2 h3 _ ih =>
    intro zs jps' hj; rw [code]
    simp only
    split
    · rename_i r hr
      obtain ⟨t, i, z, hk, rfl, rfl, ne⟩ := dropped_inv hr
      -- the three arguments, and the run of `dec t` after every outcome of the store
      simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h1
      obtain ⟨o, ho, _, ⟨vi, hi, _, ⟨vz, hz, _, rfl, rfl⟩, rfl⟩, rfl⟩ := h1
      have after (v : Val) (h' : Heap) (q : Qmid v h') :
          ∃ h'', heapRcDec h' o 1 = some h'' ∧ OmniEval (progOf ext m') (env.bind dst v) jps' h'' r Q := by
        have run := ih v h' q zs hj
        rw [hk] at run
        cases run with
        | rcDec e1 e2 e3 =>
          rw [lookup_bind_ne ne, ho] at e1; cases e1
          exact ⟨_, e2, e3⟩
      refine .callExtern (argVals := [o, vi, vz]) (by simp [ho, hi, hz]) ((find _).trans (congrArg _ (free _ (.inr rfl))))
        (law o vi vz h Qmid h3 fun v h' q => (after v h' q).imp fun _ x => x.1) ?_
      rintro v h'' ⟨h', q, e⟩
      obtain ⟨_, e', run⟩ := after v h' q
      cases e.symm.trans e'; exact run
    · exact .callExtern h1 ((find _).trans (congrArg _ h2)) h3 fun v h' q => ih v h' q _ hj
  | cases h1 h2 _ ih => intro _ _ hj; rw [code]; exact .cases h1 (match_code h2) (ih _ hj)
  | jp _ ih =>
    intro _ _ hj; rw [code]
    exact .jp (ih _ (by rw [Entries, Entry]; exact ⟨⟨rfl, rfl, rfl, hj, _, rfl⟩, entries_filter _ hj⟩))
  | jmp h1 h2 h3 _ ih =>
    intro _ _ hj; rw [code]
    obtain ⟨⟨i, ps, env, js, b⟩, hf, he⟩ := entries_find _ hj h2
    have he' := he
    rw [Entry] at he
    obtain ⟨rfl, rfl, rfl, hjs, zs, rfl⟩ := he
    exact .jmp h1 hf h3 (ih zs (by rw [Entries]; exact ⟨he', entries_filter _ hjs⟩))
  | guardTrue h1 _ ih => intro _ _ hj; rw [code]; exact .guardTrue h1 (ih _ hj)
  | guardFalse h1 _ ih => intro _ _ hj; rw [code]; exact .guardFalse h1 (ih _ hj)

/-- **`StoreDrop` refines** under the one law. A module without a store needs no law. -/
theorem storeDrop_modRefines {ext : ExtOracle} (Adm : DeclAdmitted) (m : Module)
    (law : StoreDropSpec ext ∨ idle m = true) : ModRefines ext Adm m (runModule m) := by
  by_cases off : idle m = true
  · rw [runModule_idle off]; exact ModRefines.refl _ _ _
  · have law := law.resolve_right off
    have free (f : String) (hf : f = store ∨ f = storeDrop) : m.decls.find? (·.name == f) = none := by
      rw [List.find?_eq_none]
      intro d hd e
      refine off ?_
      simp only [idle, Bool.or_eq_true, List.any_eq_true]
      refine .inr ⟨d, hd, ?_⟩
      rcases hf with rfl | rfl
      · exact .inl e
      · exact .inr e
    have run : runModule m = { m with decls := m.decls.map runDecl } := ite_eq_right off
    rw [run]
    intro fn d hd
    exact ⟨runDecl d, find_runDecl.trans (congrArg _ hd), rfl, fun _ _ _ _ _ _ hE =>
      code_sim law rfl free hE _ (by rw [Entries]; trivial)⟩

/-- The two runtime functions on the model heap. -/
def model : ExtOracle := fun f args h Q =>
  match args with
  | [.ptr a, .word .i32 i, z] =>
    ∃ h', Wave1Specs.heapObjSet h a i.toNat z = some h' ∧
      ((f = store ∧ Q .unit h') ∨ (f = storeDrop ∧ ∃ h'', heapRcDec h' (.ptr a) 1 = some h'' ∧ Q .unit h''))
  | _ => False

theorem model_spec : StoreDropSpec model := by
  intro o i z h Q hs hd
  unfold model at hs ⊢
  split at hs
  · rename_i heq
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨h', e, ⟨_, q⟩ | ⟨ne, _⟩⟩ := hs
    · obtain ⟨h'', e'⟩ := hd _ _ q
      exact ⟨h', e, .inr ⟨rfl, h'', e', h', q, e'⟩⟩
    · exact absurd ne (by decide)
  · exact hs.elim

/-- A cell with two fields, cleared and dropped. -/
def cleared : Module :=
  { moduleName := "cleared", decls := [{
    name := "f", params := [], retTy := .obj, body :=
      .letLit 0 .obj (.imm 0) <| .letLit 1 .obj (.imm 7) <| .alloc 2 0 [1, 1] [] <|
      .letLit 3 (.scalar .i32) (.word .i32 0) <| .call 4 .unit store [2, 3, 0] <|
      .letLit 5 (.scalar .i32) (.word .i32 1) <| .call 6 .unit store [2, 5, 0] <| .rcDec 2 1 (.ret 1) }] }

/-- The pass fires on the second store, and its theorem covers the module. -/
theorem storeDrop_firing :
    idle cleared = false ∧ ModRefines model (fun _ _ _ _ _ => True) cleared (runModule cleared) ∧
    (runModule cleared).decls.map (·.body) =
      [.letLit 0 .obj (.imm 0) <| .letLit 1 .obj (.imm 7) <| .alloc 2 0 [1, 1] [] <|
       .letLit 3 (.scalar .i32) (.word .i32 0) <| .call 4 .unit store [2, 3, 0] <|
       .letLit 5 (.scalar .i32) (.word .i32 1) <| .call 6 .unit storeDrop [2, 5, 0] (.ret 1)] :=
  ⟨by decide +kernel, storeDrop_modRefines _ _ (.inl model_spec), by rfl⟩

/-- The store alone, without the drop, is not what the law asks for: such a runtime function breaks it. -/
theorem forgotten_drop_refused : ¬ StoreDropSpec fun f args h Q => (f = storeDrop ∨ f = store) ∧ model store args h Q := by
  intro law
  let h : Heap := (⟨[], 1⟩ : Heap).writeCell 1 ⟨1, 0, [.imm 7], []⟩
  let h1 : Heap := (⟨[], 1⟩ : Heap).writeCell 1 ⟨1, 0, [.imm 0], []⟩
  have stored : Wave1Specs.heapObjSet h 1 0 (.imm 0) = some h1 := rfl
  have freed : heapRcDec h1 (.ptr 1) 1 = some (h1.eraseCell 1) := by
    simp [heapRcDec, heapRcDecAux, heapRcDecList, h1, Heap.lookup?, Heap.writeCell]
  obtain ⟨_, h', e, ⟨_, h2, e2, e3⟩ | ⟨ne, _⟩⟩ := law (.ptr 1) (.word .i32 0) (.imm 0) h (fun _ h' => h' = h1)
    ⟨.inr rfl, _, stored, .inl ⟨rfl, rfl⟩⟩ (fun _ h' q => by rw [q]; exact ⟨_, freed⟩)
  · cases stored.symm.trans e
    cases e2
    exact absurd (congrArg (Option.map fun h => (h.lookup? 1).isSome) (freed.symm.trans e3)) (by decide)
  · exact absurd ne (by decide)

end LeanNative.Proofs.Passes.StoreDropProofs
