import LeanNative.Proofs.Passes.HeapRenameEnv
import LeanNative.Proofs.Passes.HeapRenameOps
import LeanNative.Transform.UnboxScalarTuple

/-!
# UnboxScalarTuple: facts tracked by `UnboxEnv` (`LeanNative.Proofs.Passes.UnboxFacts`)

`UFacts u env h`: every boxed-scalar entry of `u` describes a `box` result in `env`
(`BoxFact`) and every local-tuple entry describes a live cell of `h` with the recorded
tag, fields and scalars (`TupleFact`). Facts are stated on the reference side.
Maintenance: erasure (`ufacts_erase_list`), clearing tuples (`ufacts_clear`), `bindBox`
(`ufacts_bindBox`), allocation (`ufacts_bindTuple`), heap changes that keep cell contents
(`tupleFact_heap`). Uses: `lookupBox_fact`, `lookupObjField_fact`, `lookupScalarField_fact`.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem sty_eq_of_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem sty_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

/-! ## Facts -/

def BoxFact (env : VarEnv) : VarId × ScalarTy × VarId → Prop
  | (b, s, src) => s.bits ≤ 32 ∧
      ∃ a, env.lookup? src = some (.word s a) ∧ env.lookup? b = some (.imm (s.clamp a).toNat)

def TupleFact (env : VarEnv) (h : Heap) : VarId × Nat × List VarId × List (VarId × ScalarTy) → Prop
  | (t, tag, objs, scs) => ∃ a o, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧
      o.tag = tag ∧ objs.mapM env.lookup? = some o.objs ∧ (∀ v ∈ o.objs, valWellFormed h v = true) ∧
      ∃ l, scs.mapM (scRead env) = some l ∧ o.scalars = layoutScalars l

/-- What a drop leaves of `TupleFact`: if the cell is still alive, it has the recorded fields. -/
def HeldFact (env : VarEnv) (h : Heap) : VarId × Nat × List VarId × List (VarId × ScalarTy) → Prop
  | (t, _, objs, scs) => ∃ a ovs svs, env.lookup? t = some (.ptr a) ∧ a < h.nextAddr ∧
      objs.mapM env.lookup? = some ovs ∧ scs.mapM (scRead env) = some svs ∧
      ∀ o, h.lookup? a = some o → o.objs = ovs ∧ o.scalars = layoutScalars svs

def WeakTupleFact (env : VarEnv) (h : Heap) : VarId × Nat × List (VarId × ScalarTy) → Prop
  | (t, numObjs, scs) => ∃ a svs, a < h.nextAddr ∧ env.lookup? t = some (.ptr a) ∧
      scs.mapM (scRead env) = some svs ∧
      ∀ o, h.lookup? a = some o → o.objs.length = numObjs ∧ o.scalars = layoutScalars svs

def UFacts (u : UnboxEnv) (env : VarEnv) (h : Heap) : Prop :=
  (∀ f ∈ u.boxedScalars, BoxFact env f) ∧
  (∀ f ∈ u.localTuples, TupleFact env h f) ∧
  (∀ f ∈ u.heldTuples, HeldFact env h f) ∧
  (∀ f ∈ u.weakTuples, WeakTupleFact env h f)

/-- Every cell of `h'` that `h` could hold was in `h` with the same fields. -/
def Older (h h' : Heap) : Prop :=
  h.nextAddr ≤ h'.nextAddr ∧ ∀ a o', a < h.nextAddr → h'.lookup? a = some o' →
    ∃ o, h.lookup? a = some o ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars

theorem older_refl (h : Heap) : Older h h := ⟨Nat.le_refl _, fun _ o _ ho => ⟨o, ho, rfl, rfl⟩⟩

theorem older_trans {h1 h2 h3 : Heap} (a : Older h1 h2) (b : Older h2 h3) : Older h1 h3 := by
  refine ⟨Nat.le_trans a.1 b.1, fun x o hx ho => ?_⟩
  obtain ⟨o2, h2', e1, e2⟩ := b.2 x o (Nat.lt_of_lt_of_le hx a.1) ho
  obtain ⟨o1, h1', e3, e4⟩ := a.2 x o2 hx h2'
  exact ⟨o1, h1', e1.trans e3, e2.trans e4⟩

theorem ufacts_empty (env : VarEnv) (h : Heap) (n : Nat) : UFacts { fuel := n } env h :=
  ⟨fun _ hf => by simp at hf, fun _ hf => by simp at hf, fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩

/-! ## Congruence -/

theorem mapM_congr' {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      mapM_congr' (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mapM_bind_notin' {env : VarEnv} {x : VarId} {v : Val} :
    ∀ {xs : List VarId}, xs.contains x = false → xs.mapM (env.bind x v).lookup? = xs.mapM env.lookup?
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    have hyx : ¬ y = x := fun e => h.1 e.symm
    simp only [List.mapM_cons, lookup_bind, hyx, ↓reduceIte,
      mapM_bind_notin' (xs := ys) (by simpa using h.2)]

theorem boxFact_congr {env env' : VarEnv} {f : VarId × ScalarTy × VarId} (hf : BoxFact env f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1) (h2 : env'.lookup? f.2.2 = env.lookup? f.2.2) :
    BoxFact env' f := by
  obtain ⟨b, s, src⟩ := f
  obtain ⟨hb, a, ha, hb'⟩ := hf
  exact ⟨hb, a, h2 ▸ ha, h1 ▸ hb'⟩

theorem tupleFact_congr {env env' : VarEnv} {h : Heap}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : TupleFact env h f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1) (h2 : ∀ x ∈ f.2.2.1, env'.lookup? x = env.lookup? x)
    (h3 : ∀ p ∈ f.2.2.2, env'.lookup? p.1 = env.lookup? p.1) : TupleFact env' h f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, o, ht, ho, htag, hobjs, hwf, l, hscs, hl⟩ := hf
  refine ⟨a, o, h1 ▸ ht, ho, htag, (mapM_congr' h2).trans hobjs, hwf, l, ?_, hl⟩
  rw [← hscs]
  apply mapM_congr'
  intro p hp
  obtain ⟨x, s⟩ := p
  simp only [scRead, h3 _ hp]

theorem heldFact_congr {env env' : VarEnv} {h : Heap}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : HeldFact env h f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1) (h2 : ∀ x ∈ f.2.2.1, env'.lookup? x = env.lookup? x)
    (h3 : ∀ p ∈ f.2.2.2, env'.lookup? p.1 = env.lookup? p.1) : HeldFact env' h f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, ovs, svs, ht, ha, hobjs, hscs, hc⟩ := hf
  refine ⟨a, ovs, svs, h1 ▸ ht, ha, (mapM_congr' h2).trans hobjs, ?_, hc⟩
  rw [← hscs]
  apply mapM_congr'
  intro p hp
  obtain ⟨x, s⟩ := p
  simp only [scRead, h3 _ hp]

theorem weakTupleFact_congr {env env' : VarEnv} {h : Heap}
    {f : VarId × Nat × List (VarId × ScalarTy)} (hf : WeakTupleFact env h f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1)
    (h3 : ∀ p ∈ f.2.2, env'.lookup? p.1 = env.lookup? p.1) : WeakTupleFact env' h f := by
  obtain ⟨t, numObjs, scs⟩ := f
  obtain ⟨a, svs, hlt, ht, hscs, hcell⟩ := hf
  refine ⟨a, svs, hlt, h1 ▸ ht, ?_, hcell⟩
  rw [← hscs]
  apply mapM_congr'
  intro p hp
  obtain ⟨x, s⟩ := p
  simp only [scRead, h3 _ hp]

theorem heldFact_heap {env : VarEnv} {h h' : Heap} (hk : Older h h')
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : HeldFact env h f) :
    HeldFact env h' f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, ovs, svs, ht, ha, hobjs, hscs, hc⟩ := hf
  refine ⟨a, ovs, svs, ht, Nat.lt_of_lt_of_le ha hk.1, hobjs, hscs, fun o' ho' => ?_⟩
  obtain ⟨o, ho, e1, e2⟩ := hk.2 a o' ha ho'
  exact ⟨e1.trans (hc o ho).1, e2.trans (hc o ho).2⟩

theorem heldFact_of_tuple {env : VarEnv} {h : Heap} (hlive : ∀ a, h.isLive a = true → a < h.nextAddr)
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : TupleFact env h f) :
    HeldFact env h f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, o, ht, ho, -, hobjs, -, l, hscs, hl⟩ := hf
  refine ⟨a, _, _, ht, hlive a (by simp [Heap.isLive, ho]), hobjs, hscs, fun o' ho' => ?_⟩
  rw [ho] at ho'; cases ho'; exact ⟨rfl, hl⟩

theorem weakTupleFact_sub {env : VarEnv} {h h' : Heap}
    (hna : h.nextAddr ≤ h'.nextAddr)
    (hsub : ∀ a o', a < h.nextAddr → h'.lookup? a = some o' →
      ∃ o, h.lookup? a = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars)
    {f : VarId × Nat × List (VarId × ScalarTy)} (hf : WeakTupleFact env h f) :
    WeakTupleFact env h' f := by
  obtain ⟨t, numObjs, scs⟩ := f
  obtain ⟨a, svs, hlt, ht, hscs, hcell⟩ := hf
  refine ⟨a, svs, Nat.lt_of_lt_of_le hlt hna, ht, hscs, fun o' ho' => ?_⟩
  obtain ⟨o, ho, elen, escs⟩ := hsub a o' hlt ho'
  obtain ⟨hlen, hos⟩ := hcell o ho
  exact ⟨elen.trans hlen, escs.trans hos⟩

theorem weakTupleFact_heap {env : VarEnv} {h h' : Heap} (hk : Older h h')
    {f : VarId × Nat × List (VarId × ScalarTy)} (hf : WeakTupleFact env h f) :
    WeakTupleFact env h' f :=
  weakTupleFact_sub hk.1 (fun a o' ha ho' => by
    obtain ⟨o, ho, e1, e2⟩ := hk.2 a o' ha ho'
    exact ⟨o, ho, congrArg List.length e1, e2⟩) hf

/-- Heap changes that keep every live cell's tag, fields and scalars preserve tuple facts. -/
theorem tupleFact_heap {env : VarEnv} {h h' : Heap}
    (hk : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars)
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : TupleFact env h f) :
    TupleFact env h' f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, o, ht, ho, htag, hobjs, hwf, l, hscs, hl⟩ := hf
  obtain ⟨o', ho', e1, e2, e3⟩ := hk a o ho
  refine ⟨a, o', ht, ho', e1.trans htag, e2 ▸ hobjs, fun v hv => ?_, l, hscs, e3.trans hl⟩
  rw [e2] at hv
  have := hwf v hv
  cases v with
  | ptr b =>
    simp only [valWellFormed, Heap.isLive] at this ⊢
    cases hb : h.lookup? b with
    | none => rw [hb] at this; simp at this
    | some ob => obtain ⟨ob', hb', -⟩ := hk b ob hb; simp [hb']
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

/-! ## Erasure -/

theorem mem_erase_box {u : UnboxEnv} {x : VarId} {f : VarId × ScalarTy × VarId}
    (hf : f ∈ (u.erase x).boxedScalars) : f ∈ u.boxedScalars ∧ f.1 ≠ x ∧ f.2.2 ≠ x := by
  obtain ⟨b, s, src⟩ := f
  simp only [UnboxEnv.erase, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
  exact ⟨hf.1, hf.2.1, hf.2.2⟩

theorem mem_erase_tuple {u : UnboxEnv} {x : VarId}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : f ∈ (u.erase x).localTuples) :
    f ∈ u.localTuples ∧ f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x := by
  obtain ⟨t, tag, objs, scs⟩ := f
  simp only [UnboxEnv.erase, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hf
  refine ⟨hf.1, hf.2.1.1, ?_, ?_⟩
  · have := hf.2.1.2; simpa using this
  · intro p hp e
    have := hf.2.2
    rw [List.any_eq_false] at this
    exact this p hp (by simp [e])

theorem mem_erase_held {u : UnboxEnv} {x : VarId}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : f ∈ (u.erase x).heldTuples) :
    f ∈ u.heldTuples ∧ f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x :=
  mem_erase_tuple (u := { u with localTuples := u.heldTuples }) hf

theorem mem_foldl_erase_box :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × ScalarTy × VarId},
      f ∈ (xs.foldl UnboxEnv.erase u).boxedScalars → f ∈ u.boxedScalars ∧ f.1 ∉ xs ∧ f.2.2 ∉ xs
  | [], _, _, hf => ⟨hf, by simp, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2, h3⟩ := mem_foldl_erase_box xs hf
    obtain ⟨h4, h5, h6⟩ := mem_erase_box h1
    refine ⟨h4, ?_, ?_⟩ <;> simp only [List.mem_cons, not_or] <;> exact ⟨by assumption, by assumption⟩

theorem mem_foldl_erase_tuple :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × Nat × List VarId × List (VarId × ScalarTy)},
      f ∈ (xs.foldl UnboxEnv.erase u).localTuples → f ∈ u.localTuples ∧
        ∀ x ∈ xs, f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x
  | [], _, _, hf => ⟨hf, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2⟩ := mem_foldl_erase_tuple xs hf
    obtain ⟨h4, h5⟩ := mem_erase_tuple h1
    refine ⟨h4, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h5
    · exact h2 y hy

theorem mem_foldl_erase_held :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × Nat × List VarId × List (VarId × ScalarTy)},
      f ∈ (xs.foldl UnboxEnv.erase u).heldTuples → f ∈ u.heldTuples ∧
        ∀ x ∈ xs, f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x
  | [], _, _, hf => ⟨hf, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2⟩ := mem_foldl_erase_held xs hf
    obtain ⟨h4, h5⟩ := mem_erase_held h1
    refine ⟨h4, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h5
    · exact h2 y hy

theorem mem_erase_weakTuple {u : UnboxEnv} {x : VarId}
    {f : VarId × Nat × List (VarId × ScalarTy)} (hf : f ∈ (u.erase x).weakTuples) :
    f ∈ u.weakTuples ∧ f.1 ≠ x ∧ ∀ p ∈ f.2.2, p.1 ≠ x := by
  obtain ⟨t, numObjs, scs⟩ := f
  simp only [UnboxEnv.erase, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hf
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro p hp e
  have := hf.2.2
  rw [List.any_eq_false] at this
  exact this p hp (by simp [e])

theorem mem_foldl_erase_weakTuple :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × Nat × List (VarId × ScalarTy)},
      f ∈ (xs.foldl UnboxEnv.erase u).weakTuples → f ∈ u.weakTuples ∧
        ∀ x ∈ xs, f.1 ≠ x ∧ ∀ p ∈ f.2.2, p.1 ≠ x
  | [], _, _, hf => ⟨hf, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2⟩ := mem_foldl_erase_weakTuple xs hf
    obtain ⟨h4, h5⟩ := mem_erase_weakTuple h1
    refine ⟨h4, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h5
    · exact h2 y hy

/-- Facts survive erasing `xs` and rebinding variables of `xs`. -/
theorem ufacts_erase_list {u : UnboxEnv} {env env' : VarEnv} {h : Heap} (xs : List VarId)
    (hF : UFacts u env h) (hagree : ∀ y, y ∉ xs → env'.lookup? y = env.lookup? y) :
    UFacts (xs.foldl UnboxEnv.erase u) env' h := by
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_foldl_erase_box xs hf
    exact boxFact_congr (hF.1 f h1) (hagree _ h2) (hagree _ h3)
  · obtain ⟨h1, h2⟩ := mem_foldl_erase_tuple xs hf
    refine tupleFact_congr (hF.2.1 f h1) (hagree _ fun hm => (h2 _ hm).1 rfl)
      (fun x hx => hagree _ fun hm => (h2 _ hm).2.1 hx)
      (fun p hp => hagree _ fun hm => (h2 _ hm).2.2 p hp rfl)
  · obtain ⟨h1, h2⟩ := mem_foldl_erase_held xs hf
    refine heldFact_congr (hF.2.2.1 f h1) (hagree _ fun hm => (h2 _ hm).1 rfl)
      (fun x hx => hagree _ fun hm => (h2 _ hm).2.1 hx)
      (fun p hp => hagree _ fun hm => (h2 _ hm).2.2 p hp rfl)
  · obtain ⟨h1, h2⟩ := mem_foldl_erase_weakTuple xs hf
    exact weakTupleFact_congr (hF.2.2.2 f h1) (hagree _ fun hm => (h2 _ hm).1 rfl)
      (fun p hp => hagree _ fun hm => (h2 _ hm).2 p hp rfl)

theorem ufacts_erase {u : UnboxEnv} {env env' : VarEnv} {h : Heap} (x : VarId)
    (hF : UFacts u env h) (hagree : ∀ y, y ≠ x → env'.lookup? y = env.lookup? y) :
    UFacts (u.erase x) env' h :=
  ufacts_erase_list [x] hF (fun y hy => hagree y (by simpa using hy))

theorem ufacts_bind {u : UnboxEnv} {env : VarEnv} {h : Heap} (x : VarId) (v : Val)
    (hF : UFacts u env h) : UFacts (u.erase x) (env.bind x v) h :=
  ufacts_erase x hF (fun y hy => by rw [lookup_bind]; simp [hy])

theorem ufacts_copied {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) :
    UFacts u.copied env h := by
  unfold UnboxEnv.copied
  split
  · exact ⟨hF.1, fun _ hf => by simp at hf, fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩
  · exact hF

/-- Box facts do not depend on the heap. -/
theorem ufacts_clear {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) (h' : Heap) :
    UFacts u.clearTuples env h' :=
  ⟨hF.1, fun _ hf => by simp [UnboxEnv.clearTuples] at hf,
    fun _ hf => by simp [UnboxEnv.clearTuples] at hf,
    fun _ hf => by simp [UnboxEnv.clearTuples] at hf⟩

/-- A drop turns every tuple fact into its held form and preserves `weakTuples`. -/
theorem ufacts_drop {u : UnboxEnv} {env : VarEnv} {h h' : Heap} (hF : UFacts u env h)
    (hlive : ∀ a, h.isLive a = true → a < h.nextAddr) (hk : Older h h') : UFacts u.drop env h' := by
  refine ⟨hF.1, fun _ hf => by simp [UnboxEnv.drop] at hf, fun f hf => heldFact_heap hk ?_,
    fun f hf => weakTupleFact_heap hk (hF.2.2.2 f (List.mem_of_mem_take (List.mem_filter.mp hf).1))⟩
  rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_filter.mp hf).1) with hf | hf
  · exact heldFact_of_tuple hlive (hF.2.1 f (List.mem_of_mem_take hf))
  · exact hF.2.2.1 f hf

theorem ufacts_heap {u : UnboxEnv} {env : VarEnv} {h h' : Heap} (hF : UFacts u env h)
    (hk : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars) (hold : Older h h') : UFacts u env h' :=
  ⟨hF.1, fun f hf => tupleFact_heap hk (hF.2.1 f hf),
    fun f hf => heldFact_heap hold (hF.2.2.1 f hf),
    fun f hf => weakTupleFact_heap hold (hF.2.2.2 f hf)⟩

theorem lookup_eraseCell_some {h : Heap} {a b : Addr} {o : HeapObj}
    (hl : (h.eraseCell a).lookup? b = some o) : h.lookup? b = some o := by
  by_cases e : a = b
  · subst e; rw [lookup_eraseCell_self] at hl; cases hl
  · rwa [lookup_eraseCell_ne _ e] at hl

theorem heapRcDecList_sub {fuel : Nat}
    (ih : ∀ {h h' : Heap} {v : Val} {n : Nat},
      heapRcDecAux fuel h v n = some h' →
      h'.nextAddr = h.nextAddr ∧
        ∀ a o', h'.lookup? a = some o' →
          ∃ o, h.lookup? a = some o ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars) :
    ∀ {h h' : Heap} (vs : List Val),
      heapRcDecList fuel h vs = some h' →
      h'.nextAddr = h.nextAddr ∧
        ∀ a o', h'.lookup? a = some o' →
          ∃ o, h.lookup? a = some o ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars
  | h, h', [], hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL; subst hL
    exact ⟨rfl, fun a o' ho' => ⟨o', ho', rfl, rfl⟩⟩
  | h, h', v :: vs, hL => by
    simp only [heapRcDecList, Option.bind_eq_bind] at hL
    cases h1 : heapRcDecAux fuel h v 1 with
    | none => simp [h1] at hL
    | some hm =>
      simp only [h1, Option.bind_some] at hL
      obtain ⟨na1, sub1⟩ := ih h1
      obtain ⟨na2, sub2⟩ := heapRcDecList_sub ih vs hL
      refine ⟨na2.trans na1, fun a o' ho' => ?_⟩
      obtain ⟨om, hom, e1, e2⟩ := sub2 a o' ho'
      obtain ⟨o0, ho0, f1, f2⟩ := sub1 a om hom
      exact ⟨o0, ho0, e1.trans f1, e2.trans f2⟩

theorem heapRcDecAux_sub :
    ∀ (fuel : Nat) {h h' : Heap} {v : Val} {n : Nat},
      heapRcDecAux fuel h v n = some h' →
      h'.nextAddr = h.nextAddr ∧
        ∀ a o', h'.lookup? a = some o' →
          ∃ o, h.lookup? a = some o ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars := by
  intro fuel
  induction fuel with
  | zero =>
    intro h h' v n hD
    cases n with
    | zero =>
      cases v <;> (simp only [heapRcDecAux] at hD; split at hD <;> cases hD)
      all_goals exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
    | succ k =>
      cases v with
      | word _ _ | imm _ | unit =>
        simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD
        exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
      | ptr b =>
        simp only [heapRcDecAux, Option.bind_eq_bind] at hD
        cases hb : h.lookup? b with
        | none => simp [hb] at hD
        | some ob =>
          simp only [hb, Option.bind_some] at hD
          by_cases hp : ob.pers = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at hD; subst hD
            exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at hD
          by_cases h1 : ob.rc < k + 1
          · simp [h1] at hD
          · by_cases h2 : k + 1 < ob.rc
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
              subst hD
              refine ⟨rfl, fun a o' ho' => ?_⟩
              by_cases e : b = a
              · subst e
                rw [lookup_writeCell_self _ _ _ (by simp [hp]; omega)] at ho'
                cases ho'
                exact ⟨ob, hb, rfl, rfl⟩
              · rw [lookup_writeCell_ne _ _ e] at ho'
                exact ⟨o', ho', rfl, rfl⟩
            · simp [h1, h2] at hD
  | succ fuel' ih =>
    intro h h' v n hD
    cases n with
    | zero =>
      cases v <;> (simp only [heapRcDecAux] at hD; split at hD <;> cases hD)
      all_goals exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
    | succ k =>
      cases v with
      | word _ _ | imm _ | unit =>
        simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD
        exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
      | ptr b =>
        simp only [heapRcDecAux, Option.bind_eq_bind] at hD
        cases hb : h.lookup? b with
        | none => simp [hb] at hD
        | some ob =>
          simp only [hb, Option.bind_some] at hD
          by_cases hp : ob.pers = true
          · simp only [hp, ↓reduceIte, Option.some.injEq] at hD; subst hD
            exact ⟨rfl, fun _ o' ho' => ⟨o', ho', rfl, rfl⟩⟩
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at hD
          by_cases h1 : ob.rc < k + 1
          · simp [h1] at hD
          · by_cases h2 : k + 1 < ob.rc
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
              subst hD
              refine ⟨rfl, fun a o' ho' => ?_⟩
              by_cases e : b = a
              · subst e
                rw [lookup_writeCell_self _ _ _ (by simp [hp]; omega)] at ho'
                cases ho'
                exact ⟨ob, hb, rfl, rfl⟩
              · rw [lookup_writeCell_ne _ _ e] at ho'
                exact ⟨o', ho', rfl, rfl⟩
            · simp only [h1, h2, ↓reduceIte] at hD
              obtain ⟨hna, hsub⟩ := heapRcDecList_sub (@ih) ob.objs hD
              refine ⟨hna, fun a o' ho' => ?_⟩
              obtain ⟨o0, ho0, e1, e2⟩ := hsub a o' ho'
              exact ⟨o0, lookup_eraseCell_some ho0, e1, e2⟩

/-- `rcDec` clears `localTuples` (which track object fields that might be transitively freed)
    while preserving `boxedScalars`, `heldTuples`, and `weakTuples` (scalar payloads at `< nextAddr`). -/
theorem ufacts_rcDec {u : UnboxEnv} {env : VarEnv} {h h' : Heap} {v : Val} {n : Nat}
    (hD : heapRcDec h v n = some h') (hF : UFacts u env h) :
    UFacts { u with localTuples := [] } env h' := by
  obtain ⟨hna, hsub⟩ := heapRcDecAux_sub h.cells.length hD
  have hold : Older h h' := ⟨Nat.le_of_eq hna.symm, fun a o' _ ho' => hsub a o' ho'⟩
  exact ⟨hF.1, fun _ hf => by simp at hf,
    fun f hf => heldFact_heap hold (hF.2.2.1 f hf),
    fun f hf => weakTupleFact_heap hold (hF.2.2.2 f hf)⟩

/-! ## New facts -/

theorem ufacts_bindBox {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) {dst src : VarId}
    {s : ScalarTy} {a : BitVec 64} (hs : s.bits ≤ 32) (hsrc : env.lookup? src = some (.word s a)) :
    UFacts (u.bindBox dst s src) (env.bind dst (.imm (s.clamp a).toNat)) h := by
  have h1 := ufacts_bind dst (.imm (s.clamp a).toNat) hF
  unfold UnboxEnv.bindBox
  by_cases e : (dst == src) = true
  · simp only [e, ↓reduceIte]; exact h1
  · simp only [e, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun f hf => ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · have hne : src ≠ dst := fun h => e (by simp [h])
      refine ⟨hs, a, ?_, ?_⟩
      · rw [lookup_bind]; simp [hne, hsrc]
      · rw [lookup_bind]; simp
    · exact h1.1 f hf

theorem heapAlloc_keep {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h'))
    (hlive : ∀ a, h.isLive a = true → a < h.nextAddr) :
    ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars := by
  intro a o ho
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    have hlt := hlive a (by simp [Heap.isLive, ho])
    refine ⟨o, ?_, rfl, rfl, rfl⟩
    show (h.writeCell h.nextAddr _).lookup? a = some o
    rw [lookup_writeCell_ne _ _ (Nat.ne_of_gt hlt)]
    exact ho

theorem heapAlloc_older {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) : Older h h' := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    refine ⟨Nat.le_succ _, fun a o' ha ho' => ⟨o', ?_, rfl, rfl⟩⟩
    have ho' : (h.writeCell h.nextAddr _).lookup? a = some o' := ho'
    rwa [lookup_writeCell_ne _ _ (Nat.ne_of_gt ha)] at ho'

theorem valWellFormed_writeCell {h : Heap} {a : Addr} {o : HeapObj} (ho : o.minRc ≤ o.rc) :
    ∀ {w : Val}, valWellFormed h w = true → valWellFormed (h.writeCell a o) w = true
  | .ptr b, hw => by
    simp only [valWellFormed, Heap.isLive] at hw ⊢
    by_cases e : a = b
    · subst e; simp [lookup_writeCell_self _ _ _ ho]
    · rw [lookup_writeCell_ne _ _ e]; exact hw
  | .word _ _, _ => rfl
  | .imm _, _ => rfl
  | .unit, _ => rfl

theorem heapAlloc_cell {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ h'.lookup? h.nextAddr = some { rc := 1, tag := tag, objs := objs, scalars := scs } ∧
      ∀ w ∈ objs, valWellFormed h' w = true := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    refine ⟨rfl, lookup_writeCell_self _ _ _ (HeapObj.minRc_new), fun w hw' => ?_⟩
    simp only [Bool.not_eq_true', List.all_eq_false, not_exists, not_and] at hw
    have := hw w hw'
    exact valWellFormed_writeCell (h := h) (a := h.nextAddr)
      (o := { rc := 1, tag := tag, objs := objs, scalars := scs }) (HeapObj.minRc_new)
      (by simpa using this)

theorem heapAlloc_sub {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    h.nextAddr ≤ h'.nextAddr ∧
      ∀ a o', a < h.nextAddr → h'.lookup? a = some o' →
        ∃ o, h.lookup? a = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    refine ⟨Nat.le_succ _, fun a o' hlt ho' => ?_⟩
    change (h.writeCell h.nextAddr _).lookup? a = some o' at ho'
    rw [lookup_writeCell_ne _ _ (Nat.ne_of_gt hlt)] at ho'
    exact ⟨o', ho', rfl, rfl⟩

theorem heapAlloc_nextAddr_lt {h h' : Heap} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    h.nextAddr < h'.nextAddr := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    exact Nat.lt_succ_self _

theorem mapM_length_aux {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, hm => by simp at hm; subst hm; rfl
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons] at hm
    cases h0 : f x with
    | none => simp [h0] at hm
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [h0, hr] at hm
      | some ys' =>
        simp [h0, hr] at hm; subst hm
        simp [mapM_length_aux hr]

theorem ufacts_bindTuple {u : UnboxEnv} {env : VarEnv} {h h' : Heap} (hF : UFacts u env h)
    {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} (a : Addr) {o : HeapObj} (hlt : a < h'.nextAddr)
    (hkeep : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars)
    (hold : Older h h')
    (hobjs : objs.mapM env.lookup? = some objVals) (hscs : scs.mapM (scRead env) = some scPairs)
    (hcell : h'.lookup? a = some o) (htag : o.tag = tag) (hov : o.objs = objVals)
    (hos : o.scalars = layoutScalars scPairs) (hwf : ∀ w ∈ objVals, valWellFormed h' w = true) :
    UFacts (u.bindTuple dst tag objs scs) (env.bind dst (.ptr a)) h' := by
  have h1 := ufacts_heap (ufacts_bind dst (.ptr a) hF) hkeep hold
  unfold UnboxEnv.bindTuple
  by_cases e : (u.copies == 0 || objs.contains dst || scs.any (·.1 == dst)) = true
  · simp only [e, ↓reduceIte]; exact h1
  · simp only [e, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at e
    have hscs_bind : scs.mapM (scRead (env.bind dst (.ptr a))) = some scPairs := by
      rw [← hscs]
      apply mapM_congr'
      intro p hp
      obtain ⟨x, s⟩ := p
      have hx : x ≠ dst := fun hx => by
        have := e.2; rw [List.any_eq_false] at this; exact this _ hp (by simp [hx])
      simp only [scRead, lookup_bind, hx, ↓reduceIte]
    refine ⟨h1.1, fun f hf => ?_, h1.2.2.1, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · refine ⟨a, o, by rw [lookup_bind]; simp, hcell, htag, ?_, hov ▸ hwf, scPairs, hscs_bind, hos⟩
        rw [mapM_bind_notin' e.1.2, hobjs, hov]
      · exact h1.2.1 f hf
    · rcases List.mem_cons.mp hf with rfl | hf
      · refine ⟨a, scPairs, hlt, by rw [lookup_bind]; simp, hscs_bind, fun o' ho' => ?_⟩
        rw [hcell] at ho'; cases ho'
        exact ⟨hov ▸ (mapM_length_aux hobjs).symm, hos⟩
      · exact h1.2.2.2 f hf

end LeanNative.Proofs.Passes.UnboxSim
