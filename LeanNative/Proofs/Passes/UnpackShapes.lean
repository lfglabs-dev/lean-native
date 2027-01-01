import LeanNative.Proofs.Passes.UnpackState
import LeanNative.Proofs.Par.ParCheck

/-!
# Shapes, parameters and branches of `UnpackLoops` (`LeanNative.Proofs.Passes.UnpackShapes`)

`split` takes an argument apart, `join` puts it together from the parameters of a worker. `Owns` is what both have
in common: the objects of a value and the values of its fields. The rest of the file is about `cases`, about names,
and about the functions of the new module.
-/

namespace LeanNative.Proofs.Passes.UnpackShapes

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Transform.UnpackLoops

/-! ## Results -/

theorem bind_ok {α β : Type} {x : Out α} {f : α → Out β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem lift_ok {α : Type} {o : Option α} {a : α} (h : lift o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

/-! ## Taking values apart -/

mutual
/-- `v` has shape `p`. Its fields are `ws` and its objects are at `as`. -/
def Owns (L : Addr → Option HeapObj) : Pat → Val → List Val → List Addr → Prop
  | .any _, v, ws, as => ws = [v] ∧ as = []
  | .cell tag ps ts, v, ws, as => ∃ a o w1 w2 as', v = .ptr a ∧ L a = some o ∧ o.rc = 1 ∧ o.tag = tag ∧
      ws = w1 ++ w2 ∧ as = a :: as' ∧ OwnsAll L ps o.objs w1 as' ∧
      ∃ scs, Reads ts w2 scs ∧ o.scalars = layoutScalars scs
def OwnsAll (L : Addr → Option HeapObj) : List Pat → List Val → List Val → List Addr → Prop
  | [], vs, ws, as => vs = [] ∧ ws = [] ∧ as = []
  | p :: ps, vs, ws, as => ∃ v vr w1 w2 a1 a2, vs = v :: vr ∧ ws = w1 ++ w2 ∧ as = a1 ++ a2 ∧
      Owns L p v w1 a1 ∧ OwnsAll L ps vr w2 a2
end

/-- The objects at `as` leave the symbolic state. -/
structure Left (W : World) (s s' : Cells) (as : List Addr) : Prop where
  sub : ∀ c o, s'.get c = some o → s.get c = some o
  nodup : as.Nodup
  own : ∀ a ∈ as, ∃ c rc tag os ss, s.get c = some (.virt rc tag os ss) ∧ s'.get c = none ∧ W.α c = a
  cover : ∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → s'.get c = some (.virt rc tag os ss) ∨ W.α c ∈ as

section
variable {n₀ : Nat} {W : World} {G : Addr → Bool} {hR hO : Heap}

theorem Left.refl (s : Cells) : Left W s s [] :=
  ⟨fun _ _ h => h, List.nodup_nil, fun _ h => by (cases h), fun _ _ _ _ _ h => .inl h⟩

/-- The state without the objects at `as`. -/
theorem St.also {E as : List Addr} {s s' : Cells} (H : St n₀ E W G s hR hO) (L : Left W s s' as) :
    St n₀ (as ++ E) W G s' hR hO where
  rel := H.rel
  lt c o h := H.lt c o (L.sub _ _ h)
  virt c rc tag os ss h := H.virt c rc tag os ss (L.sub _ _ h)
  real c y h := H.real c y (L.sub _ _ h)
  inj c c' _ _ _ _ _ _ _ _ h h' := H.inj c c' _ _ _ _ _ _ _ _ (L.sub _ _ h) (L.sub _ _ h')
  taken a h := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c, _, _, _, _, h1, _, h3⟩ := L.own a h
      exact h3 ▸ (H.virt _ _ _ _ _ h1).1
    · exact H.taken a h
  apart c _ _ _ _ h hm := by
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c', _, _, _, _, h1, h2, h3⟩ := L.own _ hm
      have := H.inj c' c _ _ _ _ _ _ _ _ h1 (L.sub _ _ h) h3
      subst this; rw [h2] at h; cases h
    · exact H.apart c _ _ _ _ (L.sub _ _ h) hm
  tight a o hg hl := by
    rcases H.tight a o hg hl with ⟨c, _, _, _, _, h, e⟩ | h
    · rcases L.cover _ _ _ _ _ h with h | h
      · exact .inl ⟨c, _, _, _, _, h, e⟩
      · exact .inr (List.mem_append_left _ (e ▸ h))
    · exact .inr (List.mem_append_right _ h)

theorem St.perm {E E' : List Addr} {s : Cells} (H : St n₀ E W G s hR hO) (h : ∀ a, a ∈ E ↔ a ∈ E') :
    St n₀ E' W G s hR hO where
  rel := H.rel
  lt := H.lt
  virt := H.virt
  real := H.real
  inj := H.inj
  taken a x := H.taken a ((h a).mpr x)
  apart c _ _ _ _ x y := H.apart c _ _ _ _ x ((h _).mpr y)
  tight a o hg hl := (H.tight a o hg hl).imp_right (h a).mp

theorem Left.trans {E : List Addr} {s s1 s2 : Cells} {a1 a2 : List Addr} (H : St n₀ E W G s hR hO) (x : Left W s s1 a1)
    (y : Left W s1 s2 a2) : Left W s s2 (a1 ++ a2) where
  sub c o h := x.sub c o (y.sub c o h)
  nodup := by
    refine List.nodup_append.mpr ⟨x.nodup, y.nodup, fun a ha b hb e => ?_⟩
    obtain ⟨c, _, _, _, _, h1, h2, h3⟩ := x.own a ha
    obtain ⟨c', _, _, _, _, h1', _, h3'⟩ := y.own b hb
    have := H.inj c c' _ _ _ _ _ _ _ _ h1 (x.sub _ _ h1') (h3.trans (e.trans h3'.symm))
    subst this
    rw [h2] at h1'; cases h1'
  own a h := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c, rc, tag, os, ss, h1, h2, h3⟩ := x.own a h
      refine ⟨c, rc, tag, os, ss, h1, ?_, h3⟩
      cases e : s2.get c with
      | none => rfl
      | some o => rw [y.sub _ _ e] at h2; cases h2
    · obtain ⟨c, rc, tag, os, ss, h1, h2, h3⟩ := y.own a h
      exact ⟨c, rc, tag, os, ss, x.sub _ _ h1, h2, h3⟩
  cover c _ _ _ _ h := by
    rcases x.cover _ _ _ _ _ h with h | h
    · exact (y.cover _ _ _ _ _ h).imp_right (List.mem_append_right _)
    · exact .inr (List.mem_append_left _ h)

mutual
theorem split_ok : ∀ (p : Pat) {E : List Addr} {s s' : Cells} {sv : SV} {v : Val} {svs : List SV}, St n₀ E W G s hR hO →
    split p s sv = some (svs, s') → SVRel W sv v →
    ∃ ws as, Owns hR.lookup? p v ws as ∧ SVsRel W svs ws ∧ Left W s s' as
  | .any _, _, s, s', sv, v, svs, H, h, hv => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[v], [], by simp [Owns], ⟨hv, trivial⟩, .refl _⟩
  | .cell tag ps ts, _, s, s', .var x, v, svs, H, h, hv => by simp [split] at h
  | .cell tag ps ts, _, s, s', .lit x, v, svs, H, h, hv => by simp [split] at h
  | .cell tag ps ts, _, s, s', .cell c, v, svs, H, h, hv => by
    simp only [split] at h
    split at h
    · rename_i rc t os ss hg
      split at h
      case isFalse => cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨a, s1, h1, rfl, rfl⟩ := h
      obtain ⟨_, rfl⟩ := hv
      obtain ⟨-, o, hl, hrc, htag, hos, hss, -⟩ := H.virt _ _ _ _ _ hg
      have L1 : Left W s (s.del c) [W.α c] := ⟨fun _ _ e => (get_of_del e).2, by simp, fun a ha => by
        rw [List.mem_singleton] at ha
        exact ⟨c, _, _, _, _, hg, by rw [get_del, ite_eq_left rfl], ha.symm⟩, fun c' _ _ _ _ e => by
        by_cases x : c' = c
        · exact .inr (by rw [x]; exact List.mem_singleton_self _)
        · exact .inl (by rw [get_del, ite_eq_right x]; exact e)⟩
      obtain ⟨w1, as', q1, q2, q3⟩ := splitAll_ok ps (St.also H L1) h1 hos
      obtain ⟨scs, hss, hsc⟩ := hss
      obtain ⟨w2, r1, r2⟩ := scs_split hss
      exact ⟨w1 ++ w2, _ :: as', ⟨_, o, w1, w2, as', rfl, hl, hrc, htag, rfl, rfl, q1, scs, r2, hsc⟩, q2.append r1,
        L1.trans H q3⟩
    · cases h
theorem splitAll_ok : ∀ (ps : List Pat) {E : List Addr} {s s' : Cells} {svs : List SV} {vs : List Val}
    {out : List SV}, St n₀ E W G s hR hO → splitAll ps s svs = some (out, s') → SVsRel W svs vs →
    ∃ ws as, OwnsAll hR.lookup? ps vs ws as ∧ SVsRel W out ws ∧ Left W s s' as
  | [], _, s, s', [], [], out, H, h, _ => by
    simp only [splitAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], ⟨rfl, rfl, rfl⟩, trivial, .refl _⟩
  | p :: ps, _, s, s', sv :: svs, v :: vs, out, H, h, ⟨hv, hvs⟩ => by
    simp only [splitAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨a, s1, h1, b, s2, h2, rfl, rfl⟩ := h
    obtain ⟨w1, a1, p1, p2, p3⟩ := split_ok p H h1 hv
    obtain ⟨w2, a2, q1, q2, q3⟩ := splitAll_ok ps (St.also H p3) h2 hvs
    exact ⟨w1 ++ w2, a1 ++ a2, ⟨v, vs, w1, w2, a1, a2, rfl, rfl, rfl, p1, q1⟩, p2.append q2, p3.trans H q3⟩
  | [], _, _, _, [], _ :: _, _, _, _, h => h.elim
  | [], _, _, _, _ :: _, _, _, _, h, _ => by simp [splitAll] at h
  | _ :: _, _, _, _, [], _, _, _, h, _ => by simp [splitAll] at h
  | _ :: _, _, _, _, _ :: _, [], _, _, _, h => h.elim
end

/-! ## Putting values together -/

/-- The parameters `ps` are bound to values that stand for `ws`. -/
abbrev Bound (W : World) (ps : List Param) (ws : List Val) : Prop :=
  All2 (fun p v => ∃ w, W.env.lookup? p.id = some w ∧ ValRel W.ρ v w) ps ws

structure Joined (n₀ : Nat) (E : List Addr) (W : World) (G : Addr → Bool) (hR hO : Heap) (s' : Cells) (n' : Nat)
    (W' : World) : Prop where
  le : W.Le W'
  n : W'.n = n'
  env : W'.env = W.env
  jo : W'.jo = W.jo
  rho : W'.ρ = W.ρ
  st : St n₀ E W' G s' hR hO

theorem joinScs {n0 : Nat} : ∀ (ts : List ScalarTy) (n : Nat) {w2 wr : List Val} {scs : List (ScalarTy × BitVec 64)}
    {pr : List Param}, Reads ts w2 scs → n0 + n + ts.length ≤ W.n →
    Bound W ((ts.mapIdx fun i t => ({ id := n0 + n + i, ty := .scalar t } : Param)) ++ pr) (w2 ++ wr) →
    FieldsRel W (ts.mapIdx fun i t => (t, SV.var (n0 + n + i))) scs ∧ Bound W pr wr
  | [], _, [], _, [], _, _, _, hb => ⟨trivial, hb⟩
  | t :: ts, n, w :: w2, wr, q :: scs, pr, ⟨h1, h2⟩, hn, hb => by
    simp only [List.length_cons] at hn
    simp only [List.mapIdx_cons, List.cons_append] at hb ⊢
    obtain ⟨⟨w', e1, e2⟩, hb⟩ := hb
    have e : ∀ i, n0 + n + (i + 1) = n0 + (n + 1) + i := fun i => by omega
    simp only [e] at hb ⊢
    obtain ⟨r1, r2⟩ := joinScs ts (n + 1) h2 (by omega) hb
    exact ⟨⟨⟨w, ⟨by show n0 + n + 0 < W.n; omega, w', e1, e2⟩, h1⟩, r1⟩, r2⟩
  | [], _, _ :: _, _, _, _, h, _, _ => by cases h
  | [], _, [], _, _ :: _, _, h, _, _ => h.elim
  | _ :: _, _, [], _, _, _, h, _, _ => by cases h
  | _ :: _, _, _ :: _, _, [], _, h, _, _ => h.elim

mutual
theorem join_ok : ∀ (p : Pat) {E : List Addr} {W : World} {s s' : Cells} {v : Val} {ws wr : List Val} {as : List Addr}
    {sv : SV} {ps pr : List Param} {n' : Nat}, St n₀ (as ++ E) W G s hR hO → join p W.n s = (sv, ps, n', s') →
    Owns hR.lookup? p v ws as → (as ++ E).Nodup → Bound W (ps ++ pr) (ws ++ wr) →
    ∃ W', Joined n₀ E W G hR hO s' n' W' ∧ SVRel W' sv v ∧ Bound W pr wr
  | .any ty, E, W, s, s', v, ws, wr, as, sv, ps, pr, n', H, h, hO', _, hb => by
    simp only [join, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hO'
    obtain ⟨⟨w, h1, h2⟩, hb⟩ := hb
    exact ⟨W.skip (W.n + 1), ⟨W.le_skip (Nat.le_succ _), rfl, rfl, rfl, rfl, H.skip (Nat.le_succ _)⟩,
      ⟨Nat.lt_succ_self _, w, h1, h2⟩, hb⟩
  | .cell tag qs ts, E, W, s, s', v, ws, wr, as, sv, ps, pr, n', H, h, hO', hnd, hb => by
    obtain ⟨a, o, w1, w2, as', rfl, hl, hrc, htag, rfl, rfl, hq, scs, hr, hsc⟩ := hO'
    simp only [join] at h
    generalize hj : joinAll qs W.n s = r at h
    obtain ⟨os, a1, n1, s1⟩ := r
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hna : a ∉ E := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ h)
    rw [List.append_assoc, List.append_assoc] at hb
    obtain ⟨W1, J, hos, hb1⟩ := joinAll_ok qs (E := a :: E) (St.perm H fun x => by simp [or_left_comm]) hj hq
      (List.perm_middle.nodup_iff.mpr hnd) hb
    obtain rfl := J.n
    let W2 := W1.skip (W1.n + ts.length)
    have le2 : W1.Le W2 := W1.le_skip (Nat.le_add_right _ _)
    have hb2 : Bound W2 _ _ := All2.mono (fun p v ⟨w, e1, e2⟩ => ⟨w, by
      show W1.env.lookup? _ = _; rw [J.env]; exact e1, by show ValRel W1.ρ _ _; rw [J.rho]; exact e2⟩) hb1
    obtain ⟨hss, hb3⟩ := joinScs (W := W2) (n0 := W1.n) ts 0 (pr := pr) hr (Nat.le_refl _) hb2
    have H2 : St n₀ (a :: E) W2 G s1 hR hO := J.st.skip (Nat.le_add_right _ _)
    have H3 := H2.add hna (Heap.lookup?_one hl hrc) hl (svsRel_mono le2 hos) ⟨scs, hss, hsc⟩
    rw [hrc, htag] at H3
    have hα : (W2.cell a).α W2.n = a := by simp [World.cell]
    refine ⟨W2.cell a, ⟨(J.le.trans le2).trans (W2.le_cell a), rfl, J.env, J.jo, J.rho, H3⟩,
      ⟨Nat.lt_succ_self _, by rw [show W1.n + ts.length = W2.n from rfl, hα]⟩, ?_⟩
    exact All2.mono (fun p v ⟨w, e1, e2⟩ => ⟨w, by rw [← J.env]; exact e1, by rw [← J.rho]; exact e2⟩) hb3
theorem joinAll_ok : ∀ (qs : List Pat) {E : List Addr} {W : World} {s s' : Cells} {vs ws wr : List Val}
    {as : List Addr} {svs : List SV} {ps pr : List Param} {n' : Nat}, St n₀ (as ++ E) W G s hR hO →
    joinAll qs W.n s = (svs, ps, n', s') → OwnsAll hR.lookup? qs vs ws as → (as ++ E).Nodup →
    Bound W (ps ++ pr) (ws ++ wr) →
    ∃ W', Joined n₀ E W G hR hO s' n' W' ∧ SVsRel W' svs vs ∧ Bound W pr wr
  | [], E, W, s, s', vs, ws, wr, as, svs, ps, pr, n', H, h, hO', _, hb => by
    simp only [joinAll, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := hO'
    exact ⟨W, ⟨.refl _, rfl, rfl, rfl, rfl, H⟩, trivial, hb⟩
  | q :: qs, E, W, s, s', vs, ws, wr, as, svs, ps, pr, n', H, h, hO', hnd, hb => by
    obtain ⟨v, vr, w1, w2, a1, a2, rfl, rfl, rfl, o1, o2⟩ := hO'
    simp only [joinAll] at h
    generalize hj : join q W.n s = r at h
    obtain ⟨sv, p1, n1, s1⟩ := r
    dsimp only at h
    generalize hj2 : joinAll qs n1 s1 = r2 at h
    obtain ⟨svr, p2, n2, s2⟩ := r2
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [List.append_assoc] at hnd H
    rw [List.append_assoc, List.append_assoc] at hb
    obtain ⟨W1, J, hv, hb1⟩ := join_ok q H hj o1 hnd hb
    obtain rfl := J.n
    have up : ∀ {p w}, Bound W p w → Bound W1 p w := All2.mono (fun p v ⟨w, e1, e2⟩ => ⟨w, by
      rw [J.env]; exact e1, by rw [J.rho]; exact e2⟩)
    have down : ∀ {p w}, Bound W1 p w → Bound W p w := All2.mono (fun p v ⟨w, e1, e2⟩ => ⟨w, by
      rw [← J.env]; exact e1, by rw [← J.rho]; exact e2⟩)
    obtain ⟨W2, K, hvs, hb2⟩ := joinAll_ok qs J.st hj2 o2 (List.nodup_append.mp hnd).2.1 (up hb1)
    exact ⟨W2, ⟨J.le.trans K.le, K.n, K.env.trans J.env, K.jo.trans J.jo, K.rho.trans J.rho, K.st⟩,
      ⟨svRel_mono K.le hv, hvs⟩, down hb2⟩
end

/-- The names of new parameters are new, and different. -/
def Fresh (n n' : Nat) (ps : List Param) : Prop :=
  n ≤ n' ∧ (ps.map (·.id)).Nodup ∧ ∀ p ∈ ps, n ≤ p.id ∧ p.id < n'

theorem Fresh.append {a b c : Nat} {ps qs : List Param} (x : Fresh a b ps) (y : Fresh b c qs) :
    Fresh a c (ps ++ qs) := by
  refine ⟨Nat.le_trans x.1 y.1, ?_, fun p hp => ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨x.2.1, y.2.1, fun i hi j hj e => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
    exact absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le (x.2.2 p hp).2 (y.2.2 q hq).1))
  · rcases List.mem_append.mp hp with h | h
    · exact ⟨(x.2.2 p h).1, Nat.lt_of_lt_of_le (x.2.2 p h).2 y.1⟩
    · exact ⟨Nat.le_trans x.1 (y.2.2 p h).1, (y.2.2 p h).2⟩

theorem Fresh.mapIdx {α : Type} (f : Nat → α → Param) (n : Nat) (l : List α) (hf : ∀ i a, (f i a).id = n + i) :
    Fresh n (n + l.length) (l.mapIdx f) := by
  refine ⟨Nat.le_add_right _ _, ?_, fun p hp => ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_mapIdx, hf, ne_eq]
    exact fun e => absurd (Nat.add_left_cancel e) (Nat.ne_of_lt hij)
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
    rw [hf]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

mutual
theorem join_fresh : ∀ (p : Pat) (n : Nat) (s : Cells), Fresh n (join p n s).2.2.1 (join p n s).2.1
  | .any ty, n, s => ⟨Nat.le_succ _, by simp [join], fun p hp => by
      simp only [join, List.mem_singleton] at hp; subst hp; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | .cell tag qs ts, n, s => by
    have h := joinAll_fresh qs n s
    simp only [join]
    generalize joinAll qs n s = r at h
    obtain ⟨os, a1, n1, s1⟩ := r
    have h2 := Fresh.mapIdx (fun i t => ({ id := n1 + i, ty := .scalar t } : Param)) n1 ts fun _ _ => rfl
    exact h.append ⟨Nat.le_succ_of_le h2.1, h2.2.1, fun p hp => ⟨(h2.2.2 p hp).1, Nat.lt_succ_of_lt (h2.2.2 p hp).2⟩⟩
theorem joinAll_fresh : ∀ (ps : List Pat) (n : Nat) (s : Cells),
    Fresh n (joinAll ps n s).2.2.1 (joinAll ps n s).2.1
  | [], n, s => ⟨Nat.le_refl _, by simp [joinAll], fun p hp => by simp [joinAll] at hp⟩
  | p :: ps, n, s => by
    have h := join_fresh p n s
    simp only [joinAll]
    generalize join p n s = r at h
    obtain ⟨os, a1, n1, s1⟩ := r
    exact h.append (joinAll_fresh ps n1 s1)
end

/-! ## Parameters -/

theorem bindAll_ok : ∀ {ps : List Param} {svs : List SV} {vs : List Val} {e e' : SEnv} {envR envR' : VarEnv},
    bindAll ps svs e = some e' → SVsRel W svs vs → EnvOK W e envR → bindParamList ps vs envR = some envR' →
    EnvOK W e' envR'
  | [], [], [], _, _, _, _, h, _, he, hb => by
    simp only [bindAll, Option.some.injEq] at h
    simp only [bindParamList, Option.some.injEq] at hb
    exact h ▸ hb ▸ he
  | _ :: ps, _ :: svs, _ :: vs, _, _, _, _, h, ⟨hv, hvs⟩, he, hb =>
    bindAll_ok (ps := ps) (svs := svs) (vs := vs) h hvs (envOK_set he _ hv) hb
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by simp [bindAll] at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp [bindAll] at h
  | [], [], _ :: _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _, _ => h.elim

theorem bindParams_exists : ∀ {ps : List Param} {vs : List Val} {env : VarEnv}, ps.length = vs.length →
    ∃ env', bindParamList ps vs env = some env'
  | [], [], env, _ => ⟨env, rfl⟩
  | _ :: ps, _ :: vs, _, h => bindParams_exists (ps := ps) (vs := vs) (Nat.succ.inj h)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem bindParams_length : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
    bindParamList ps vs env = some env' → ps.length = vs.length
  | [], [], _, _, _ => rfl
  | _ :: ps, _ :: vs, _, _, h => congrArg Nat.succ (bindParams_length (ps := ps) (vs := vs) h)
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem bindParams_lookup : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
    bindParamList ps vs env = some env' → (ps.map (·.id)).Nodup →
    (∀ z, z ∉ ps.map (·.id) → env'.lookup? z = env.lookup? z) ∧
      All2 (fun p v => env'.lookup? p.id = some v) ps vs
  | [], [], _, _, h, _ => by cases h; exact ⟨fun _ _ => rfl, trivial⟩
  | p :: ps, v :: vs, env, env', h, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2⟩ := bindParams_lookup (ps := ps) h hn.2
    refine ⟨fun z hz => ?_, (h1 _ hn.1).trans (by rw [lookup_bind, ite_eq_left rfl]), h2⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [h1 z hz.2, lookup_bind, ite_eq_right hz.1]
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h

theorem bound_of {ps : List Param} {vs ws : List Val} {env : VarEnv} {ρ : AMap} :
    All2 (fun (p : Param) w => env.lookup? p.id = some w) ps ws → ValsRel ρ vs ws →
    All2 (fun (p : Param) v => ∃ w, env.lookup? p.id = some w ∧ ValRel ρ v w) ps vs := by
  induction ps generalizing vs ws with
  | nil => cases vs <;> cases ws <;> intro h h' <;> first | trivial | exact h.elim | exact h'.elim
  | cons p ps ih =>
    cases vs <;> cases ws <;> intro h h' <;>
      first | exact h.elim | exact h'.elim | exact ⟨⟨_, h.1, h'.1⟩, ih h.2 h'.2⟩

/-! ## Branches -/

theorem matchCases_heap {v : Val} {h h' : Heap} {env : VarEnv} (hl : ∀ a, v = .ptr a → h'.lookup? a = h.lookup? a)
    (d : Option Code) : ∀ alts, matchCases v h' env alts d = matchCases v h env alts d
  | [] => rfl
  | .litAlt l b :: r => by simp only [matchCases, matchCases_heap hl d r]
  | .ctorAlt t os ss b :: r => by
    cases v with
    | ptr a => simp only [matchCases, hl a rfl, matchCases_heap hl d r]
    | word _ _ => rfl
    | imm _ => simp only [matchCases, matchCases_heap hl d r]
    | unit => rfl

theorem matchCases_const {v : Val} (hv : ∀ a, v ≠ .ptr a) {h : Heap} {env e : VarEnv} {b : Code} {d : Option Code}
    (h' : Heap) (env' : VarEnv) : ∀ {alts}, matchCases v h env alts d = some (e, b) →
      e = env ∧ matchCases v h' env' alts d = some (env', b)
  | [], hm => by
    cases d with
    | none => cases hm
    | some d => cases hm; exact ⟨rfl, rfl⟩
  | .litAlt l b' :: r, hm => by
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hc; cases hm; rw [ite_eq_left hc]; exact ⟨rfl, rfl⟩
    · rename_i hc; rw [ite_eq_right hc]; exact matchCases_const hv h' env' hm
  | .ctorAlt t os ss b' :: r, hm => by
    cases v with
    | ptr a => exact absurd rfl (hv a)
    | word _ _ => cases hm
    | unit => cases hm
    | imm k =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hc; cases hm; rw [ite_eq_left hc]; exact ⟨rfl, rfl⟩
      · rename_i hc; rw [ite_eq_right hc]; exact matchCases_const hv h' env' hm

theorem evalLit_beq_ptr (l : Lit) (a : Addr) : (evalLit l == Val.ptr a) = false := by cases l <;> rfl

theorem pick_ok {a : Addr} {h : Heap} {env e : VarEnv} {o : HeapObj} (hl : h.lookup? a = some o) {d : Option Code}
    {b b' : Code} : ∀ {alts}, pick o.tag alts d = some b → matchCases (.ptr a) h env alts d = some (e, b') →
      e = env ∧ b' = b
  | [], hp, hm => by simp only [pick] at hp; subst hp; cases hm; exact ⟨rfl, rfl⟩
  | .litAlt l _ :: r, hp, hm => by
    simp only [matchCases, evalLit_beq_ptr, Bool.false_eq_true, ↓reduceIte] at hm
    exact pick_ok hl (alts := r) hp hm
  | .ctorAlt t os ss _ :: r, hp, hm => by
    simp only [matchCases, hl] at hm
    simp only [pick] at hp
    by_cases ht : t = o.tag
    · subst ht
      simp only [beq_self_eq_true, ↓reduceIte] at hp hm
      split at hp
      · rename_i hc
        rw [ite_eq_left hc] at hm
        cases hp; cases hm; exact ⟨rfl, rfl⟩
      · cases hp
    · have h1 : (t == o.tag) = false := by simp [ht]
      have h2 : (o.tag == t) = false := by simp [Ne.symm ht]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hp hm
      exact pick_ok hl (alts := r) hp hm
end

/-! ## Calls -/

/-- `c` calls none of `ws`. -/
def Clean (ws : List String) (c : Code) : Prop := ∀ w ∈ ws, w ∉ c.callees

theorem Clean.sub {ws : List String} {c c' : Code} (h : Clean ws c) (hs : ∀ w ∈ c'.callees, w ∈ c.callees) :
    Clean ws c' := fun w hw hm => h w hw (hs w hm)

theorem callees_alt : ∀ {alts : List (Alt Code)} {a : Alt Code}, a ∈ alts → ∀ w ∈ (altBody a).callees,
    w ∈ Code.calleesAltList alts
  | b :: r, a, hm, w, hw => by
    simp only [Code.calleesAltList, List.mem_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · left; cases a <;> exact hw
    · exact .inr (callees_alt hm w hw)

/-! ## The new module -/

theorem mapM_get {α β : Type} {f : α → Out β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    All2 (fun a b => f a = .ok b) l l'
  | [], l', h => by simp [pure, Except.pure] at h; subst h; trivial
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    obtain ⟨bs, h2, h⟩ := bind_ok h
    cases h
    exact ⟨h1, mapM_get h2⟩

theorem find_name {α : Type} {f : α → Out Decl} {g : α → String} : ∀ {l : List α} {l' : List Decl},
    All2 (fun a d => f a = .ok d) l l' → (∀ a d, f a = .ok d → d.name = g a) → (l.map g).Nodup → ∀ a ∈ l,
    ∃ d, f a = .ok d ∧ l'.find? (·.name == g a) = some d
  | b :: l, d :: l', ⟨h1, h2⟩, hg, hn, a, ha => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨d, h1, by simp [hg _ _ h1]⟩
    · obtain ⟨d', e1, e2⟩ := find_name h2 hg hn.2 a ha
      refine ⟨d', e1, ?_⟩
      have : (d.name == g a) = false := by
        rw [hg _ _ h1, beq_eq_false_iff_ne]
        intro e; exact hn.1 (e ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [List.find?_cons, this]; exact e2
  | [], [], _, _, _, _, h => by cases h
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

theorem newDecl_name (P : Plan) (m : Module) (d : Decl) : (newDecl P m d).name = d.name := by
  unfold newDecl; split
  · split <;> rfl
  · rfl

theorem newDecl_params (P : Plan) (m : Module) (d : Decl) : (newDecl P m d).params = d.params := by
  unfold newDecl; split
  · split <;> rfl
  · rfl

theorem workerDecl_name {P : Plan} {m : Module} {w : Worker} {d : Decl} (h : workerDecl P m w = .ok d) :
    d.name = w.name := by
  unfold workerDecl at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h; rfl

/-- What `build` has checked. -/
structure Built (P : Plan) (m m' : Module) : Prop where
  old : ∀ fn d, m.decls.find? (·.name == fn) = some d → m'.decls.find? (·.name == fn) = some (newDecl P m d)
  no : ∀ fn, m.decls.find? (·.name == fn) = none → fn ∉ P.workers.map (·.name) →
    m'.decls.find? (·.name == fn) = none
  worker : ∀ w ∈ P.workers, ∃ d, workerDecl P m w = .ok d ∧ m'.decls.find? (·.name == w.name) = some d
  clean : ∀ d ∈ m.decls, Clean (P.workers.map (·.name)) d.body
  free : ∀ fn ∈ reserved, m'.decls.find? (·.name == fn) = none

theorem find_map_name {f : Decl → Decl} (hf : ∀ d, (f d).name = d.name) (fn : String) : ∀ l : List Decl,
    (l.map f).find? (·.name == fn) = (l.find? (·.name == fn)).map f
  | [] => rfl
  | d :: l => by
    simp only [List.map_cons, List.find?_cons, hf]
    split
    · rfl
    · exact find_map_name hf fn l

theorem build_ok {P : Plan} {m m' : Module} (h : build P m = some m') : Built P m m' := by
  unfold build at h
  split at h
  · cases h
  rename_i hfree
  split at h
  · cases h
  rename_i hnd
  split at h
  · cases h
  rename_i hset
  simp only [Bool.not_eq_false, Decidable.not_not,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hfree hnd hset
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hws, h⟩ := h
  cases h
  have hws : P.workers.mapM (workerDecl P m) = .ok ws := by
    cases e : P.workers.mapM (workerDecl P m) with
    | error _ => rw [e] at hws; cases hws
    | ok _ => rw [e] at hws; cases hws; rfl
  have hall := mapM_get hws
  have hfr : ∀ w ∈ P.workers, ∀ d ∈ m.decls, d.name ≠ w.name ∧ w.name ∉ d.body.callees := by
    intro w hw d hd
    have hf := List.all_eq_true.mp hfree w hw
    simp only [free, Bool.and_eq_true] at hf
    simpa using List.all_eq_true.mp hf.1.1.1.1 d hd
  have hwn : ∀ {fn}, (∀ w ∈ P.workers, w.name ≠ fn) → ws.find? (·.name == fn) = none := by
    intro fn hfn
    rw [List.find?_eq_none]
    intro d hd hc
    have : ∀ {l : List Worker} {l' : List Decl}, All2 (fun a b => workerDecl P m a = .ok b) l l' → d ∈ l' →
        ∃ w ∈ l, d.name = w.name := by
      intro l
      induction l with
      | nil => intro l' h hd; cases l' with
        | nil => cases hd
        | cons _ _ => exact h.elim
      | cons w l ih => intro l' h hd; cases l' with
        | nil => exact h.elim
        | cons d' l' =>
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨w, List.mem_cons_self, workerDecl_name h.1⟩
          · obtain ⟨w', a, b⟩ := ih h.2 hd; exact ⟨w', List.mem_cons_of_mem _ a, b⟩
    obtain ⟨w, hw, e⟩ := this hall hd
    exact hfn w hw (e.symm.trans (beq_iff_eq.mp hc))
  refine ⟨fun fn d hd => ?_, fun fn hn hfn => ?_, fun w hw => ?_, fun d hd w hw => ?_, fun fn hfn => ?_⟩
  · simp only [List.find?_append, find_map_name (newDecl_name P m), hd, Option.map_some, Option.some_or]
  · simp only [List.find?_append, find_map_name (newDecl_name P m), hn, Option.map_none, Option.none_or]
    exact hwn fun w hw e => hfn (e ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)
  · obtain ⟨d, h1, h2⟩ := find_name hall (fun _ _ => workerDecl_name) hnd w hw
    refine ⟨d, h1, ?_⟩
    have : m.decls.find? (·.name == w.name) = none := by
      rw [List.find?_eq_none]; intro d hd hc; exact (hfr w hw d hd).1 (beq_iff_eq.mp hc)
    simp only [List.find?_append, find_map_name (newDecl_name P m), this, Option.map_none, Option.none_or, h2]
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact (hfr w' hw' d hd).2
  · have no : ∀ x ∈ m.decls.map (·.name) ++ P.workers.map (·.name), x ≠ fn := by
      rintro x hx rfl
      have := List.all_eq_true.mp hset x hx
      simp [hfn] at this
    have : m.decls.find? (·.name == fn) = none := by
      rw [List.find?_eq_none]
      intro d hd hc
      exact no _ (List.mem_append_left _ (List.mem_map_of_mem hd)) (beq_iff_eq.mp hc)
    simp only [List.find?_append, find_map_name (newDecl_name P m), this, Option.map_none, Option.none_or]
    exact hwn fun w hw => no _ (List.mem_append_right _ (List.mem_map_of_mem hw))

theorem foldl_max_ge : ∀ (ps : List Param) (n : Nat), n ≤ ps.foldl (fun acc p => max acc p.id) n ∧
    ∀ p ∈ ps, p.id ≤ ps.foldl (fun acc p => max acc p.id) n
  | [], n => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | p :: ps, n => by
    obtain ⟨h1, h2⟩ := foldl_max_ge ps (max n p.id)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 q hq

theorem param_le_maxVar {d : Decl} {p : Param} (h : p ∈ d.params) : p.id ≤ d.maxVar :=
  Nat.le_trans ((foldl_max_ge d.params 0).2 p h) (Nat.le_max_left _ _)

end LeanNative.Proofs.Passes.UnpackShapes
