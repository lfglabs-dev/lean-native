import LeanNative.Roadmap.Loop.Mach.OptValue

/-!
# `optimize` is correct

`optimize_runs`: a run of `c` gives a run of `optimize W more level c` with the same result and the same memory. It holds for
every level and every program, for vectors of any width.
-/

namespace LeanNative.Loop.Mach

variable {rd wr : BitVec 64 → Prop} {W n n' : Nat} {e e' e'' e1 : Env W} {s t u u' u'' u1 : MSt W VR} {xs vs : List VR}

/-! ## Values before a loop -/

theorem Adv.retab {is : List VInstr} (h : Adv rd wr e e' is u u') (hn : e''.n = e'.n) (h1 : e''.fx = e'.fx) (h2 : e''.fv = e'.fv) :
    Adv rd wr e e'' is u u' := ⟨h.run, h.m, h.ext, hn ▸ h.n, h.good.up (hn ▸ Nat.le_refl _) h1 h2⟩

theorem lookup_map {α β : Type} (f : α → β) (r : VR) : ∀ l : List (VR × α),
    (l.map fun p => (p.1, f p.2)).lookup r = (l.lookup r).map f
  | [] => rfl
  | (d, a) :: l => by
    rw [List.map_cons, lookup_cons', lookup_cons', lookup_map f r l]
    split <;> rfl

theorem lookup_self {β : Type} (f : VR → β) (r : VR) : ∀ l : List VR,
    (l.map fun d => (d, f d)).lookup r = none ∨ (l.map fun d => (d, f d)).lookup r = some (f r)
  | [] => .inl rfl
  | d :: l => by
    rw [List.map_cons, lookup_cons']
    split
    · next h => exact .inr (by rw [h])
    · exact lookup_self f r l

theorem Tab.forget (h : Tab e) (a : List VR × List VR) : Tab (e.forget a) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Env.forget, Env.reg, List.lookup_append]
    rcases lookup_self Opd.reg r a.1 with h1 | h1 <;> rw [h1]
    · exact h.x r hr
    · simpa [Opd.uses] using old_below hr
  · simp only [Env.forget, Env.vec, List.lookup_append]
    rcases lookup_self id r a.2 with h1 | h1 <;> simp only [id] at h1 <;> rw [h1]
    · exact h.v r hr
    · exact old_below hr

theorem scan_set {d : VR} {r : Rhs VR} (hp : r.pure = true) (e : Env W) :
    scan xs vs (.ins (.set d r)) e =
      let H := constants e (constR (e.simp (e.rhs r)))
      if apart xs vs (e.rhs r).uses then
        let J := numX H.2 (H.2.poolR (H.2.simp (e.rhs r)))
        (H.1 ++ J.1, { J.2.2 with x := (d, J.2.1) :: J.2.2.x })
      else (H.1, H.2.forget ([d], [])) := by
  cases r <;> first | rfl | cases hp

theorem scan_vset {d : VR} {r : VRhs VR} (hp : r.pure = true) (e : Env W) :
    scan xs vs (.ins (.vset d r)) e =
      if apart xs vs (e.vrhs r).uses then ((optV e r).1, { (optV e r).2.2 with v := (d, (optV e r).2.1) :: (optV e r).2.2.v })
      else ([], e.forget ([], [d])) := by
  cases r <;> first | rfl | cases hp

theorem scan_ok (c : Code VR) : ∀ {e : Env W} {u : MSt W VR}, Known e u → Tab e → c.old = true →
    ∃ u', Adv rd wr e (scan xs vs c e).2 (scan xs vs c e).1 u u' ∧ Tab (scan xs vs c e).2 := by
  have con : ∀ {e : Env W} {u : MSt W VR} (l : List (BitVec 64)), Known e u → Tab e →
      ∃ u', Adv rd wr e (constants e l).2 (constants e l).1 u u' ∧ Tab (constants e l).2 := fun l hg ht =>
    have ⟨u1, h1⟩ := constants_ok l hg
    ⟨u1, h1.toAdv, h1.tab ht⟩
  induction c with
  | skip => exact fun hg ht _ => ⟨_, .refl hg, ht⟩
  | ins i =>
    intro e u hg ht ho
    cases i with
    | store | vstore => exact con _ hg ht
    | set d r =>
      by_cases hp : r.pure = true
      · simp only [Code.old, Bool.and_eq_true] at ho
        have h0 := ht.rhs ho.2 hp
        obtain ⟨u1, h1⟩ := constants_ok (rd := rd) (wr := wr) (constR (e.simp (e.rhs r))) hg
        rw [scan_set hp]
        dsimp only
        split
        · obtain ⟨u2, h2, h3, _⟩ := optX_ok (rd := rd) (wr := wr) h1.good (h0.1.mono h1.n) h0.2
          have h4 := h1.trans h2
          exact ⟨u2, h4.toAdv.retab rfl rfl rfl, (h4.tab ht).setX d h3⟩
        · exact ⟨u1, h1.toAdv.retab rfl rfl rfl, (h1.tab ht).forget _⟩
      · cases r <;> try exact absurd rfl hp
        obtain ⟨u1, h1, h2⟩ := con (constF e ‹Off VR›) hg ht
        exact ⟨u1, h1.retab rfl rfl rfl, h2.forget _⟩
    | vset d r =>
      by_cases hp : r.pure = true
      · simp only [Code.old, Bool.and_eq_true] at ho
        have h0 := ht.vrhs ho.2 hp
        rw [scan_vset hp]
        split
        · obtain ⟨u1, h1, h2, _⟩ := optV_ok (rd := rd) (wr := wr) hg h0.1 h0.2
          exact ⟨u1, h1.toAdv.retab rfl rfl rfl, (h1.tab ht).setV d h2⟩
        · exact ⟨u, (Adv.refl hg).retab rfl rfl rfl, ht.forget _⟩
      · cases r <;> try exact absurd rfl hp
        obtain ⟨u1, h1, h2⟩ := con (constF e ‹Off VR›) hg ht
        exact ⟨u1, h1.retab rfl rfl rfl, h2.forget _⟩
  | seq a b iha ihb =>
    intro e u hg ht ho
    simp only [Code.old, Bool.and_eq_true] at ho
    obtain ⟨u1, h1, t1⟩ := iha hg ht ho.1
    obtain ⟨u2, h2, t2⟩ := ihb h1.good t1 ho.2
    exact ⟨u2, h1.trans h2, t2⟩
  | ite c a b iha ihb =>
    intro e u hg ht ho
    simp only [Code.old, Bool.and_eq_true] at ho
    obtain ⟨u1, h1, t1⟩ := con (constC (e.cond c)) hg ht
    obtain ⟨u2, h2, t2⟩ := iha h1.good t1 ho.1.2
    have h2 := h2.retab (e'' := (scan xs vs a (constants e (constC (e.cond c))).2).2.forget a.sets) rfl rfl rfl
    obtain ⟨u3, h3, t3⟩ := ihb h2.good (t2.forget _) ho.2
    exact ⟨u3, (h1.trans (h2.trans h3)).retab rfl rfl rfl, t3.forget _⟩
  | loop a c b iha ihb =>
    intro e u hg ht ho
    simp only [Code.old, Bool.and_eq_true] at ho
    have h0 := (Adv.refl (rd := rd) (wr := wr) hg).retab (e'' := (e.forget a.sets).forget b.sets) rfl rfl rfl
    obtain ⟨u1, h1, t1⟩ := iha h0.good ((ht.forget _).forget _) ho.1.2
    obtain ⟨u2, h2, t2⟩ := con (constC ((scan xs vs a ((e.forget a.sets).forget b.sets)).2.cond c)) h1.good t1
    obtain ⟨u3, h3, t3⟩ := ihb h2.good t2 ho.2
    exact ⟨u3, (h0.trans (h1.trans (h2.trans h3))).retab rfl rfl rfl, (t3.forget _).forget _⟩

theorem below_iff {r : VR} (h : r.below n = true) : Below n r := by
  cases r with
  | new i => exact Nat.lt_of_lt_of_le (of_decide_eq_true (p := i < n) h) (Nat.le_refl _)
  | _ => trivial

theorem wantedAt_ok (hg : Known e u) (t : Env W) (b : VR) (o : Off VR) :
    ∃ u', AdvT rd wr e (wantedAt t e b o).2 (wantedAt t e b o).1 u u' := by
  unfold wantedAt
  split
  · split
    · split
      · next h =>
        have h1 := below_iff (Bool.and_eq_true_iff.1 h).1
        obtain ⟨u1, h2, _⟩ := numX_ok (rd := rd) (wr := wr) hg (r := .bin .add (.reg b) (.imm ‹_›))
          (by simpa [Rhs.uses, Opd.uses] using h1) rfl
        exact ⟨u1, h2⟩
      · exact ⟨u, .refl hg⟩
    · exact ⟨u, .refl hg⟩
  · exact ⟨u, .refl hg⟩

theorem wanted_ok (t : Env W) (c : Code VR) : ∀ {e : Env W} {u : MSt W VR}, Known e u →
    ∃ u', AdvT rd wr e (wanted t c e).2 (wanted t c e).1 u u' := by
  have two : ∀ {a b : Code VR}, (∀ {e : Env W} {u : MSt W VR}, Known e u → ∃ u', AdvT rd wr e (wanted t a e).2 (wanted t a e).1 u u') →
      (∀ {e : Env W} {u : MSt W VR}, Known e u → ∃ u', AdvT rd wr e (wanted t b e).2 (wanted t b e).1 u u') → ∀ {e : Env W} {u : MSt W VR}, Known e u →
      ∃ u', AdvT rd wr e (wanted t (.seq a b) e).2 (wanted t (.seq a b) e).1 u u' := fun ha hb _ _ hg =>
    have ⟨_, h1⟩ := ha hg
    have ⟨u2, h2⟩ := hb h1.good
    ⟨u2, h1.trans h2⟩
  induction c with
  | skip => exact fun hg => ⟨_, .refl hg⟩
  | ins i =>
    intro e u hg
    cases i with
    | store | vstore => exact wantedAt_ok hg t _ _
    | set _ r => cases r <;> first | exact constants_ok _ hg | exact wantedAt_ok hg t _ _
    | vset _ r => cases r <;> first | exact ⟨u, .refl hg⟩ | exact wantedAt_ok hg t _ _
  | seq _ _ ha hb | ite _ _ _ ha hb | loop _ _ _ ha hb => exact two ha hb

/-! ## The counter of names only grows -/

theorem n_numX (e : Env W) (r : Rhs VR) : e.n ≤ (numX e r).2.2.n := by
  unfold numX
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem n_numV (e : Env W) (r : VRhs VR) : e.n ≤ (numV e r).2.2.n := by
  unfold numV
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem n_constants (l : List (BitVec 64)) : ∀ e : Env W, e.n ≤ (constants e l).2.n := by
  induction l with
  | nil => exact fun _ => Nat.le_refl _
  | cons v l ih =>
    intro e
    refine Nat.le_trans ?_ (ih (numK e v).2)
    unfold numK
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem n_optV (e : Env W) (r : VRhs VR) : e.n ≤ (optV e r).2.2.n := by
  unfold optV
  split
  · next k c a _ =>
    refine Nat.le_trans (?_ : e.n ≤ (maskOf e k c).2.2.n) (n_numV _ _)
    unfold maskOf
    split
    · split <;> exact n_numV _ _
    · exact Nat.le_refl _
  · split <;> exact n_numV _ _
  · exact n_numV _ _

theorem n_base (e : Env W) (b : VR) : e.n ≤ (base e b).2.2.n := by
  unfold base
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem n_optIns (e : Env W) (i : VInstr) : e.n ≤ (optIns e i).2.n := by
  unfold optIns
  split
  · exact Nat.le_succ_of_le (n_base e _)
  · exact n_numX _ _
  · exact n_base e _
  · exact Nat.le_succ_of_le (n_base e _)
  · exact n_optV _ _
  · exact n_base e _

theorem n_scan (c : Code VR) : ∀ e : Env W, e.n ≤ (scan xs vs c e).2.n := by
  induction c with
  | skip => exact fun _ => Nat.le_refl _
  | ins i =>
    intro e
    cases i with
    | store | vstore => exact n_constants _ e
    | set d r =>
      by_cases hp : r.pure = true
      · rw [scan_set hp]
        dsimp only
        split
        · exact Nat.le_trans (n_constants _ e) (n_numX _ _)
        · exact n_constants _ e
      · cases r <;> try exact absurd rfl hp
        exact n_constants _ e
    | vset d r =>
      by_cases hp : r.pure = true
      · rw [scan_vset hp]
        split
        · exact n_optV _ _
        · exact Nat.le_refl _
      · cases r <;> try exact absurd rfl hp
        exact n_constants _ e
  | seq a b iha ihb => exact fun e => Nat.le_trans (iha e) (ihb _)
  | ite c a b iha ihb =>
    exact fun e => Nat.le_trans (n_constants _ e) (Nat.le_trans (iha _) (ihb ((scan xs vs a (constants e (constC (e.cond c))).2).2.forget a.sets)))
  | loop a c b iha ihb =>
    exact fun e => Nat.le_trans (iha ((e.forget a.sets).forget b.sets)) (Nat.le_trans (n_constants _ _) (ihb _))

theorem n_wantedAt (t e : Env W) (b : VR) (o : Off VR) : e.n ≤ (wantedAt t e b o).2.n := by
  unfold wantedAt
  split
  · split
    · split
      · exact n_numX _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem n_wanted (t : Env W) (c : Code VR) : ∀ e : Env W, e.n ≤ (wanted t c e).2.n := by
  induction c with
  | skip => exact fun _ => Nat.le_refl _
  | ins i =>
    intro e
    cases i with
    | store | vstore => exact n_wantedAt t e _ _
    | set _ r => cases r <;> first | exact n_constants _ e | exact n_wantedAt t e _ _
    | vset _ r => cases r <;> first | exact Nat.le_refl _ | exact n_wantedAt t e _ _
  | seq _ _ ha hb | ite _ _ _ ha hb | loop _ _ _ ha hb => exact fun e => Nat.le_trans (ha e) (hb _)

/-- The facts of `h` with the registers of `e`. -/
def Env.facts (e h : Env W) : Env W := { h with x := e.x, v := e.v }

/-- The table before the head of a loop. -/
def pre (early : Bool) (a : Code VR) (c : Cond VR) (b : Code VR) (e : Env W) : List VInstr × Env W :=
  if early then
    let S := (Code.loop a c b).sets
    let H := scan S.1 S.2 (.loop a c b) e
    let A := opt false a ((e.facts H.2).rename H.2.n S.1 S.2)
    let B := opt false b A.2
    let J := wanted B.2 (.seq A.1 B.1) H.2
    (H.1 ++ J.1, J.2)
  else ([], e)

theorem opt_ite (early : Bool) (c : Cond VR) (a b : Code VR) (e : Env W) :
    opt early (.ite c a b) e =
      let S := (Code.ite c a b).sets
      let A : Code VR × Env W := opt early a e
      let B : Code VR × Env W := opt early b { e with n := A.2.n }
      (.ite (e.poolC (e.cond c)) (.seq A.1 (block (A.2.copy B.2.n S.1 S.2))) (.seq B.1 (block (B.2.copy B.2.n S.1 S.2))),
        e.rename B.2.n S.1 S.2) := rfl

theorem opt_loop (early : Bool) (c : Cond VR) (a b : Code VR) (e : Env W) :
    opt early (.loop a c b) e =
      let S := (Code.loop a c b).sets
      let H := pre early a c b e
      let e := e.facts H.2
      let A : Code VR × Env W := opt early a (e.rename e.n S.1 S.2)
      let B : Code VR × Env W := opt early b A.2
      (.seq (block (H.1 ++ e.copy e.n S.1 S.2))
        (.loop A.1 (A.2.poolC (A.2.cond c))
          (.seq B.1 (.seq (block (B.2.copy B.2.n S.1 S.2)) (block ((B.2.rename B.2.n S.1 S.2).copy e.n S.1 S.2))))),
        { A.2 with n := B.2.n + S.1.length + S.2.length }) := rfl

theorem n_opt (early : Bool) (c : Code VR) : ∀ e : Env W, e.n ≤ (opt early c e).2.n := by
  induction c with
  | skip => exact fun _ => Nat.le_refl _
  | ins i => exact fun e => n_optIns e i
  | seq a b iha ihb => exact fun e => Nat.le_trans (iha e) (ihb _)
  | ite c a b iha ihb =>
    intro e
    rw [opt_ite]
    have h1 := iha e
    have h2 := ihb { e with n := (opt early a e).2.n }
    simp only [Env.rename] at h2 ⊢
    omega
  | loop a c b iha ihb =>
    intro e
    rw [opt_loop]
    have h0 : e.n ≤ (pre early a c b e).2.n := by
      unfold pre
      split
      · exact Nat.le_trans (n_scan _ e) (n_wanted _ _ _)
      · exact Nat.le_refl _
    dsimp only
    refine Nat.le_trans h0 ?_
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_trans (iha _) (ihb _)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    simp only [Env.rename, Env.facts]
    omega

/-! ## Copies -/

theorem copyX_runs : ∀ (as : List VOpd) (n : Nat) (u : MSt W VR),
    (∀ a ∈ as, ∀ i, i < as.length → a ≠ .reg (.new (n + i))) →
    ∃ u', Runs rd wr (block (copyX n as)) u u' ∧ u'.m = u.m ∧ u'.v = u.v ∧
      (∀ r, (∀ i, i < as.length → r ≠ .new (n + i)) → u'.x r = u.x r) ∧
        ∀ (i : Nat) a, as[i]? = some a → u'.x (.new (n + i)) = a.eval u
  | [], _, u, _ => ⟨u, .skip, rfl, rfl, fun _ _ => rfl, by simp⟩
  | a :: as, n, u, h => by
    obtain ⟨u', h1, h2, h3, h4, h5⟩ := copyX_runs as (n + 1) ((Instr.set (.new n) (.opd a)).exec u) fun b hb i hi => by
      rw [Nat.add_right_comm]; exact h b (List.mem_cons_of_mem _ hb) (i + 1) (Nat.succ_lt_succ hi)
    refine ⟨u', .seq (.ins trivial) h1, h2, h3, fun r hr => ?_, fun i b hb => ?_⟩
    · rw [h4 r fun i hi => by rw [Nat.add_right_comm]; exact hr (i + 1) (Nat.succ_lt_succ hi)]
      exact upd_ne _ _ (hr 0 (Nat.succ_pos _))
    · cases i with
      | zero =>
        cases hb
        rw [Nat.add_zero, h4 _ fun i _ e => by injection e; omega]
        exact upd_same _ _ _
      | succ i =>
        rw [← Nat.add_assoc, Nat.add_right_comm, h5 i b hb]
        cases b with
        | imm v => rfl
        | reg r => exact upd_ne _ _ fun e => h (.reg r) (List.mem_cons_of_mem _ (List.mem_of_getElem? hb)) 0 (Nat.succ_pos _) (by rw [e]; rfl)

theorem copyV_runs : ∀ (as : List VR) (n : Nat) (u : MSt W VR),
    (∀ a ∈ as, ∀ i, i < as.length → a ≠ .new (n + i)) →
    ∃ u', Runs rd wr (block (copyV n as)) u u' ∧ u'.m = u.m ∧ u'.x = u.x ∧
      (∀ r, (∀ i, i < as.length → r ≠ .new (n + i)) → u'.v r = u.v r) ∧
        ∀ (i : Nat) a, as[i]? = some a → u'.v (.new (n + i)) = u.v a
  | [], _, u, _ => ⟨u, .skip, rfl, rfl, fun _ _ => rfl, by simp⟩
  | a :: as, n, u, h => by
    obtain ⟨u', h1, h2, h3, h4, h5⟩ := copyV_runs as (n + 1) ((Instr.vset (.new n) (.mov a)).exec u) fun b hb i hi => by
      rw [Nat.add_right_comm]; exact h b (List.mem_cons_of_mem _ hb) (i + 1) (Nat.succ_lt_succ hi)
    refine ⟨u', .seq (.ins trivial) h1, h2, h3, fun r hr => ?_, fun i b hb => ?_⟩
    · rw [h4 r fun i hi => by rw [Nat.add_right_comm]; exact hr (i + 1) (Nat.succ_lt_succ hi)]
      exact upd_ne _ _ (hr 0 (Nat.succ_pos _))
    · cases i with
      | zero =>
        cases hb
        rw [Nat.add_zero, h4 _ fun i _ e => by injection e; omega]
        exact upd_same _ _ _
      | succ i =>
        rw [← Nat.add_assoc, Nat.add_right_comm, h5 i b hb]
        exact upd_ne _ _ (h b (List.mem_cons_of_mem _ (List.mem_of_getElem? hb)) 0 (Nat.succ_pos _))

theorem names_lookup (r : VR) : ∀ (rs : List VR) (n : Nat),
    (r ∉ rs ∧ (names n rs).lookup r = none) ∨ ∃ i, rs[i]? = some r ∧ (names n rs).lookup r = some (.new (n + i))
  | [], _ => .inl ⟨nofun, rfl⟩
  | d :: rs, n => by
    rw [names, lookup_cons']
    split
    · next h => exact .inr ⟨0, by rw [h]; rfl, rfl⟩
    · next h =>
      rcases names_lookup r rs (n + 1) with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
      · exact .inl ⟨by simp [h, h1], h2⟩
      · exact .inr ⟨i + 1, h1, by rw [h2, Nat.add_right_comm]; rfl⟩

theorem rename_reg (e : Env W) (n : Nat) (xs vs : List VR) (r : VR) :
    (r ∉ xs ∧ (e.rename n xs vs).reg r = e.reg r) ∨
      ∃ i, xs[i]? = some r ∧ (e.rename n xs vs).reg r = .reg (.new (n + i)) := by
  simp only [Env.rename, Env.reg, List.lookup_append, lookup_map]
  rcases names_lookup r xs n with ⟨h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h2]
  · exact .inl ⟨h1, rfl⟩
  · exact .inr ⟨i, h1, rfl⟩

theorem rename_vec (e : Env W) (n : Nat) (xs vs : List VR) (r : VR) :
    (r ∉ vs ∧ (e.rename n xs vs).vec r = e.vec r) ∨
      ∃ i, vs[i]? = some r ∧ (e.rename n xs vs).vec r = .new (n + xs.length + i) := by
  simp only [Env.rename, Env.vec, List.lookup_append]
  rcases names_lookup r vs (n + xs.length) with ⟨h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h2]
  · exact .inl ⟨h1, rfl⟩
  · exact .inr ⟨i, h1, rfl⟩

theorem lt_of_get {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- After the copies, the table with the new names is right. `e` is right for the registers that have no copy. -/
theorem copy_ok (he : Tab e) (hn : e.n ≤ n) (ht : Map e1 t u1)
    (hsx : ∀ r ∈ xs, ∀ i, i < xs.length + vs.length → e1.reg r ≠ .reg (.new (n + i)))
    (hsv : ∀ r ∈ vs, ∀ i, i < xs.length + vs.length → e1.vec r ≠ .new (n + i))
    (hx : ∀ r, r.old = true → r ∉ xs → (e.reg r).eval u1 = t.x r)
    (hv : ∀ r, r.old = true → r ∉ vs → u1.v (e.vec r) = t.v r) :
    ∃ u', Runs rd wr (block (e1.copy n xs vs)) u1 u' ∧ Map (e.rename n xs vs) t u' ∧ Ext n u1 u' := by
  obtain ⟨u2, h1, h2, h3, h4, h5⟩ := copyX_runs (rd := rd) (wr := wr) (xs.map e1.reg) n u1 fun a ha i hi => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact hsx r hr i (by rw [List.length_map] at hi; omega)
  obtain ⟨u3, g1, g2, g3, g4, g5⟩ := copyV_runs (rd := rd) (wr := wr) (vs.map e1.vec) (n + xs.length) u2 fun a ha i hi => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    rw [Nat.add_assoc]
    exact hsv r hr _ (by rw [List.length_map] at hi; omega)
  have hext : Ext n u1 u3 := fun r hr =>
    ⟨by rw [g3, h4 r fun i _ => below_ne hr (Nat.le_add_right _ _)],
      by rw [g4 r fun i _ => below_ne hr (by omega), h3]⟩
  refine ⟨u3, Runs.block _ _ _ _ _ h1 g1, ⟨⟨fun r hr => ?_, fun r hr => ?_⟩, fun r hr => ?_, fun r hr => ?_, by rw [g2, h2, ht.m]⟩, hext⟩
  · rcases rename_reg e n xs vs r with ⟨_, h⟩ | ⟨i, hi, h⟩ <;> rw [h]
    · exact (he.x r hr).mono (by simp only [Env.rename]; omega)
    · have := lt_of_get hi
      simp only [Opd.uses, under_cons, under_nil, and_true, Below, Env.rename]; omega
  · rcases rename_vec e n xs vs r with ⟨_, h⟩ | ⟨i, hi, h⟩ <;> rw [h]
    · exact below_mono (he.v r hr) (by simp only [Env.rename]; omega)
    · have := lt_of_get hi
      simp only [Below, Env.rename]; omega
  · rcases rename_reg e n xs vs r with ⟨h', h⟩ | ⟨i, hi, h⟩ <;> rw [h]
    · rw [hext.opd ((he.x r hr).mono hn), hx r hr h']
    · rw [Opd.eval, g3, h5 i (e1.reg r) (by rw [List.getElem?_map, hi]; rfl), ht.xs r hr]
  · rcases rename_vec e n xs vs r with ⟨h', h⟩ | ⟨i, hi, h⟩ <;> rw [h]
    · rw [(hext _ (below_mono (he.v r hr) hn)).2, hv r hr h']
    · rw [g5 i (e1.vec r) (by rw [List.getElem?_map, hi]; rfl), h3, ht.vs r hr]

/-- The same, for names that `e1` does not use. -/
theorem copy_new (he : Tab e) (hn : e.n ≤ n) (ht : Map e1 t u1) (hn1 : e1.n ≤ n)
    (hox : ∀ r ∈ xs, r.old = true) (hov : ∀ r ∈ vs, r.old = true)
    (hx : ∀ r, r.old = true → r ∉ xs → (e.reg r).eval u1 = t.x r)
    (hv : ∀ r, r.old = true → r ∉ vs → u1.v (e.vec r) = t.v r) :
    ∃ u', Runs rd wr (block (e1.copy n xs vs)) u1 u' ∧ Map (e.rename n xs vs) t u' ∧ Ext n u1 u' :=
  copy_ok he hn ht (fun r hr i _ h => by
    have := ht.x r (hox r hr)
    rw [h] at this
    simp only [Opd.uses, under_cons, under_nil, and_true, Below] at this
    omega) (fun r hr i _ => below_ne (ht.v r (hov r hr)) (by omega)) hx hv

/-! ## Registers that the code does not set -/

theorem mem_both {a b : List VR} {r : VR} : r ∈ both a b ↔ r ∈ a ∨ r ∈ b := by
  simp only [both, List.mem_append, List.mem_filter, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not]
  exact ⟨fun h => h.imp And.left id, fun h => (Classical.em (r ∈ b)).elim .inr fun hb => h.imp (⟨·, hb⟩) id⟩

theorem frame_regs {c : Code VR} (h : Runs rd wr c s t) :
    (∀ r, r ∉ c.sets.1 → t.x r = s.x r) ∧ ∀ r, r ∉ c.sets.2 → t.v r = s.v r := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | @ins i s h =>
    cases i with
    | set d r => exact ⟨fun q hq => upd_ne _ _ (by simpa [Code.sets] using hq), fun _ _ => rfl⟩
    | vset d r => exact ⟨fun _ _ => rfl, fun q hq => upd_ne _ _ (by simpa [Code.sets] using hq)⟩
    | store | vstore => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | seq _ _ i j =>
    simp only [Code.sets, mem_both, not_or]
    exact ⟨fun r h => (j.1 r h.2).trans (i.1 r h.1), fun r h => (j.2 r h.2).trans (i.2 r h.1)⟩
  | iteT _ _ i =>
    simp only [Code.sets, mem_both, not_or]
    exact ⟨fun r h => i.1 r h.1, fun r h => i.2 r h.1⟩
  | iteF _ _ i =>
    simp only [Code.sets, mem_both, not_or]
    exact ⟨fun r h => i.1 r h.2, fun r h => i.2 r h.2⟩
  | stop _ _ i =>
    simp only [Code.sets, mem_both, not_or]
    exact ⟨fun r h => i.1 r h.1, fun r h => i.2 r h.1⟩
  | next _ _ _ _ i j k =>
    simp only [Code.sets, mem_both, not_or] at k ⊢
    exact ⟨fun r h => (k.1 r h).trans ((j.1 r h.2).trans (i.1 r h.1)), fun r h => (k.2 r h).trans ((j.2 r h.2).trans (i.2 r h.1))⟩

theorem sets_old {c : Code VR} (h : c.old = true) : (∀ r ∈ c.sets.1, r.old = true) ∧ ∀ r ∈ c.sets.2, r.old = true := by
  induction c with
  | skip => exact ⟨nofun, nofun⟩
  | ins i => cases i <;> simp only [Code.old, Bool.and_eq_true] at h <;> simp [Code.sets, h]
  | seq a b iha ihb =>
    simp only [Code.old, Bool.and_eq_true] at h
    simp only [Code.sets, mem_both]
    exact ⟨fun r hr => hr.elim ((iha h.1).1 r) ((ihb h.2).1 r), fun r hr => hr.elim ((iha h.1).2 r) ((ihb h.2).2 r)⟩
  | ite c a b iha ihb | loop a c b iha ihb =>
    simp only [Code.old, Bool.and_eq_true] at h
    simp only [Code.sets, mem_both]
    exact ⟨fun r hr => hr.elim ((iha h.1.2).1 r) ((ihb h.2).1 r), fun r hr => hr.elim ((iha h.1.2).2 r) ((ihb h.2).2 r)⟩

/-! ## Code -/

theorem poolCond (hg : Known e u) (hm : Map e s u) {c : Cond VR} (ho : Live.old c.uses = true) :
    (e.poolC (e.cond c)).eval u = c.eval s := (poolC_ok hg (hm.toTab.cond ho)).2.trans (hm.cond ho)

theorem loop_ok {a b a' b' : Code VR} {c : Cond VR} {ea eb : Env W} (he : Tab e) (hab : ea.n ≤ eb.n)
    (hox : ∀ r ∈ xs, r.old = true) (hov : ∀ r ∈ vs, r.old = true) (hc : Live.old c.uses = true)
    (ha : ∀ {s t u : MSt W VR}, Runs rd wr a s t → Map (e.rename e.n xs vs) s u → Known (e.rename e.n xs vs) u →
      ∃ u', Step rd wr (e.rename e.n xs vs) ea a' t u u')
    (hb : ∀ {s t u : MSt W VR}, Runs rd wr b s t → Map ea s u → Known ea u → ∃ u', Step rd wr ea eb b' t u u')
    (hfa : ∀ {s t : MSt W VR}, Runs rd wr a s t → (∀ r, r ∉ xs → t.x r = s.x r) ∧ ∀ r, r ∉ vs → t.v r = s.v r)
    (hfb : ∀ {s t : MSt W VR}, Runs rd wr b s t → (∀ r, r ∉ xs → t.x r = s.x r) ∧ ∀ r, r ∉ vs → t.v r = s.v r)
    {l : Code VR} (h : Runs rd wr l s t) : l = .loop a c b → ∀ {u : MSt W VR}, Map (e.rename e.n xs vs) s u → Known e u →
      ∃ u', Step rd wr e { ea with n := eb.n + xs.length + vs.length }
        (.loop a' (ea.poolC (ea.cond c)) (.seq b' (.seq (block (eb.copy eb.n xs vs))
          (block ((eb.rename eb.n xs vs).copy e.n xs vs))))) t u u' := by
  have hE : e.n ≤ (e.rename e.n xs vs).n := by simp only [Env.rename]; omega
  induction h with
  | skip | ins | seq | iteT | iteF => exact nofun
  | stop h hc' =>
    intro hl u hm hg
    cases hl
    obtain ⟨u1, h1⟩ := ha h hm (hg.up hE rfl rfl)
    have hn : ea.n ≤ eb.n + xs.length + vs.length := by omega
    exact ⟨u1, .stop h1.run ((poolCond h1.good h1.map hc).trans hc'), h1.map.up hn rfl rfl .refl rfl, h1.ext.mono hE,
      Nat.le_trans hE (Nat.le_trans h1.n hn), h1.good.up hn rfl rfl⟩
  | @next pre c body s t w z h hc' hb' _ _ _ ih =>
    intro hl u hm hg
    cases hl
    obtain ⟨u1, h1⟩ := ha h hm (hg.up hE rfl rfl)
    obtain ⟨u2, h2⟩ := hb hb' h1.map h1.good
    obtain ⟨u3, r3, h3, x3⟩ := copy_new (rd := rd) (wr := wr) (xs := xs) (vs := vs) h2.map.toTab (Nat.le_refl _) h2.map
      (Nat.le_refl _) hox hov (fun r hr _ => h2.map.xs r hr) fun r hr _ => h2.map.vs r hr
    have hn : e.n + xs.length + vs.length ≤ eb.n := Nat.le_trans h1.n h2.n
    have x13 : Ext e.n u u3 :=
      (h1.ext.trans (h2.ext.trans x3 h2.n) h1.n).mono hE
    have f1 := hfa h
    have f2 := hfb hb'
    obtain ⟨u4, r4, h4, x4⟩ := copy_ok (rd := rd) (wr := wr) (xs := xs) (vs := vs) (n := e.n) he (Nat.le_refl _) h3
      (fun r hr i hi h => by
        rcases rename_reg eb eb.n xs vs r with ⟨h', _⟩ | ⟨j, _, h'⟩
        · exact h' hr
        · rw [h'] at h; injection h with h; injection h; omega)
      (fun r hr i hi h => by
        rcases rename_vec eb eb.n xs vs r with ⟨h', _⟩ | ⟨j, _, h'⟩
        · exact h' hr
        · rw [h'] at h; injection h; omega)
      (fun r hr hx => by
        rw [x13.opd (he.x r hr), f2.1 r hx, f1.1 r hx, ← hm.xs r hr]
        rcases rename_reg e e.n xs vs r with ⟨_, h'⟩ | ⟨j, h', _⟩
        · rw [h']
        · exact absurd (List.mem_of_getElem? h') hx)
      (fun r hr hx => by
        rw [(x13 _ (he.v r hr)).2, f2.2 r hx, f1.2 r hx, ← hm.vs r hr]
        rcases rename_vec e e.n xs vs r with ⟨_, h'⟩ | ⟨j, h', _⟩
        · rw [h']
        · exact absurd (List.mem_of_getElem? h') hx)
    have x14 := x13.trans x4 (Nat.le_refl _)
    obtain ⟨u5, h5⟩ := ih rfl h4 (hg.ext x14)
    exact ⟨u5, .next h1.run ((poolCond h1.good h1.map hc).trans hc') (.seq h2.run (.seq r3 r4)) h5.run, h5.map,
      x14.trans h5.ext (Nat.le_refl _), h5.n, h5.good⟩

theorem opt_runs (early : Bool) (c : Code VR) : ∀ {s t : MSt W VR} {e : Env W} {u : MSt W VR}, Runs rd wr c s t → Map e s u → Known e u → c.old = true →
    ∃ u', Step rd wr e (opt early c e).2 (opt early c e).1 t u u' := by
  induction c with
  | skip =>
    intro s t e u h hm hg _
    cases h
    exact ⟨u, .skip, hm, .refl, Nat.le_refl _, hg⟩
  | ins i =>
    intro s t e u h hm hg ho
    cases h with | ins h => exact optIns_ok hg hm ho h
  | seq a b iha ihb =>
    intro s t e u h hm hg ho
    simp only [Code.old, Bool.and_eq_true] at ho
    cases h with | seq h h' =>
    obtain ⟨u1, h1⟩ := iha h hm hg ho.1
    obtain ⟨u2, h2⟩ := ihb h' h1.map h1.good ho.2
    exact ⟨u2, .seq h1.run h2.run, h2.map, h1.ext.trans h2.ext h1.n, Nat.le_trans h1.n h2.n, h2.good⟩
  | ite c a b iha ihb =>
    intro s t e u h hm hg ho
    have hs := sets_old ho
    have hf := frame_regs h
    simp only [Code.old, Bool.and_eq_true] at ho
    have na := n_opt early a e
    have nb := n_opt (W := W) early b { e with n := (opt early a e).2.n }
    rw [opt_ite]
    dsimp only at nb ⊢
    generalize (Code.ite c a b).sets = S at hs hf ⊢
    have fin : ∀ {e1 : Env W} {u1 : MSt W VR} {a' : Code VR}, Runs rd wr a' u u1 → Map e1 t u1 → Ext e.n u u1 →
        e1.n ≤ (opt (W := W) early b { e with n := (opt early a e).2.n }).2.n →
        ∃ u', Step rd wr e (e.rename (opt (W := W) early b { e with n := (opt early a e).2.n }).2.n S.1 S.2)
          (.seq a' (block (e1.copy (opt (W := W) early b { e with n := (opt early a e).2.n }).2.n S.1 S.2))) t u u' := by
      intro e1 u1 a' h1 h2 h3 h4
      obtain ⟨u2, g1, g2, g3⟩ := copy_new (rd := rd) (wr := wr) (xs := S.1) (vs := S.2) hm.toTab (Nat.le_trans na nb) h2 h4 hs.1 hs.2
        (fun r hr hx => by rw [h3.opd (hm.x r hr), hm.xs r hr, hf.1 r hx])
        fun r hr hx => by rw [(h3 _ (hm.v r hr)).2, hm.vs r hr, hf.2 r hx]
      have h5 := h3.trans (g3.mono (Nat.le_trans na nb)) (Nat.le_refl _)
      have hn : e.n ≤ (e.rename (opt (W := W) early b { e with n := (opt early a e).2.n }).2.n S.1 S.2).n := by
        simp only [Env.rename]; omega
      exact ⟨u2, .seq h1 g1, g2, h5, hn, (hg.ext h5).up hn rfl rfl⟩
    cases h with
    | iteT hc h =>
      obtain ⟨u1, h1⟩ := iha h hm hg ho.1.2
      obtain ⟨u2, h2⟩ := fin h1.run h1.map h1.ext nb
      exact ⟨u2, .iteT ((poolCond hg hm ho.1.1).trans hc) h2.run, h2.map, h2.ext, h2.n, h2.good⟩
    | iteF hc h =>
      obtain ⟨u1, h1⟩ := ihb (e := { e with n := (opt early a e).2.n }) h (hm.up na rfl rfl .refl rfl) (hg.up (e' := { e with n := (opt early a e).2.n }) na rfl rfl) ho.2
      obtain ⟨u2, h2⟩ := fin h1.run h1.map (h1.ext.mono na) (Nat.le_refl _)
      exact ⟨u2, .iteF ((poolCond hg hm ho.1.1).trans hc) h2.run, h2.map, h2.ext, h2.n, h2.good⟩
  | loop a c b iha ihb =>
    intro s t e u h hm hg ho
    have hs := sets_old ho
    have h0 : ∃ u', Adv rd wr e (pre early a c b e).2 (pre early a c b e).1 u u' := by
      unfold pre
      split
      · obtain ⟨u1, h1, _⟩ := scan_ok (rd := rd) (wr := wr) (xs := (Code.loop a c b).sets.1) (vs := (Code.loop a c b).sets.2) _ hg hm.toTab ho
        obtain ⟨u2, h2⟩ := wanted_ok _ _ h1.good
        exact ⟨u2, h1.trans h2.toAdv⟩
      · exact ⟨u, .refl hg⟩
    have fa : ∀ {s t : MSt W VR}, Runs rd wr a s t → (∀ r, r ∉ (Code.loop a c b).sets.1 → t.x r = s.x r) ∧
        ∀ r, r ∉ (Code.loop a c b).sets.2 → t.v r = s.v r := fun h => by
      simp only [Code.sets, mem_both, not_or]
      exact ⟨fun r hr => (frame_regs h).1 r hr.1, fun r hr => (frame_regs h).2 r hr.1⟩
    have fb : ∀ {s t : MSt W VR}, Runs rd wr b s t → (∀ r, r ∉ (Code.loop a c b).sets.1 → t.x r = s.x r) ∧
        ∀ r, r ∉ (Code.loop a c b).sets.2 → t.v r = s.v r := fun h => by
      simp only [Code.sets, mem_both, not_or]
      exact ⟨fun r hr => (frame_regs h).1 r hr.2, fun r hr => (frame_regs h).2 r hr.2⟩
    simp only [Code.old, Bool.and_eq_true] at ho
    rw [opt_loop]
    dsimp only
    generalize (Code.loop a c b).sets = S at hs fa fb ⊢
    obtain ⟨u1, h1⟩ := h0
    have h1 := h1.retab (e'' := e.facts (pre early a c b e).2) rfl rfl rfl
    have m1 : Map (e.facts (pre early a c b e).2) s u1 := hm.up h1.n rfl rfl h1.ext h1.m
    generalize (pre early a c b e).1 = is at h1 ⊢
    generalize e.facts (pre early a c b e).2 = e1 at h1 m1 ⊢
    obtain ⟨u2, r2, m2, x2⟩ := copy_new (rd := rd) (wr := wr) (xs := S.1) (vs := S.2) m1.toTab (Nat.le_refl _) m1 (Nat.le_refl _)
      hs.1 hs.2 (fun r hr _ => m1.xs r hr) fun r hr _ => m1.vs r hr
    obtain ⟨u3, h3⟩ := loop_ok m1.toTab (n_opt early b _) hs.1 hs.2 ho.1.1
      (fun h hm hg => iha h hm hg ho.1.2) (fun h hm hg => ihb h hm hg ho.2) fa fb h rfl m2 (h1.good.ext x2)
    exact ⟨u3, .seq (Runs.block _ _ _ _ _ h1.run r2) h3.run, h3.map, h1.ext.trans (x2.trans h3.ext (Nat.le_refl _)) h1.n,
      Nat.le_trans h1.n h3.n, h3.good⟩

/-- `optimize` keeps the result and the memory. -/
theorem optimize_runs (more : Bool) (level : Nat) {c : Code VR} (h : Runs rd wr c s t) :
    ∃ u, Runs rd wr (optimize W more level c) s u ∧ u.x .res = t.x .res ∧ u.m = t.m := by
  by_cases ho : level ≠ 0 ∧ c.old = true
  · obtain ⟨u, h1⟩ := opt_runs (level != 1) c h (e := { more }) (u := s)
      ⟨⟨fun r hr => by simpa [Env.reg, Opd.uses] using old_below hr, fun r hr => old_below hr⟩, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
      ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩ ho.2
    have h2 : optimize W more level c = .seq (opt (level != 1) c ({ more } : Env W)).1 (.ins (.set .res (.opd ((opt (level != 1) c ({ more } : Env W)).2.reg .res)))) := by
      rw [optimize, ite_eq_left ho]
    rw [h2]
    generalize opt (level != 1) c ({ more } : Env W) = p at h1
    refine ⟨_, .seq h1.run (.ins trivial), ?_, h1.map.m⟩
    simp only [Instr.exec, upd_same]
    exact h1.map.xs .res rfl
  · rw [optimize, ite_eq_right ho]
    exact ⟨t, h, rfl, rfl⟩

end LeanNative.Loop.Mach
