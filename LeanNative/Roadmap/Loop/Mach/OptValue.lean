import LeanNative.Roadmap.Loop.Mach.Opt
import LeanNative.Roadmap.Loop.Mach.VecProof

/-!
# The table of `optimize` is correct: values

`Known e u`: every name in the table of `e` has in `u` the value that the table gives. `Map e s u`: the table says where
the registers of the source state `s` are in `u`. The lemmas follow the definitions of `Opt` up to `scan`.
-/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

variable {rd wr : BitVec 64 → Prop} {W n n' : Nat} {e e' e'' : Env W} {s u u' u'' : MSt W VR}

/-! ## Names below `n` -/

def Below (n : Nat) : VR → Prop
  | .new i => i < n
  | _ => True

theorem below_mono {r : VR} (h : Below n r) (hn : n ≤ n') : Below n' r := by
  cases r <;> first | trivial | exact Nat.lt_of_lt_of_le h hn

theorem old_below {r : VR} (h : r.old = true) : Below n r := by
  cases r <;> first | trivial | cases h

theorem below_ne {r : VR} (h : Below n r) (hn : n ≤ n') : r ≠ .new n' := by
  rintro rfl
  have : n' < n := h
  omega

def Under (n : Nat) (l : Live VR) : Prop := ∀ p ∈ l, Below n p.2

@[simp] theorem under_nil : Under n [] := nofun
@[simp] theorem under_cons {p l} : Under n (p :: l) ↔ Below n p.2 ∧ Under n l := by simp [Under]
@[simp] theorem under_append {a b} : Under n (a ++ b) ↔ Under n a ∧ Under n b := by
  simp only [Under, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩, fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem Under.mono {l} (h : Under n l) (hn : n ≤ n') : Under n' l := fun p hp => below_mono (h p hp) hn

@[simp] theorem old_nil : Live.old [] = true := rfl
@[simp] theorem old_cons {p l} : Live.old (p :: l) = true ↔ p.2.old = true ∧ Live.old l = true := by simp [Live.old]
@[simp] theorem old_append {a b} : Live.old (a ++ b) = true ↔ Live.old a = true ∧ Live.old b = true := by simp [Live.old]

/-- The names below `n` have the same value in `u'`. -/
def Ext (n : Nat) (u u' : MSt W VR) : Prop := ∀ r, Below n r → u'.x r = u.x r ∧ u'.v r = u.v r

theorem Ext.refl : Ext n u u := fun _ _ => ⟨rfl, rfl⟩
theorem Ext.trans (h : Ext n u u') (h' : Ext n' u' u'') (hn : n ≤ n') : Ext n u u'' := fun r hr =>
  ⟨(h' r (below_mono hr hn)).1.trans (h r hr).1, (h' r (below_mono hr hn)).2.trans (h r hr).2⟩
theorem Ext.mono (h : Ext n' u u') (hn : n ≤ n') : Ext n u u' := fun r hr => h r (below_mono hr hn)

theorem Ext.opd (h : Ext n u u') {a : VOpd} (hl : Under n a.uses) : a.eval u' = a.eval u := by
  cases a with
  | reg r => exact (h r (by simpa [Opd.uses] using hl)).1
  | imm v => rfl

theorem Ext.cond (h : Ext n u u') {c : Cond VR} (hl : Under n c.uses) : c.eval u' = c.eval u := by
  simp only [Cond.uses, under_append] at hl
  rw [Cond.eval, Cond.eval, h.opd hl.1, h.opd hl.2]

def Rhs.pure : Rhs VR → Bool
  | .load .. => false
  | _ => true

def VRhs.pure : VRhs VR → Bool
  | .load .. => false
  | _ => true

theorem Rhs.pure_ok {r : Rhs VR} (h : r.pure = true) : r.Ok rd wr u := by cases r <;> first | trivial | cases h
theorem VRhs.pure_ok {r : VRhs VR} (h : r.pure = true) : r.Ok rd wr u := by cases r <;> first | trivial | cases h

theorem Ext.rhs (h : Ext n u u') {r : Rhs VR} (hl : Under n r.uses) (hp : r.pure = true) : r.eval u' = r.eval u := by
  cases r <;> try (cases hp; done)
  all_goals simp only [Rhs.uses, under_append, under_cons, under_nil, and_true] at hl
  · exact h.opd hl
  · simp only [Rhs.eval, h.opd hl.1, h.opd hl.2]
  · simp only [Rhs.eval, h.opd hl]
  · simp only [Rhs.eval, h.cond hl]
  · simp only [Rhs.eval, h.cond hl.1, h.opd hl.2.1, h.opd hl.2.2]
  · simp only [Rhs.eval, h.opd hl]
  · simp only [Rhs.eval, (h _ hl).2]
  · simp only [Rhs.eval, h.opd hl.1, h.opd hl.2]
  · simp only [Rhs.eval, (h _ hl).2]

theorem Ext.vrhs (h : Ext n u u') {r : VRhs VR} (hl : Under n r.uses) (hp : r.pure = true) : r.eval u' = r.eval u := by
  cases r <;> try (cases hp; done)
  case splat => simp only [VRhs.eval, h.opd hl]
  all_goals simp only [VRhs.uses, under_cons, under_nil, and_true] at hl
  case mov => exact (h _ hl).2
  case blend => simp only [VRhs.eval, (h _ hl.1).2, (h _ hl.2.1).2, (h _ hl.2.2).2]
  case sel => simp only [VRhs.eval, (h _ hl.1).2, (h _ hl.2.1).2, (h _ hl.2.2.1).2, (h _ hl.2.2.2).2]
  case shift => simp only [VRhs.eval, (h _ hl).2]
  case nz => simp only [VRhs.eval, (h _ hl).2]
  all_goals simp only [VRhs.eval, (h _ hl.1).2, (h _ hl.2).2]

/-! ## The invariants -/

structure Known (e : Env W) (u : MSt W VR) : Prop where
  fx : ∀ p ∈ e.fx, Below e.n p.1 ∧ Under e.n p.2.uses ∧ p.2.pure = true ∧ u.x p.1 = p.2.eval u
  fv : ∀ p ∈ e.fv, Below e.n p.1 ∧ Under e.n p.2.uses ∧ p.2.pure = true ∧ u.v p.1 = p.2.eval u

theorem Known.ext (h : Known e u) (hx : Ext e.n u u') : Known e u' :=
  ⟨fun p hp => have ⟨a, b, c, d⟩ := h.fx p hp; ⟨a, b, c, by rw [(hx _ a).1, hx.rhs b c, d]⟩,
    fun p hp => have ⟨a, b, c, d⟩ := h.fv p hp; ⟨a, b, c, by rw [(hx _ a).2, hx.vrhs b c, d]⟩⟩

theorem Known.up (h : Known e u) (hn : e.n ≤ e'.n) (h1 : e'.fx = e.fx) (h2 : e'.fv = e.fv) : Known e' u :=
  ⟨fun p hp => have ⟨a, b, c, d⟩ := h.fx p (h1 ▸ hp); ⟨below_mono a hn, b.mono hn, c, d⟩,
    fun p hp => have ⟨a, b, c, d⟩ := h.fv p (h2 ▸ hp); ⟨below_mono a hn, b.mono hn, c, d⟩⟩

/-- The table gives names below `e.n` only. -/
structure Tab (e : Env W) : Prop where
  x : ∀ r, r.old = true → Under e.n (e.reg r).uses
  v : ∀ r, r.old = true → Below e.n (e.vec r)

structure Map (e : Env W) (s u : MSt W VR) : Prop extends Tab e where
  xs : ∀ r, r.old = true → (e.reg r).eval u = s.x r
  vs : ∀ r, r.old = true → u.v (e.vec r) = s.v r
  m : u.m = s.m

theorem reg_congr (h : e'.x = e.x) (r : VR) : e'.reg r = e.reg r := by rw [Env.reg, h]; rfl
theorem vec_congr' (h : e'.v = e.v) (r : VR) : e'.vec r = e.vec r := by rw [Env.vec, h]; rfl

theorem Tab.up (h : Tab e) (hn : e.n ≤ e'.n) (hx : e'.x = e.x) (hv : e'.v = e.v) : Tab e' :=
  ⟨fun r hr => by rw [reg_congr hx]; exact (h.x r hr).mono hn, fun r hr => by rw [vec_congr' hv]; exact below_mono (h.v r hr) hn⟩

theorem Map.up (h : Map e s u) (hn : e.n ≤ e'.n) (hx : e'.x = e.x) (hv : e'.v = e.v) (hu : Ext e.n u u') (hm : u'.m = u.m) :
    Map e' s u' :=
  ⟨h.toTab.up hn hx hv, fun r hr => by rw [reg_congr hx, hu.opd (h.x r hr), h.xs r hr],
    fun r hr => by rw [vec_congr' hv, (hu _ (h.v r hr)).2, h.vs r hr], hm.trans h.m⟩

/-! ## Reading the source registers -/

theorem Tab.opd (h : Tab e) {a : VOpd} (ho : Live.old a.uses = true) : Under e.n (e.opd a).uses := by
  cases a with
  | reg r => exact h.x r (by simpa [Opd.uses] using ho)
  | imm v => exact under_nil

theorem Map.opd (h : Map e s u) {a : VOpd} (ho : Live.old a.uses = true) : (e.opd a).eval u = a.eval s := by
  cases a with
  | reg r => exact h.xs r (by simpa [Opd.uses] using ho)
  | imm v => rfl

theorem Tab.cond (h : Tab e) {c : Cond VR} (ho : Live.old c.uses = true) : Under e.n (e.cond c).uses := by
  simp only [Cond.uses, old_append] at ho
  simp only [Env.cond, Cond.uses, under_append]
  exact ⟨h.opd ho.1, h.opd ho.2⟩

theorem Map.cond (h : Map e s u) {c : Cond VR} (ho : Live.old c.uses = true) : (e.cond c).eval u = c.eval s := by
  simp only [Cond.uses, old_append] at ho
  simp only [Env.cond, Cond.eval, h.opd ho.1, h.opd ho.2]

theorem Tab.rhs (h : Tab e) {r : Rhs VR} (ho : Live.old r.uses = true) (hp : r.pure = true) :
    Under e.n (e.rhs r).uses ∧ (e.rhs r).pure = true := by
  cases r <;> try (cases hp; done)
  all_goals simp only [Rhs.uses, old_append, old_cons, old_nil, and_true] at ho
  all_goals simp only [Env.rhs, Rhs.uses, under_append, under_cons, under_nil, Rhs.pure, and_true]
  · exact h.opd ho
  · exact ⟨h.opd ho.1, h.opd ho.2⟩
  · exact h.opd ho
  · exact h.cond ho
  · exact ⟨h.cond ho.1, h.opd ho.2.1, h.opd ho.2.2⟩
  · exact h.opd ho
  · exact h.v _ ho
  · exact ⟨h.opd ho.1, h.opd ho.2⟩
  · exact h.v _ ho

theorem Map.rhs (h : Map e s u) {r : Rhs VR} (ho : Live.old r.uses = true) (hp : r.pure = true) :
    (e.rhs r).eval u = r.eval s := by
  cases r <;> try (cases hp; done)
  all_goals simp only [Rhs.uses, old_append, old_cons, old_nil, and_true] at ho
  all_goals simp only [Env.rhs, Rhs.eval]
  · exact h.opd ho
  · rw [h.opd ho.1, h.opd ho.2]
  · rw [h.opd ho]
  · rw [h.cond ho]
  · rw [h.cond ho.1, h.opd ho.2.1, h.opd ho.2.2]
  · rw [h.opd ho]
  · rw [h.vs _ ho]
  · rw [h.opd ho.1, h.opd ho.2]
  · rw [h.vs _ ho]

theorem Tab.vrhs (h : Tab e) {r : VRhs VR} (ho : Live.old r.uses = true) (hp : r.pure = true) :
    Under e.n (e.vrhs r).uses ∧ (e.vrhs r).pure = true := by
  cases r <;> try (cases hp; done)
  case splat => exact ⟨h.opd ho, rfl⟩
  all_goals simp only [VRhs.uses, old_cons, old_nil, and_true] at ho
  all_goals simp only [Env.vrhs, VRhs.uses, under_cons, under_nil, VRhs.pure, and_true]
  case blend => exact ⟨h.v _ ho.1, h.v _ ho.2.1, h.v _ ho.2.2⟩
  case sel => exact ⟨h.v _ ho.1, h.v _ ho.2.1, h.v _ ho.2.2.1, h.v _ ho.2.2.2⟩
  all_goals first | exact h.v _ ho | exact ⟨h.v _ ho.1, h.v _ ho.2⟩

theorem Map.vrhs (h : Map e s u) {r : VRhs VR} (ho : Live.old r.uses = true) (hp : r.pure = true) :
    (e.vrhs r).eval u = r.eval s := by
  cases r <;> try (cases hp; done)
  case splat => simp only [Env.vrhs, VRhs.eval]; rw [h.opd ho]
  all_goals simp only [VRhs.uses, old_cons, old_nil, and_true] at ho
  all_goals simp only [Env.vrhs, VRhs.eval]
  case blend => rw [h.vs _ ho.1, h.vs _ ho.2.1, h.vs _ ho.2.2]
  case sel => rw [h.vs _ ho.1, h.vs _ ho.2.1, h.vs _ ho.2.2.1, h.vs _ ho.2.2.2]
  all_goals first | rw [h.vs _ ho] | rw [h.vs _ ho.1, h.vs _ ho.2]

/-! ## New names -/

/-- The code `is` leads from `u` to `u'`, and `e'` is the table after it. -/
structure Adv (rd wr : BitVec 64 → Prop) (e e' : Env W) (is : List VInstr) (u u' : MSt W VR) : Prop where
  run : Runs rd wr (block is) u u'
  m : u'.m = u.m
  ext : Ext e.n u u'
  n : e.n ≤ e'.n
  good : Known e' u'

/-- The same, and the source registers stay where they are. -/
structure AdvT (rd wr : BitVec 64 → Prop) (e e' : Env W) (is : List VInstr) (u u' : MSt W VR) : Prop
    extends Adv rd wr e e' is u u' where
  x : e'.x = e.x
  v : e'.v = e.v

theorem Adv.refl (h : Known e u) : Adv rd wr e e [] u u := ⟨.skip, rfl, .refl, Nat.le_refl _, h⟩
theorem AdvT.refl (h : Known e u) : AdvT rd wr e e [] u u := ⟨.refl h, rfl, rfl⟩

theorem Adv.trans {is js : List VInstr} (h : Adv rd wr e e' is u u') (h' : Adv rd wr e' e'' js u' u'') :
    Adv rd wr e e'' (is ++ js) u u'' :=
  ⟨Runs.block _ _ _ _ _ h.run h'.run, h'.m.trans h.m, h.ext.trans h'.ext h.n, Nat.le_trans h.n h'.n, h'.good⟩

theorem AdvT.trans {is js : List VInstr} (h : AdvT rd wr e e' is u u') (h' : AdvT rd wr e' e'' js u' u'') :
    AdvT rd wr e e'' (is ++ js) u u'' := ⟨h.toAdv.trans h'.toAdv, h'.x.trans h.x, h'.v.trans h.v⟩

theorem AdvT.map {is : List VInstr} (h : AdvT rd wr e e' is u u') (hm : Map e s u) : Map e' s u' :=
  hm.up h.n h.x h.v h.ext h.m

theorem AdvT.tab {is : List VInstr} (h : AdvT rd wr e e' is u u') (hm : Tab e) : Tab e' := hm.up h.n h.x h.v

theorem run_one {i : VInstr} (h : i.Ok rd wr u) : Runs rd wr (block [i]) u (i.exec u) := .seq (.ins h) .skip

theorem ext_set {a : BitVec 64} (h : n ≤ n') : Ext n u { u with x := upd u.x (.new n') a } :=
  fun _ hr => ⟨upd_ne _ _ (below_ne hr h), rfl⟩

theorem ext_vset {a : BitVec W} (h : n ≤ n') : Ext n u { u with v := upd u.v (.new n') a } :=
  fun _ hr => ⟨rfl, upd_ne _ _ (below_ne hr h)⟩

/-- A definition without an entry in the table. -/
theorem setX (hg : Known e u) {r : Rhs VR} (ho : r.Ok rd wr u) :
    AdvT rd wr e { e with n := e.n + 1 } [.set (.new e.n) r] u { u with x := upd u.x (.new e.n) (r.eval u) } :=
  have hx := ext_set (Nat.le_refl _)
  ⟨⟨run_one ho, rfl, hx, Nat.le_succ _, (hg.ext hx).up (Nat.le_succ _) rfl rfl⟩, rfl, rfl⟩

theorem setV (hg : Known e u) {r : VRhs VR} (ho : r.Ok rd wr u) :
    AdvT rd wr e { e with n := e.n + 1 } [.vset (.new e.n) r] u { u with v := upd u.v (.new e.n) (r.eval u) } :=
  have hx := ext_vset (Nat.le_refl _)
  ⟨⟨run_one ho, rfl, hx, Nat.le_succ _, (hg.ext hx).up (Nat.le_succ _) rfl rfl⟩, rfl, rfl⟩

theorem newX (hg : Known e u) {r : Rhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    AdvT rd wr e { e with n := e.n + 1, fx := (.new e.n, r) :: e.fx } [.set (.new e.n) r] u
      { u with x := upd u.x (.new e.n) (r.eval u) } := by
  have h := setX (rd := rd) (wr := wr) hg (r := r) (Rhs.pure_ok hp)
  refine ⟨⟨h.run, h.m, h.ext, h.n, fun p hq => ?_, h.good.fv⟩, rfl, rfl⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨Nat.lt_succ_self _, hl.mono (Nat.le_succ _), hp, by rw [h.ext.rhs hl hp]; exact upd_same _ _ _⟩
  · exact h.good.fx p hq

theorem newV (hg : Known e u) {r : VRhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    AdvT rd wr e { e with n := e.n + 1, fv := (.new e.n, r) :: e.fv } [.vset (.new e.n) r] u
      { u with v := upd u.v (.new e.n) (r.eval u) } := by
  have h := setV (rd := rd) (wr := wr) hg (r := r) (VRhs.pure_ok hp)
  refine ⟨⟨h.run, h.m, h.ext, h.n, h.good.fx, fun p hq => ?_⟩, rfl, rfl⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨Nat.lt_succ_self _, hl.mono (Nat.le_succ _), hp, by rw [h.ext.vrhs hl hp]; exact upd_same _ _ _⟩
  · exact h.good.fv p hq

theorem findX {r : Rhs VR} {p : VR × Rhs VR} (hg : Known e u) (h : e.fx.find? (·.2 == r) = some p) :
    Below e.n p.1 ∧ u.x p.1 = r.eval u := by
  have h1 := hg.fx p (List.mem_of_find?_eq_some h)
  have h2 : p.2 = r := eq_of_beq (List.find?_some h :)
  exact ⟨h1.1, h2 ▸ h1.2.2.2⟩

theorem numX_ok (hg : Known e u) {r : Rhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    ∃ u', AdvT rd wr e (numX e r).2.2 (numX e r).1 u u' ∧ Under (numX e r).2.2.n (numX e r).2.1.uses ∧
      (numX e r).2.1.eval u' = r.eval u := by
  by_cases h : ∃ a, r = .opd a
  · obtain ⟨a, rfl⟩ := h
    exact ⟨u, .refl hg, hl, rfl⟩
  · have e1 : numX e r = match e.fx.find? (·.2 == r) with
        | some p => ([], .reg p.1, e)
        | none => ([.set (.new e.n) r], .reg (.new e.n), { e with n := e.n + 1, fx := (.new e.n, r) :: e.fx }) := by
      cases r <;> first | rfl | exact absurd ⟨_, rfl⟩ h
    rw [e1]
    split
    · next p hf =>
      have := findX hg hf
      exact ⟨u, .refl hg, by simpa [Opd.uses] using this.1, this.2⟩
    · exact ⟨_, newX hg hl hp, by simp [Opd.uses, Below], upd_same _ _ _⟩

theorem numV_ok (hg : Known e u) {r : VRhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    ∃ u', AdvT rd wr e (numV e r).2.2 (numV e r).1 u u' ∧ Below (numV e r).2.2.n (numV e r).2.1 ∧
      u'.v (numV e r).2.1 = r.eval u := by
  by_cases h : ∃ a, r = .mov a
  · obtain ⟨a, rfl⟩ := h
    have ha : Below e.n a := by simpa [VRhs.uses] using hl
    exact ⟨u, .refl hg, ha, rfl⟩
  · have e1 : numV e r = match e.fv.find? (·.2 == r) with
        | some p => ([], p.1, e)
        | none => ([.vset (.new e.n) r], .new e.n, { e with n := e.n + 1, fv := (.new e.n, r) :: e.fv }) := by
      cases r <;> first | rfl | exact absurd ⟨_, rfl⟩ h
    rw [e1]
    split
    · next p hf =>
      have h1 := hg.fv p (List.mem_of_find?_eq_some hf)
      have h2 : p.2 = r := eq_of_beq (List.find?_some hf :)
      exact ⟨u, .refl hg, h1.1, h2 ▸ h1.2.2.2⟩
    · exact ⟨_, newV hg hl hp, Nat.lt_succ_self _, upd_same _ _ _⟩

theorem numK_ok (hg : Known e u) (v : BitVec 64) : ∃ u', AdvT rd wr e (numK e v).2 (numK e v).1 u u' := by
  rw [numK]
  split
  · exact ⟨u, .refl hg⟩
  · exact ⟨_, newX hg (by simp [Rhs.uses, Opd.uses]) rfl⟩

theorem constants_ok (vs : List (BitVec 64)) : ∀ {e : Env W} {u : MSt W VR}, Known e u →
    ∃ u', AdvT rd wr e (constants e vs).2 (constants e vs).1 u u' := by
  induction vs with
  | nil => exact fun h => ⟨_, .refl h⟩
  | cons v vs ih =>
    intro e u h
    obtain ⟨u1, h1⟩ := numK_ok h v
    obtain ⟨u2, h2⟩ := ih h1.good
    exact ⟨u2, h1.trans h2⟩

/-! ## Constants in registers -/

theorem pool_ok (hg : Known e u) {a : VOpd} (hl : Under e.n a.uses) :
    Under e.n (e.pool a).uses ∧ (e.pool a).eval u = a.eval u := by
  cases a with
  | reg r => exact ⟨hl, rfl⟩
  | imm v =>
    rw [Env.pool]
    cases h : e.fx.find? (·.2 == .opd (.imm v)) with
    | none => exact ⟨hl, rfl⟩
    | some p =>
      have := findX hg h
      exact ⟨by simpa [Opd.uses] using this.1, this.2⟩

theorem poolBin_ok (hg : Known e u) {op : BinOp} {a : VOpd} (hl : Under e.n a.uses) :
    Under e.n (e.poolBin op a).uses ∧ (e.poolBin op a).eval u = a.eval u := by
  rw [Env.poolBin]
  split
  · exact ⟨hl, rfl⟩
  · exact pool_ok hg hl

theorem poolC_ok (hg : Known e u) {c : Cond VR} (hl : Under e.n c.uses) :
    Under e.n (e.poolC c).uses ∧ (e.poolC c).eval u = c.eval u := by
  simp only [Cond.uses, under_append] at hl
  have h1 := pool_ok hg hl.1
  have h2 := poolBin_ok (op := .sub) hg hl.2
  exact ⟨by simp only [Env.poolC, Cond.uses, under_append]; exact ⟨h1.1, h2.1⟩, by simp only [Env.poolC, Cond.eval, h1.2, h2.2]⟩

theorem poolR_ok (hg : Known e u) {r : Rhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    Under e.n (e.poolR r).uses ∧ (e.poolR r).pure = true ∧ (e.poolR r).eval u = r.eval u := by
  cases r <;> try exact ⟨hl, hp, rfl⟩
  all_goals simp only [Rhs.uses, under_append] at hl
  · have h1 := pool_ok hg hl.1
    have h2 := poolBin_ok (op := ‹BinOp›) hg hl.2
    exact ⟨by simp only [Env.poolR, Rhs.uses, under_append]; exact ⟨h1.1, h2.1⟩, rfl, by simp only [Env.poolR, Rhs.eval, h1.2, h2.2]⟩
  · have h1 := poolC_ok hg hl
    exact ⟨h1.1, rfl, by simp only [Env.poolR, Rhs.eval, h1.2]⟩
  · have h1 := poolC_ok hg hl.1
    have h2 := pool_ok hg hl.2.1
    have h3 := pool_ok hg hl.2.2
    exact ⟨by simp only [Env.poolR, Rhs.uses, under_append]; exact ⟨h1.1, h2.1, h3.1⟩, rfl,
      by simp only [Env.poolR, Rhs.eval, h1.2, h2.2, h3.2]⟩
  · have h1 := pool_ok hg hl.1
    have h2 := pool_ok hg hl.2
    exact ⟨by simp only [Env.poolR, Rhs.uses, under_append]; exact ⟨h1.1, h2.1⟩, rfl, by simp only [Env.poolR, Rhs.eval, h1.2, h2.2]⟩

/-! ## Simpler forms -/

theorem pow2_ok {v : BitVec 64} {k : Nat} (h : pow2 v = some k) : k < 64 ∧ v = BitVec.ofNat 64 (2 ^ k) := by
  rw [pow2] at h
  split at h
  · next hv =>
    cases h
    refine ⟨(Nat.log2_lt fun e => hv.2 (BitVec.eq_of_toNat_eq e)).2 v.isLt, hv.1⟩
  · cases h

theorem mul_pow (x : BitVec 64) {k : Nat} (h : k < 64) : x * BitVec.ofNat 64 (2 ^ k) = x <<< ((BitVec.ofNat 64 k).toNat % 64) := by
  have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem div_pow (x : BitVec 64) {k : Nat} (h : k < 64) : x / BitVec.ofNat 64 (2 ^ k) = x >>> ((BitVec.ofNat 64 k).toNat % 64) := by
  have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem simpBin_ok {op : BinOp} {a b : VOpd} (ha : Under n a.uses) (hb : Under n b.uses) :
    Under n (simpBin op a b).uses ∧ (simpBin op a b).pure = true ∧ (simpBin op a b).eval u = op.eval (a.eval u) (b.eval u) := by
  unfold simpBin
  split
  · exact ⟨under_nil, rfl, rfl⟩
  · exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨hb, ha⟩, rfl, BitVec.add_comm _ _⟩
  · rename_i a b
    cases h : pow2 a with
    | none => exact ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨hb, ha⟩, rfl, BitVec.mul_comm _ _⟩
    | some k =>
      obtain ⟨h1, h2⟩ := pow2_ok h
      refine ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨hb, under_nil⟩, rfl, ?_⟩
      simp only [Option.elim, Rhs.eval, Opd.eval, BinOp.eval]
      rw [BitVec.mul_comm, h2, mul_pow _ h1]
  · rename_i a b _
    cases h : pow2 b with
    | none => exact ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨ha, hb⟩, rfl, rfl⟩
    | some k =>
      obtain ⟨h1, h2⟩ := pow2_ok h
      refine ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨ha, under_nil⟩, rfl, ?_⟩
      simp only [Option.elim, Rhs.eval, Opd.eval, BinOp.eval]
      rw [h2, mul_pow _ h1]
  · rename_i a b _
    cases h : pow2 b with
    | none => exact ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨ha, hb⟩, rfl, rfl⟩
    | some k =>
      obtain ⟨h1, h2⟩ := pow2_ok h
      refine ⟨by simp only [Option.elim, Rhs.uses, under_append]; exact ⟨ha, under_nil⟩, rfl, ?_⟩
      simp only [Option.elim, Rhs.eval, Opd.eval, BinOp.eval]
      rw [h2, div_pow _ h1]
  · exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨ha, hb⟩, rfl, rfl⟩

theorem mem_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (c, d) :: l, h => by
    rw [List.lookup] at h
    split at h
    · next e => cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lookup h)

theorem scaled_ok (hg : Known e u) {b c : VOpd} {k : Nat} (h : e.scaled b = some (k, c)) :
    Under e.n c.uses ∧ b.eval u = c.eval u <<< k := by
  unfold Env.scaled at h
  split at h
  · split at h
    · next hf =>
      split at h
      · next hk =>
        cases h
        have := hg.fx _ (mem_lookup hf)
        simp only [Rhs.uses, under_append] at this
        refine ⟨this.2.1.1, this.2.2.2.trans ?_⟩
        simp only [Rhs.eval, Opd.eval, BinOp.eval]
        rw [Nat.mod_eq_of_lt (by omega)]
      · cases h
    · cases h
  · cases h

/-! ## Counting -/

theorem laneAt_ext {k m i : Nat} (hk : k = 32 ∨ k = 64) (hi : i < 128 / k) (hm : m * (k / 8) < 16) (p q : BitVec 128) :
    laneAt k (((q ++ p) >>> (8 * (m * (k / 8)))).setWidth 128) i =
      if i + m < 128 / k then laneAt k p (i + m) else laneAt k q (i + m - 128 / k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [laneAt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  rcases hk with rfl | rfl
  · by_cases h : i + m < 128 / 32
    · rw [ite_eq_left h, BitVec.getLsbD_extractLsb', decide_eq_true hj, decide_eq_true (show i * 32 + j < 128 by omega),
        ite_eq_left (show 8 * (m * (32 / 8)) + (i * 32 + j) < 128 by omega)]
      simp only [Bool.true_and]
      exact congrArg (BitVec.getLsbD _) (by omega)
    · rw [ite_eq_right h, BitVec.getLsbD_extractLsb', decide_eq_true hj, decide_eq_true (show i * 32 + j < 128 by omega),
        ite_eq_right (show ¬ 8 * (m * (32 / 8)) + (i * 32 + j) < 128 by omega)]
      simp only [Bool.true_and]
      exact congrArg (BitVec.getLsbD _) (by omega)
  · by_cases h : i + m < 128 / 64
    · rw [ite_eq_left h, BitVec.getLsbD_extractLsb', decide_eq_true hj, decide_eq_true (show i * 64 + j < 128 by omega),
        ite_eq_left (show 8 * (m * (64 / 8)) + (i * 64 + j) < 128 by omega)]
      simp only [Bool.true_and]
      exact congrArg (BitVec.getLsbD _) (by omega)
    · rw [ite_eq_right h, BitVec.getLsbD_extractLsb', decide_eq_true hj, decide_eq_true (show i * 64 + j < 128 by omega),
        ite_eq_right (show ¬ 8 * (m * (64 / 8)) + (i * 64 + j) < 128 by omega)]
      simp only [Bool.true_and]
      exact congrArg (BitVec.getLsbD _) (by omega)

def total {k : Nat} (l : List (BitVec k)) : BitVec k := l.foldr (· + ·) 0

theorem total_append {k : Nat} (a b : List (BitVec k)) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => exact (BitVec.zero_add _).symm
  | cons x a ih => rw [List.cons_append, total, List.foldr_cons, ← total, ih, ← BitVec.add_assoc]; rfl

/-- Lane `i` of `a` is the sum of the lanes that `addends` lists. -/
theorem addends_ok {e : Env 128} {u : MSt 128 VR} (hg : Known e u) {k : Nat} (hk : k = 32 ∨ k = 64) : ∀ f a i, Below e.n a → i < 128 / k →
    (∀ p ∈ e.addends k f a i, Below e.n p.1) ∧
      laneAt k (u.v a) i = total ((e.addends k f a i).map fun p => laneAt k (u.v p.1) p.2) := by
  have one : ∀ a i, Below e.n a → (∀ p ∈ [(a, i)], Below e.n p.1) ∧
      laneAt k (u.v a) i = total ([(a, i)].map fun p => laneAt k (u.v p.1) p.2) := fun a i ha =>
    ⟨by simpa using ha, (BitVec.add_zero _).symm⟩
  intro f
  induction f with
  | zero => exact fun a i ha _ => one a i ha
  | succ f ih =>
    intro a i ha hi
    rw [Env.addends]
    split
    · next hf =>
      have h := hg.fv _ (mem_lookup hf)
      simp only [VRhs.uses, under_cons, under_nil, and_true] at h
      split
      · next hk' =>
        subst hk'
        have h1 := ih _ i h.2.1.1 hi
        have h2 := ih _ i h.2.1.2 hi
        refine ⟨fun p hp => (List.mem_append.1 hp).elim (h1.1 p) (h2.1 p), ?_⟩
        rw [List.map_append, total_append, ← h1.2, ← h2.2, h.2.2.2, VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega)]
        rfl
      · exact one a i ha
    · next m p q hf =>
      have h := hg.fv _ (mem_lookup hf)
      simp only [VRhs.uses, under_cons, under_nil, and_true] at h
      split
      · next hm =>
        have hm' : m / (k / 8) * (k / 8) = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm.1)
        have hl := laneAt_ext hk hi (m := m / (k / 8)) (by omega) (u.v p) (u.v q)
        rw [hm'] at hl
        rw [h.2.2.2, VRhs.eval, hl]
        split
        · next hi' => exact ih _ _ h.2.1.1 hi'
        · next hi' =>
          refine ih _ _ h.2.1.2 ?_
          have : m / (k / 8) < 128 / k := by rcases hk with rfl | rfl <;> omega
          omega
      · exact one a i ha
    · exact one a i ha

theorem count_sum {k : Nat} (hk : k = 32 ∨ k = 64) (c : BitVec 128) :
    (total ((List.range (128 / k)).map fun j => (kept k c (vec k fun _ => 1)).getD j 0)).setWidth 64 =
      BitVec.ofNat 64 (kept k c c).length := by
  have h1 : ∀ i, i < 128 / k → laneAt k (vec (W := 128) k fun _ => (1 : BitVec k)) i = 1 := fun i hi =>
    laneAt_vec _ (by rcases hk with rfl | rfl <;> omega)
  rcases hk with rfl | rfl
  · have := h1 0 (by omega); have := h1 1 (by omega); have := h1 2 (by omega); have := h1 3 (by omega)
    simp only [kept, show List.range (128 / 32) = [0, 1, 2, 3] from rfl, List.filterMap_cons, List.filterMap_nil, *]
    by_cases e0 : laneAt 32 c 0 = 0 <;> by_cases e1 : laneAt 32 c 1 = 0 <;> by_cases e2 : laneAt 32 c 2 = 0 <;>
      by_cases e3 : laneAt 32 c 3 = 0 <;> simp only [e0, e1, e2, e3, ite_true, ite_false] <;> rfl
  · have := h1 0 (by omega); have := h1 1 (by omega)
    simp only [kept, show List.range (128 / 64) = [0, 1] from rfl, List.filterMap_cons, List.filterMap_nil, *]
    by_cases e0 : laneAt 64 c 0 = 0 <;> by_cases e1 : laneAt 64 c 1 = 0 <;>
      simp only [e0, e1, ite_true, ite_false] <;> rfl

theorem count_marks {k : Nat} (hk : k = 32 ∨ k = 64) (c : BitVec 128) :
    (total ((List.range (128 / k)).map fun j => if laneAt k c j = 0 then (0 : BitVec k) else 1)).setWidth 64 =
      BitVec.ofNat 64 (kept k c c).length := by
  rcases hk with rfl | rfl
  · simp only [kept, show List.range (128 / 32) = [0, 1, 2, 3] from rfl, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil]
    by_cases e0 : laneAt 32 c 0 = 0 <;> by_cases e1 : laneAt 32 c 1 = 0 <;> by_cases e2 : laneAt 32 c 2 = 0 <;>
      by_cases e3 : laneAt 32 c 3 = 0 <;> simp only [e0, e1, e2, e3, ite_true, ite_false] <;> rfl
  · simp only [kept, show List.range (128 / 64) = [0, 1] from rfl, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil]
    by_cases e0 : laneAt 64 c 0 = 0 <;> by_cases e1 : laneAt 64 c 1 = 0 <;>
      simp only [e0, e1, ite_true, ite_false] <;> rfl

/-- The sum of all lanes, in any order. -/
theorem count_perm {k : Nat} {v : VR → BitVec 128} {z : VR} {g : Nat → BitVec k} {l : List (VR × Nat)}
    (hz : l.all (·.1 == z) = true) (hp : (l.map (·.2)).isPerm (List.range (128 / k)) = true)
    (hv : ∀ j, j < 128 / k → laneAt k (v z) j = g j) :
    total (l.map fun p => laneAt k (v p.1) p.2) = total ((List.range (128 / k)).map g) := by
  have e1 : l.map (fun p => laneAt k (v p.1) p.2) = (l.map (·.2)).map (laneAt k (v z)) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    rw [eq_of_beq (List.all_eq_true.1 hz p hp)]; rfl
  have e2 : (List.range (128 / k)).map (laneAt k (v z)) = (List.range (128 / k)).map g :=
    List.map_congr_left fun j hj => hv j (List.mem_range.1 hj)
  rw [← e2, e1]
  refine ((List.isPerm_iff.1 hp).map _).foldr_eq' (fun x _ y _ z => ?_) _
  rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm x y]

theorem mask_eq_zero {k : Nat} (hk : 0 < k) (b : Bool) : mask k b = 0 ↔ b = false := by
  cases b
  · simp [mask]
  · refine ⟨fun e => ?_, nofun⟩
    have := congrArg (·.getLsbD 0) e
    simp [mask, hk] at this

theorem nameV_ok (hg : Known e u) {r : VRhs VR} {c : VR} (h : e.nameV r = some c) : Below e.n c ∧ u.v c = r.eval u := by
  simp only [Env.nameV, Option.map_eq_some_iff] at h
  obtain ⟨p, h, rfl⟩ := h
  have h1 := hg.fv _ (List.mem_of_find?_eq_some h)
  have h2 : p.2 = r := by simpa using List.find?_some h
  exact ⟨h1.1, h2 ▸ h1.2.2.2⟩

theorem test_zero {k : Nat} (hk : k = 32 ∨ k = 64) {op : CmpOp} {a b : VR} {u : MSt 128 VR} {j : Nat} (hj : j < 128 / k) :
    laneAt k ((VRhs.test k op a b).eval u) j = 0 ↔ op.eval (laneAt k (u.v a) j) (laneAt k (u.v b) j) = false := by
  rw [VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega), mask_eq_zero (by omega)]

theorem nz_zero {k : Nat} (hk : k = 32 ∨ k = 64) {a : VR} {u : MSt 128 VR} {j : Nat} (hj : j < 128 / k) :
    laneAt k ((VRhs.nz k a).eval u) j = 0 ↔ laneAt k (u.v a) j = 0 := by
  rw [VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega), mask_eq_zero (by omega), bne_eq_false_iff_eq]

theorem lane_splat {e : Env 128} {u : MSt 128 VR} (hg : Known e u) {k : Nat} (hk : k = 32 ∨ k = 64) {o : VR} {v : BitVec 64}
    (h : e.fv.lookup o = some (.splat k (.imm v))) {j : Nat} (hj : j < 128 / k) : laneAt k (u.v o) j = v.setWidth k := by
  rw [(hg.fv _ (mem_lookup h)).2.2.2, VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega)]; rfl

theorem markOf_ok {e : Env 128} {u : MSt 128 VR} (hg : Known e u) {k : Nat} (hk : k = 32 ∨ k = 64) {op : CmpOp} {x y c : VR}
    (h : e.markOf k op x y = some c) : Below e.n c ∧
      ∀ j, j < 128 / k → (laneAt k (u.v c) j = 0 ↔ op.eval (laneAt k (u.v x) j) (laneAt k (u.v y) j) = false) := by
  unfold Env.markOf at h
  split at h
  · next h1 =>
    cases h
    have h1 := nameV_ok hg h1
    exact ⟨h1.1, fun j hj => by rw [h1.2]; exact test_zero hk hj⟩
  · split at h
    · next hy =>
      obtain ⟨rfl, hy⟩ := hy
      have key : ∀ j, j < 128 / k → (CmpOp.ne.eval (laneAt k (u.v x) j) (laneAt k (u.v y) j) = false ↔ laneAt k (u.v x) j = 0) :=
        fun j hj => by
          rw [lane_splat hg hk hy hj]
          simp [CmpOp.eval]
      have nz : e.nameV (.nz k x) = some c → Below e.n c ∧
          ∀ j, j < 128 / k → (laneAt k (u.v c) j = 0 ↔ CmpOp.ne.eval (laneAt k (u.v x) j) (laneAt k (u.v y) j) = false) := fun h => by
        have h := nameV_ok hg h
        exact ⟨h.1, fun j hj => by rw [h.2, nz_zero hk hj, key j hj]⟩
      split at h
      · next hx =>
        split at h
        · next hk' =>
          subst hk'
          have h := nameV_ok hg h
          refine ⟨h.1, fun j hj => ?_⟩
          rw [h.2, test_zero hk hj, key j hj, (hg.fv _ (mem_lookup hx)).2.2.2, VRhs.eval,
            laneAt_vec _ (by rcases hk with rfl | rfl <;> omega), mask_eq_zero (by omega)]
        · exact nz h
      · exact nz h
    · cases h

/-- A blend of ones and zeros has 1 in the lanes that `c` marks. -/
theorem lane_blend {k j : Nat} (hk : k = 32 ∨ k = 64) (hj : j < 128 / k) {u : MSt 128 VR} {m a b c : VR} {p : Bool}
    (ha : laneAt k (u.v a) j = (1 : BitVec 64).setWidth k) (hb : laneAt k (u.v b) j = (0 : BitVec 64).setWidth k)
    (hm : laneAt k (u.v m) j = mask k p) (hc : laneAt k (u.v c) j = 0 ↔ p = false) :
    laneAt k ((VRhs.blend m a b).eval u) j = if laneAt k (u.v c) j = 0 then 0 else 1 := by
  rw [VRhs.eval, blend_lane (by rcases hk with rfl | rfl <;> omega) _ _ _ hm, ha, hb]
  cases p with
  | false =>
    simp only [hc.2 rfl, ite_true, Bool.false_eq_true, ite_false]
    rcases hk with rfl | rfl <;> rfl
  | true =>
    have h0 : ¬ laneAt k (u.v c) j = 0 := fun h => by cases hc.1 h
    simp only [h0, ite_true, ite_false]
    rcases hk with rfl | rfl <;> rfl

theorem countOf_ok (hg : Known e u) {k i : Nat} {a c : VR} (ha : Below e.n a) (h : e.countOf k i a = some c) :
    Below e.n c ∧ (laneAt k (u.v a) i).setWidth 64 = BitVec.ofNat 64 (kept k (u.v c) (u.v c)).length := by
  simp only [Env.countOf] at h
  generalize hl : e.addends k 4 a i = l at h
  split at h
  · cases h
  · next z _ _ =>
    split at h
    · next hc =>
      obtain ⟨⟨-, rfl⟩, hk, hi, hz, hp⟩ := hc
      split at h
      · next k' c' o hf =>
        split at h
        · next h1 =>
          cases h
          obtain ⟨rfl, ho⟩ := h1
          have h3 := hg.fv _ (mem_lookup hf)
          have h4 := hg.fv _ (mem_lookup ho)
          simp only [VRhs.uses, under_cons, under_nil, and_true] at h3
          refine ⟨h3.2.1.1, ?_⟩
          have h2 := (addends_ok hg hk 4 a i ha hi).2
          rw [hl] at h2
          rw [h2]
          rw [count_perm hz hp (g := fun j => (kept k' (u.v c) (vec k' fun _ => 1)).getD j 0) fun j hj => ?_, count_sum hk]
          have e3 : u.v o = vec k' fun _ => 1 := by
            rw [h4.2.2.2]
            rcases hk with rfl | rfl <;> rfl
          rw [h3.2.2.2, VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega), e3]
        · cases h
      · next b o w hf =>
        split at h
        · next h1 =>
          obtain ⟨ho, hw⟩ := h1
          split at h
          · next k' op x y hb =>
            split at h
            · next hk' =>
              subst hk'
              have hm := markOf_ok hg hk h
              refine ⟨hm.1, ?_⟩
              have h2 := (addends_ok hg hk 4 a i ha hi).2
              rw [hl] at h2
              have hv : ∀ j, j < 128 / k' → laneAt k' (u.v z) j = if laneAt k' (u.v c) j = 0 then 0 else 1 := fun j hj => by
                have h1 := lane_splat hg hk ho hj
                have h0 := lane_splat hg hk hw hj
                have h3 : laneAt k' (u.v b) j = mask k' (op.eval (laneAt k' (u.v x) j) (laneAt k' (u.v y) j)) := by
                  rw [(hg.fv _ (mem_lookup hb)).2.2.2, VRhs.eval, laneAt_vec _ (by rcases hk with rfl | rfl <;> omega)]
                rw [(hg.fv _ (mem_lookup hf)).2.2.2]
                exact lane_blend hk hj h1 h0 h3 (hm.2 j hj)
              rw [h2, count_perm hz hp hv, count_marks hk]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem sum_ok (hg : Known e u) {a b : VOpd} (ha : Under e.n a.uses) (hb : Under e.n b.uses) :
    Under e.n (e.sum a b).uses ∧ (e.sum a b).pure = true ∧ (e.sum a b).eval u = (Rhs.bin .add a b).eval u := by
  unfold Env.sum
  split
  · rename_i r c
    split
    · next hf =>
      have := hg.fx _ (mem_lookup hf)
      simp only [Rhs.uses, under_append] at this ⊢
      refine ⟨this.2.1, rfl, ?_⟩
      simp only [Rhs.eval, Opd.eval, BinOp.eval] at this ⊢
      rw [this.2.2.2, BitVec.add_assoc]
    · exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨ha, hb⟩, rfl, rfl⟩
  · exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨ha, hb⟩, rfl, rfl⟩

theorem simp_ok (hg : Known e u) {r : Rhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    Under e.n (e.simp r).uses ∧ (e.simp r).pure = true ∧ (e.simp r).eval u = r.eval u := by
  unfold Env.simp
  split
  · rename_i op a b
    simp only [Rhs.uses, under_append] at hl
    have h := simpBin_ok (u := u) (op := op) hl.1 hl.2
    split
    · next a' b' e1 =>
      rw [e1] at h
      simp only [Rhs.uses, under_append] at h
      split
      · next h1 =>
        have h1 := scaled_ok hg h1
        exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨h.1.1, h1.1⟩, rfl,
          (congrArg (a'.eval u + ·) h1.2).symm.trans h.2.2⟩
      · next h1 =>
        have h1 := scaled_ok hg h1
        exact ⟨by simp only [Rhs.uses, under_append]; exact ⟨h.1.2, h1.1⟩, rfl,
          (congrArg (b'.eval u + ·) h1.2).symm.trans ((BitVec.add_comm _ _).trans h.2.2)⟩
      · have h1 := sum_ok hg h.1.1 h.1.2
        exact ⟨h1.1, h1.2.1, h1.2.2.trans h.2.2⟩
    · exact h
  · exact ⟨under_nil, rfl, rfl⟩
  · rename_i k i a
    cases h : e.countOf k i a with
    | none => exact ⟨hl, hp, rfl⟩
    | some c =>
      have := countOf_ok hg (by simpa [Rhs.uses] using hl) h
      exact ⟨by simpa [Rhs.uses] using this.1, rfl, this.2.symm⟩
  · exact ⟨hl, hp, rfl⟩

/-! ## Single instructions -/

theorem optX_ok (hg : Known e u) {r : Rhs VR} (hl : Under e.n r.uses) (hp : r.pure = true) :
    ∃ u', AdvT rd wr e (numX e (e.poolR (e.simp r))).2.2 (numX e (e.poolR (e.simp r))).1 u u' ∧
      Under (numX e (e.poolR (e.simp r))).2.2.n (numX e (e.poolR (e.simp r))).2.1.uses ∧
        (numX e (e.poolR (e.simp r))).2.1.eval u' = r.eval u := by
  have h1 := simp_ok hg hl hp
  have h2 := poolR_ok hg h1.1 h1.2.1
  rw [← h1.2.2, ← h2.2.2]
  exact numX_ok hg h2.1 h2.2.1

theorem filterMap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem kept_congr {k : Nat} {c c' a : BitVec W} (h : ∀ i, i < W / k → (laneAt k c i = 0 ↔ laneAt k c' i = 0)) :
    kept k c a = kept k c' a := by
  refine filterMap_congr fun i hi => ?_
  simp only [h i (List.mem_range.1 hi)]

theorem maskOf_ok (hg : Known e u) {k : Nat} {c : VR} (hc : Below e.n c) :
    ∃ u', AdvT rd wr e (maskOf e k c).2.2 (maskOf e k c).1 u u' ∧ Below (maskOf e k c).2.2.n (maskOf e k c).2.1 ∧
      ∀ i, i < W / k → (laneAt k (u'.v (maskOf e k c).2.1) i = 0 ↔ laneAt k (u.v c) i = 0) := by
  have nz : ∃ u', AdvT rd wr e (numV e (.nz k c)).2.2 (numV e (.nz k c)).1 u u' ∧
      Below (numV e (.nz k c)).2.2.n (numV e (.nz k c)).2.1 ∧
      ∀ i, i < W / k → (laneAt k (u'.v (numV e (.nz k c)).2.1) i = 0 ↔ laneAt k (u.v c) i = 0) := by
    obtain ⟨u', h1, h2, h3⟩ := numV_ok (rd := rd) (wr := wr) hg (r := .nz k c) (by simpa [VRhs.uses] using hc) rfl
    refine ⟨u', h1, h2, fun i hi => ?_⟩
    have hk : 0 < k := Nat.pos_of_ne_zero fun e => by subst e; simp at hi
    rw [h3, VRhs.eval, laneAt_vec _ ((Nat.le_div_iff_mul_le hk).1 hi), mask_eq_zero hk]
    simp
  unfold maskOf
  split
  · split
    · next k' op a b hf =>
      split
      · next hk =>
        subst hk
        have h := hg.fv _ (mem_lookup hf)
        obtain ⟨u', h1, h2, h3⟩ := numV_ok (rd := rd) (wr := wr) hg (r := .test k' op a b) h.2.1 rfl
        exact ⟨u', h1, h2, fun i _ => by rw [h3, h.2.2.2]; rfl⟩
      · exact nz
    · exact nz
  · exact ⟨u, .refl hg, hc, fun _ _ => .rfl⟩

/-- Half `i % 2` of the lane `i / 2` of 64 bits. -/
theorem lane_half (v : BitVec W) (i : Nat) : laneAt 32 v i = (laneAt 64 v (i / 2)).extractLsb' (32 * (i % 2)) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [laneAt, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [show i / 2 * 64 + (32 * (i % 2) + j) = i * 32 + j by omega, decide_eq_true (show 32 * (i % 2) + j < 64 by omega),
    Bool.true_and]

theorem half_mul (x v : BitVec 64) (hv : v.toNat < 2 ^ 32) {h : Nat} (hh : h < 2) :
    x.extractLsb' (32 * h) 32 * v.extractLsb' (32 * h) 32 = ((x * v) &&& 0xffffffff#64).extractLsb' (32 * h) 32 := by
  apply BitVec.eq_of_toNat_eq
  have hm : ((x * v) &&& 0xffffffff#64).toNat = x.toNat * v.toNat % 2 ^ 64 % 2 ^ 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_mul]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  rw [BitVec.toNat_mul, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hm]
  simp only [Nat.shiftRight_eq_div_pow]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [show 2 ^ (32 * 0) = 1 from rfl, Nat.div_one, Nat.div_one, Nat.div_one, ← Nat.mul_mod, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  · rw [show 2 ^ (32 * 1) = 2 ^ 32 from rfl, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))]
    simp

theorem lowMul_ok (hg : Known e u) {k : Nat} {a m x c : VR} (h : e.lowMul k a m = some (x, c)) :
    Below e.n x ∧ Below e.n c ∧ (VRhs.bin 32 .mul x c).eval u = (VRhs.bin k .and_ a m).eval u := by
  unfold Env.lowMul at h
  split at h
  · next k' x' c' k2 l ha hm =>
    split at h
    · next k3 v hc =>
      split at h
      · next hs =>
        obtain ⟨-, hW, rfl, rfl, rfl, rfl, rfl, hv⟩ := hs
        cases h
        subst hW
        have A := hg.fv _ (mem_lookup ha)
        have M := hg.fv _ (mem_lookup hm)
        have C := hg.fv _ (mem_lookup hc)
        have hu := A.2.1
        simp only [VRhs.uses, under_cons, under_nil, and_true] at hu
        refine ⟨hu.1, hu.2, lanes_ext (k := 32) (n := 4) (by decide) fun i hi => ?_⟩
        rw [VRhs.eval, laneAt_vec _ (by omega), lane_half _ i, lane_half _ i, lane_half (VRhs.eval _ _) i, VRhs.eval,
          laneAt_vec _ (by omega), A.2.2.2, M.2.2.2, C.2.2.2]
        simp only [VRhs.eval]
        rw [laneAt_vec _ (by omega), laneAt_vec _ (by omega), laneAt_vec _ (by omega), C.2.2.2, VRhs.eval, laneAt_vec _ (by omega)]
        simp only [Opd.eval, BitVec.setWidth_eq, VBin.eval]
        exact half_mul _ v hv (Nat.mod_lt _ (by decide))
      · cases h
    · cases h
  · cases h

theorem optV_ok (hg : Known e u) {r : VRhs VR} (hl : Under e.n (e.vrhs r).uses) (hp : (e.vrhs r).pure = true) :
    ∃ u', AdvT rd wr e (optV e r).2.2 (optV e r).1 u u' ∧ Below (optV e r).2.2.n (optV e r).2.1 ∧
      u'.v (optV e r).2.1 = (e.vrhs r).eval u := by
  unfold optV
  split
  · next k c a h =>
    rw [h] at hl
    simp only [VRhs.uses, under_cons, under_nil, and_true] at hl
    obtain ⟨u1, h1, h2, h3⟩ := maskOf_ok (rd := rd) (wr := wr) hg (k := k) hl.1
    obtain ⟨u2, g1, g2, g3⟩ := numV_ok (rd := rd) (wr := wr) h1.good (r := .compress k (maskOf e k c).2.1 a)
      (by simp only [VRhs.uses, under_cons, under_nil, and_true]; exact ⟨h2, below_mono hl.2 h1.n⟩) rfl
    refine ⟨u2, h1.trans g1, g2, g3.trans ?_⟩
    rw [VRhs.eval, h, VRhs.eval, kept_congr h3, (h1.ext _ hl.2).2]
  · next k a b h =>
    split
    · next x c hm =>
      obtain ⟨h1, h2, h3⟩ := lowMul_ok hg hm
      obtain ⟨u', g1, g2, g3⟩ := numV_ok (rd := rd) (wr := wr) hg (r := .bin 32 .mul x c)
        (by simp only [VRhs.uses, under_cons, under_nil, and_true]; exact ⟨h1, h2⟩) rfl
      exact ⟨u', g1, g2, g3.trans (h3.trans (by rw [h]))⟩
    · rw [h] at hl hp ⊢
      exact numV_ok hg hl hp
  · exact numV_ok hg hl hp

theorem base_ok (hg : Known e u) {b : VR} (hb : Under e.n (e.reg b).uses) :
    ∃ u', AdvT rd wr e (base e b).2.2 (base e b).1 u u' ∧ Below (base e b).2.2.n (base e b).2.1 ∧
      u'.x (base e b).2.1 = (e.reg b).eval u := by
  unfold base
  split
  · next q h =>
    rw [h] at hb
    exact ⟨u, .refl hg, by simpa [Opd.uses] using hb, by rw [h]; rfl⟩
  · next v h => exact ⟨_, setX hg (r := .opd (.imm v)) trivial, Nat.lt_succ_self _, by rw [h]; exact upd_same _ _ _⟩

theorem lookup_cons' {β : Type} (d r : VR) (a : β) (l : List (VR × β)) :
    ((d, a) :: l).lookup r = if r = d then some a else l.lookup r := by
  rw [List.lookup]
  split
  · next h => rw [ite_eq_left (eq_of_beq h)]
  · next h => rw [ite_eq_right fun e => by simp [e] at h]

theorem Tab.setX (h : Tab e) (d : VR) {a : VOpd} (ha : Under e.n a.uses) : Tab (W := W) { e with x := (d, a) :: e.x } := by
  refine ⟨fun r hr => ?_, h.v⟩
  simp only [Env.reg, lookup_cons']
  split
  · exact ha
  · exact h.x r hr

theorem Tab.setV (h : Tab e) (d : VR) {a : VR} (ha : Below e.n a) : Tab (W := W) { e with v := (d, a) :: e.v } := by
  refine ⟨h.x, fun r hr => ?_⟩
  simp only [Env.vec, lookup_cons']
  split
  · exact ha
  · exact h.v r hr

theorem Map.setX (h : Map e s u) (d : VR) {a : VOpd} {v : BitVec 64} (ha : Under e.n a.uses) (hv : a.eval u = v) :
    Map { e with x := (d, a) :: e.x } { s with x := upd s.x d v } u := by
  refine ⟨h.toTab.setX d ha, fun r hr => ?_, h.vs, h.m⟩
  simp only [Env.reg, lookup_cons', upd]
  split
  · exact hv
  · exact h.xs r hr

theorem Map.setV (h : Map e s u) (d : VR) {a : VR} {v : BitVec W} (ha : Below e.n a) (hv : u.v a = v) :
    Map { e with v := (d, a) :: e.v } { s with v := upd s.v d v } u := by
  refine ⟨h.toTab.setV d ha, h.xs, fun r hr => ?_, h.m⟩
  simp only [Env.vec, lookup_cons', upd]
  split
  · exact hv
  · exact h.vs r hr

/-- What one step of `opt` keeps. -/
structure Step (rd wr : BitVec 64 → Prop) (e e' : Env W) (c : Code VR) (s' u u' : MSt W VR) : Prop where
  run : Runs rd wr c u u'
  map : Map e' s' u'
  ext : Ext e.n u u'
  n : e.n ≤ e'.n
  good : Known e' u'

theorem shift_ok (hg : Known e u) (b : VR) (o : Off VR) :
    u.x (e.shift b o).1 + (e.shift b o).2.eval u = u.x b + o.eval u := by
  unfold Env.shift
  split
  · next r =>
    split
    · next i c hf =>
      split
      · next p hp =>
        have h1 := (hg.fx _ (mem_lookup hf)).2.2.2
        have h2 := (findX hg hp).2
        simp only [Rhs.eval, BinOp.eval, Opd.eval, Off.eval] at h1 h2 ⊢
        rw [h1, h2, BitVec.add_assoc, BitVec.add_comm c]
      · rfl
    · rfl
  · rfl

theorem off_ok (hg : Known e u) (hm : Map e s u) {o : Off VR} (ho : Live.old o.uses = true) :
    Under e.n (e.off o).uses ∧ (e.off o).eval u = o.eval s := by
  cases o with
  | opd o =>
    have h := pool_ok hg (hm.toTab.opd ho)
    exact ⟨h.1, h.2.trans (hm.opd ho)⟩
  | idx i k d =>
    have hi : i.old = true := by simpa [Off.uses] using ho
    have h1 := hm.x i hi
    have h2 := hm.xs i hi
    simp only [Env.off]
    split
    · next q hq =>
      rw [hq] at h1 h2
      exact ⟨by simpa [Off.uses, Opd.uses] using h1, congrArg (fun z : BitVec 64 => (z <<< k) + d) h2⟩
    · next v hq =>
      rw [hq] at h2
      exact ⟨under_nil, congrArg (fun z : BitVec 64 => (z <<< k) + d) h2⟩

theorem Ext.off (h : Ext n u u') {o : Off VR} (hl : Under n o.uses) : o.eval u' = o.eval u := by
  cases o with
  | opd a => exact h.opd hl
  | idx i k d => exact congrArg (fun z : BitVec 64 => (z <<< k) + d) (h i (by simpa [Off.uses] using hl)).1

/-- The base and the offset of an access. -/
theorem access_ok (hg : Known e u) (hm : Map e s u) {b : VR} {o : Off VR} (hb : b.old = true) (ho : Live.old o.uses = true) :
    ∃ u', AdvT rd wr e (access e b o).2.2 (access e b o).1 u u' ∧
      u'.x (access e b o).2.1.1 + (access e b o).2.1.2.eval u' = s.x b + o.eval s := by
  obtain ⟨u1, h1, h2, h3⟩ := base_ok (rd := rd) (wr := wr) hg (hm.x b hb)
  have h4 := off_ok hg hm ho
  exact ⟨u1, h1, (shift_ok h1.good _ _).trans (by rw [h3, hm.xs b hb, h1.ext.off h4.1, h4.2])⟩

theorem store_ok {is : List VInstr} {i : VInstr} {m : FlatMem} (h : AdvT rd wr e e' is u u') (hm : Map e s u) (hi : i.Ok rd wr u')
    (hx : i.exec u' = { u' with m := m }) :
    Step rd wr e e' (block (is ++ [i])) { s with m := m } u { u' with m := m } := by
  have h1 : Ext e'.n u' { u' with m := m } := fun _ _ => ⟨rfl, rfl⟩
  have h2 := h.map hm
  refine ⟨Runs.block _ _ _ _ _ h.run (hx ▸ run_one hi), ⟨h2.toTab, h2.xs, h2.vs, rfl⟩, h.ext.trans h1 h.n, h.n, h.good.ext h1⟩

theorem optIns_ok (hg : Known e u) (hm : Map e s u) {i : VInstr} (ho : (Code.ins i).old = true) (hi : i.Ok rd wr s) :
    ∃ u', Step rd wr e (optIns e i).2 (block (optIns e i).1) (i.exec s) u u' := by
  unfold optIns
  split
  · next d w b o =>
    simp only [Code.old, Rhs.uses, old_cons, Bool.and_eq_true] at ho
    obtain ⟨u1, h1, h2⟩ := access_ok (rd := rd) (wr := wr) hg hm ho.2.1 ho.2.2
    have h3 := setX (rd := rd) (wr := wr) h1.good (r := .load w (access e b o).2.1.1 (access e b o).2.1.2)
      (by simp only [Rhs.Ok, h2]; exact hi)
    have h4 := h1.trans h3
    refine ⟨_, h4.run, (h4.map hm).setX d (by simp [Opd.uses, Below]) ?_, h4.ext, h4.n, h4.good.up (Nat.le_refl _) rfl rfl⟩
    exact (upd_same _ _ _).trans (by simp only [Rhs.eval, h2]; rw [h1.m, hm.m])
  · next d r hr =>
    simp only [Code.old, Bool.and_eq_true] at ho
    have hp : r.pure = true := by cases r <;> first | rfl | exact absurd rfl (hr _ _ _)
    have h1 := hm.toTab.rhs ho.2 hp
    obtain ⟨u1, h2, h3, h4⟩ := optX_ok (rd := rd) (wr := wr) hg h1.1 h1.2
    exact ⟨u1, h2.run, (h2.map hm).setX d h3 (h4.trans (hm.rhs ho.2 hp)), h2.ext, h2.n, h2.good.up (Nat.le_refl _) rfl rfl⟩
  · next w b o a =>
    simp only [Code.old, Bool.and_eq_true, old_append] at ho
    obtain ⟨u1, h1, h2⟩ := access_ok (rd := rd) (wr := wr) hg hm ho.1 ho.2.1
    have h3 := pool_ok hg (hm.toTab.opd ho.2.2)
    refine ⟨_, store_ok (i := .store w (access e b o).2.1.1 (access e b o).2.1.2 (e.pool (e.opd a))) h1 hm (by simpa only [Instr.Ok, h2] using hi) ?_⟩
    simp only [Instr.exec, h2, h1.ext.opd h3.1, h3.2, hm.opd ho.2.2, h1.m, hm.m]
  · next d b o =>
    simp only [Code.old, VRhs.uses, old_cons, Bool.and_eq_true] at ho
    obtain ⟨u1, h1, h2⟩ := access_ok (rd := rd) (wr := wr) hg hm ho.2.1 ho.2.2
    have h3 := setV (rd := rd) (wr := wr) h1.good (r := .load (access e b o).2.1.1 (access e b o).2.1.2)
      (by simp only [VRhs.Ok, h2]; exact hi)
    have h4 := h1.trans h3
    refine ⟨_, h4.run, (h4.map hm).setV d (Nat.lt_succ_self _) ?_, h4.ext, h4.n, h4.good.up (Nat.le_refl _) rfl rfl⟩
    exact (upd_same _ _ _).trans (by simp only [VRhs.eval, h2]; rw [h1.m, hm.m])
  · next d r hr =>
    simp only [Code.old, Bool.and_eq_true] at ho
    have hp : r.pure = true := by cases r <;> first | rfl | exact absurd rfl (hr _ _)
    have h1 := hm.toTab.vrhs ho.2 hp
    obtain ⟨u1, h2, h3, h4⟩ := optV_ok (rd := rd) (wr := wr) hg h1.1 h1.2
    exact ⟨u1, h2.run, (h2.map hm).setV d h3 (h4.trans (hm.vrhs ho.2 hp)), h2.ext, h2.n, h2.good.up (Nat.le_refl _) rfl rfl⟩
  · next b o a =>
    simp only [Code.old, Bool.and_eq_true] at ho
    obtain ⟨u1, h1, h2⟩ := access_ok (rd := rd) (wr := wr) hg hm ho.1.1 ho.2
    refine ⟨_, store_ok (i := .vstore (access e b o).2.1.1 (access e b o).2.1.2 (e.vec a)) h1 hm (by simpa only [Instr.Ok, h2] using hi) ?_⟩
    simp only [Instr.exec, h2, (h1.ext _ (hm.v a ho.1.2)).2, hm.vs a ho.1.2, h1.m, hm.m]

end LeanNative.Loop.Mach
