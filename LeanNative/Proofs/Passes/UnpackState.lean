import LeanNative.Proofs.Passes.HiddenCells
import LeanNative.Proofs.Passes.WordClamp
import LeanNative.Proofs.Passes.RangeSpecRules
import LeanNative.Transform.UnpackLoops

/-!
# The symbolic state of `UnpackLoops` and its steps (`LeanNative.Proofs.Passes.UnpackState`)

`World` says where the new run stands: its variables, its join points, and which object of the reference run a
symbolic cell stands for. `St` relates the symbolic state to the two heaps. The lemmas say that every
straight-line step of the pass (`hold`, `incr`, `decr`, `fold`, `store`) keeps `St`.
-/

namespace LeanNative.Proofs.Passes.UnpackState

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Proofs.Passes.WordClamp (clamp_toNat)
open LeanNative.Semantics.ScalarLayout
open LeanNative.Transform.UnpackLoops
open LeanNative.Transform.RangeSpec (Arith cmpSym)
open LeanNative.Proofs.Passes.RangeFactsProofs (word64)

/-! ## Lists -/

def All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: r, b :: s => R a b ∧ All2 R r s
  | _, _ => False

section
variable {α β γ : Type} {R S : α → β → Prop}

theorem All2.mono (h : ∀ a b, R a b → S a b) : ∀ {l : List α} {m : List β}, All2 R l m → All2 S l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨h _ _ a, b.mono h⟩
  | [], _ :: _, x => x.elim
  | _ :: _, [], x => x.elim

theorem All2.length : ∀ {l : List α} {m : List β}, All2 R l m → l.length = m.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, b⟩ => by simp [b.length]
  | [], _ :: _, x => x.elim
  | _ :: _, [], x => x.elim

theorem All2.get : ∀ {l : List α} {m : List β}, All2 R l m → ∀ {i : Nat} {a : α} {b : β},
    l[i]? = some a → m[i]? = some b → R a b
  | _ :: _, _ :: _, ⟨a, _⟩, 0, _, _, h, h' => by simp at h h'; exact h ▸ h' ▸ a
  | _ :: _, _ :: _, ⟨_, b⟩, i + 1, _, _, h, h' => b.get (i := i) (by simpa using h) (by simpa using h')
  | [], [], _, _, _, _, h, _ => by simp at h
  | [], _ :: _, x, _, _, _, _, _ => x.elim
  | _ :: _, [], x, _, _, _, _, _ => x.elim

theorem All2.append : ∀ {l : List α} {m : List β} {l' : List α} {m' : List β}, All2 R l m → All2 R l' m' →
    All2 R (l ++ l') (m ++ m')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨a, b⟩, h => ⟨a, b.append h⟩
  | [], _ :: _, _, _, x, _ => x.elim
  | _ :: _, [], _, _, x, _ => x.elim

theorem All2.append_inv : ∀ {l l' : List α} {m : List β}, All2 R (l ++ l') m →
    ∃ m1 m2, m = m1 ++ m2 ∧ All2 R l m1 ∧ All2 R l' m2
  | [], _, m, h => ⟨[], m, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, b :: _, ⟨a, h⟩ => by
    obtain ⟨m1, m2, rfl, h1, h2⟩ := All2.append_inv h
    exact ⟨b :: m1, m2, rfl, ⟨a, h1⟩, h2⟩

theorem All2.append_inv' : ∀ {m m' : List β} {l : List α}, All2 R l (m ++ m') →
    ∃ l1 l2, l = l1 ++ l2 ∧ All2 R l1 m ∧ All2 R l2 m'
  | [], _, l, h => ⟨[], l, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, a :: _, ⟨x, h⟩ => by
    obtain ⟨m1, m2, rfl, h1, h2⟩ := All2.append_inv' h
    exact ⟨a :: m1, m2, rfl, ⟨x, h1⟩, h2⟩

theorem All2.set {a : α} {b : β} (h : R a b) : ∀ {l : List α} {m : List β}, All2 R l m → ∀ i,
    All2 R (l.set i a) (m.set i b)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨_, y⟩, 0 => ⟨h, y⟩
  | _ :: _, _ :: _, ⟨x, y⟩, i + 1 => ⟨x, y.set h i⟩
  | [], _ :: _, x, _ => x.elim
  | _ :: _, [], x, _ => x.elim

theorem All2.map_left {f : γ → α} : ∀ {l : List γ} {m : List β}, All2 R (l.map f) m ↔ All2 (fun a b => R (f a) b) l m
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr Iff.rfl All2.map_left
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

theorem All2.imp_mem : ∀ {l : List α} {m : List β}, All2 R l m → (∀ a ∈ l, ∀ b, R a b → S a b) → All2 S l m
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩, h =>
    ⟨h _ List.mem_cons_self _ a, b.imp_mem fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  | [], _ :: _, x, _ => x.elim
  | _ :: _, [], x, _ => x.elim
end

/-! ## Cells and environments of the pass -/

theorem find_del {α : Type} (c c' : Nat) (h : c' ≠ c) (l : List (Nat × α)) :
    (l.filter (·.1 != c)).find? (·.1 == c') = l.find? (·.1 == c') :=
  find_filter_ne c c' (Ne.symm h) l

theorem find_del_self {α : Type} (c : Nat) (l : List (Nat × α)) :
    (l.filter (·.1 != c)).find? (·.1 == c) = none := by
  rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2

theorem get_del (s : Cells) (c c' : Nat) : (s.del c).get c' = if c' = c then none else s.get c' := by
  by_cases h : c' = c
  · subst h; simp only [Cells.get, Cells.del, find_del_self, ↓reduceIte, Option.map_none]
  · simp only [Cells.get, Cells.del, find_del c c' h, h, ↓reduceIte]

theorem get_set (s : Cells) (c c' : Nat) (o : SCell) :
    (s.set c o).get c' = if c' = c then some o else s.get c' := by
  by_cases h : c' = c
  · subst h; simp [Cells.get, Cells.set]
  · have h1 : (c == c') = false := by simp [Ne.symm h]
    have := get_del s c c'
    rw [ite_eq_right h] at this ⊢
    rw [← this]
    simp only [Cells.get, Cells.set, List.find?_cons, h1]

theorem senv_get_set (e : SEnv) (x y : VarId) (v : SV) :
    (e.set x v).get y = if y = x then some v else e.get y := by
  by_cases h : y = x
  · subst h; simp [SEnv.get, SEnv.set]
  · have h1 : (x == y) = false := by simp [Ne.symm h]
    simp only [SEnv.get, SEnv.set, List.find?_cons, h1, find_del x y h, h, ↓reduceIte]

/-! ## Worlds -/

structure World where
  ρ : AMap
  env : VarEnv
  jo : JPEnv
  /-- The address in the reference heap of the object that a symbolic cell stands for. -/
  α : Nat → Addr
  n : Nat

theorem lookup_bind_lt (env : VarEnv) (v : Val) {z n : Nat} (h : z < n) :
    (env.bind n v).lookup? z = env.lookup? z := by
  rw [lookup_bind, ite_eq_right (Nat.ne_of_lt h)]

theorem lookup_bind_self (env : VarEnv) (v : Val) (n : Nat) : (env.bind n v).lookup? n = some v := by
  rw [lookup_bind, ite_eq_left rfl]

structure World.Le (W W' : World) : Prop where
  rho : AExt W.ρ W'.ρ
  n : W.n ≤ W'.n
  env : ∀ y, y < W.n → W'.env.lookup? y = W.env.lookup? y
  jo : ∀ j, j < W.n → W'.jo.find? (·.id == j) = W.jo.find? (·.id == j)
  al : ∀ c, c < W.n → W'.α c = W.α c

theorem World.Le.refl (W : World) : W.Le W :=
  ⟨aext_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem World.Le.trans {W W' W'' : World} (a : W.Le W') (b : W'.Le W'') : W.Le W'' :=
  ⟨aext_trans a.rho b.rho, Nat.le_trans a.n b.n,
    fun y h => (b.env y (Nat.lt_of_lt_of_le h a.n)).trans (a.env y h),
    fun y h => (b.jo y (Nat.lt_of_lt_of_le h a.n)).trans (a.jo y h),
    fun y h => (b.al y (Nat.lt_of_lt_of_le h a.n)).trans (a.al y h)⟩

/-- The world after binding the next name. -/
def World.bind (W : World) (w : Val) : World := { W with env := W.env.bind W.n w, n := W.n + 1 }

theorem World.le_bind (W : World) (w : Val) : W.Le (W.bind w) where
  rho := aext_refl _
  n := Nat.le_succ _
  env y h := by simp only [World.bind, lookup_bind, Nat.ne_of_lt h, ↓reduceIte]
  jo _ _ := rfl
  al _ _ := rfl

/-- Names that are not used. -/
def World.skip (W : World) (n : Nat) : World := { W with n }

theorem World.le_skip (W : World) {n : Nat} (h : W.n ≤ n) : W.Le (W.skip n) :=
  ⟨aext_refl _, h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def SVRel (W : World) : SV → Val → Prop
  | .var y, v => y < W.n ∧ ∃ w, W.env.lookup? y = some w ∧ ValRel W.ρ v w
  | .lit l, v => v = evalLit l
  | .cell c, v => c < W.n ∧ v = .ptr (W.α c)

abbrev SVsRel (W : World) : List SV → List Val → Prop := All2 (SVRel W)

/-- What a scalar field of type `t` takes from a value. -/
def readSc (t : ScalarTy) : Val → Option (ScalarTy × BitVec 64)
  | .word s' b => if t == s' then some (t, t.clamp b) else none
  | _ => none

theorem scRead_eq (env : VarEnv) (x : VarId) (t : ScalarTy) :
    scRead env (x, t) = (env.lookup? x).bind (readSc t) := by
  simp only [scRead]
  cases env.lookup? x with
  | none => rfl
  | some v => cases v <;> rfl

/-- The scalar fields `ss` have the values `scs`. -/
abbrev FieldsRel (W : World) : List (ScalarTy × SV) → List (ScalarTy × BitVec 64) → Prop :=
  All2 fun p q => ∃ v, SVRel W p.2 v ∧ readSc p.1 v = some q

/-- The scalar bytes `l` of an object hold the fields `ss`. -/
def ScsRel (W : World) (ss : List (ScalarTy × SV)) (l : List (ScalarTy × BitVec 64)) : Prop :=
  ∃ scs, FieldsRel W ss scs ∧ l = layoutScalars scs

theorem svRel_mono {W W' : World} (h : W.Le W') : ∀ {sv : SV} {v : Val}, SVRel W sv v → SVRel W' sv v
  | .var _, _, ⟨a, w, b, c⟩ => ⟨Nat.lt_of_lt_of_le a h.n, w, (h.env _ a).trans b, valRel_mono h.rho c⟩
  | .lit _, _, e => e
  | .cell _, _, ⟨a, b⟩ => ⟨Nat.lt_of_lt_of_le a h.n, by rw [h.al _ a]; exact b⟩

theorem svsRel_mono {W W' : World} (h : W.Le W') {svs : List SV} {vs : List Val} (H : SVsRel W svs vs) :
    SVsRel W' svs vs := All2.mono (fun _ _ => svRel_mono h) H

theorem scsRel_mono {W W' : World} (h : W.Le W') {ss : List (ScalarTy × SV)} {scs : List (ScalarTy × BitVec 64)}
    (H : ScsRel W ss scs) : ScsRel W' ss scs :=
  let ⟨l, H, e⟩ := H; ⟨l, All2.mono (fun _ _ ⟨v, a, b⟩ => ⟨v, svRel_mono h a, b⟩) H, e⟩

def EnvOK (W : World) (env : SEnv) (envR : VarEnv) : Prop :=
  ∀ x sv, env.get x = some sv → ∃ v, envR.lookup? x = some v ∧ SVRel W sv v

theorem envOK_mono {W W' : World} (h : W.Le W') {env : SEnv} {envR : VarEnv} (H : EnvOK W env envR) :
    EnvOK W' env envR := fun x sv hx =>
  let ⟨v, a, b⟩ := H x sv hx; ⟨v, a, svRel_mono h b⟩

theorem envOK_set {W : World} {env : SEnv} {envR : VarEnv} (H : EnvOK W env envR) {sv : SV} {v : Val} (x : VarId)
    (h : SVRel W sv v) : EnvOK W (env.set x sv) (envR.bind x v) := by
  intro y sv' hy
  rw [senv_get_set] at hy
  rw [lookup_bind]
  split at hy
  · cases hy; simp only [*, ↓reduceIte]; exact ⟨v, rfl, h⟩
  · simp only [*, ↓reduceIte]; exact H y sv' hy

theorem envOK_nil (W : World) (envR : VarEnv) : EnvOK W [] envR := fun _ _ h => by simp [SEnv.get] at h

theorem envOK_mapM {W : World} {env : SEnv} {envR : VarEnv} (H : EnvOK W env envR) :
    ∀ {xs : List VarId} {svs : List SV}, xs.mapM env.get = some svs →
      ∃ vs, xs.mapM envR.lookup? = some vs ∧ SVsRel W svs vs
  | [], svs, h => by simp at h; subst h; exact ⟨[], rfl, trivial⟩
  | x :: xs, svs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨sv, h1, r, h2, rfl⟩ := h
    obtain ⟨v, a, b⟩ := H x sv h1
    obtain ⟨vs, c, d⟩ := envOK_mapM H h2
    exact ⟨v :: vs, by simp [List.mapM_cons, a, c], b, d⟩

/-! ## The state -/

/-- The state `s` for the two heaps. `G` are the cells that only the reference heap has: the virtual objects of `s`,
    the objects at `E`, which `split` took from `s` for a worker, and cells that are not live any more. -/
structure St (n₀ : Nat) (E : List Addr) (W : World) (G : Addr → Bool) (s : Cells) (hR hO : Heap) : Prop where
  rel : Rel n₀ W.ρ G hR hO
  lt : ∀ c o, s.get c = some o → c < W.n
  virt : ∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → G (W.α c) = true ∧
    ∃ o, hR.lookup? (W.α c) = some o ∧ o.rc = rc ∧ o.tag = tag ∧ SVsRel W os o.objs ∧ ScsRel W ss o.scalars ∧
      o.pers = false
  real : ∀ c y, s.get c = some (.real y) → SVRel W (.var y) (.ptr (W.α c))
  inj : ∀ c c' rc tag os ss rc' tag' os' ss', s.get c = some (.virt rc tag os ss) →
    s.get c' = some (.virt rc' tag' os' ss') → W.α c = W.α c' → c = c'
  taken : ∀ a ∈ E, G a = true
  apart : ∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → W.α c ∉ E
  tight : ∀ a o, G a = true → hR.lookup? a = some o →
    (∃ c rc tag os ss, s.get c = some (.virt rc tag os ss) ∧ W.α c = a) ∨ a ∈ E

section
variable {n₀ : Nat} {E : List Addr} {W W' : World} {G : Addr → Bool} {s : Cells} {hR hO hR' hO' : Heap}

theorem St.lift (H : St n₀ E W G s hR hO) (le : W.Le W') (hr : Rel n₀ W'.ρ G hR hO') : St n₀ E W' G s hR hO' where
  rel := hr
  lt c o h := Nat.lt_of_lt_of_le (H.lt c o h) le.n
  virt c rc tag os ss h := by
    obtain ⟨a, o, b, c1, d, e, f, g⟩ := H.virt c rc tag os ss h
    rw [le.al _ (H.lt _ _ h)]
    exact ⟨a, o, b, c1, d, svsRel_mono le e, scsRel_mono le f, g⟩
  real c y h := by rw [le.al _ (H.lt _ _ h)]; exact svRel_mono le (H.real c y h)
  inj c c' _ _ _ _ _ _ _ _ h h' e := by
    rw [le.al _ (H.lt _ _ h), le.al _ (H.lt _ _ h')] at e; exact H.inj c c' _ _ _ _ _ _ _ _ h h' e
  taken := H.taken
  apart c _ _ _ _ h := by rw [le.al _ (H.lt _ _ h)]; exact H.apart c _ _ _ _ h
  tight a o hg hl := (H.tight a o hg hl).imp_left fun ⟨c, _, _, _, _, h, e⟩ =>
    ⟨c, _, _, _, _, h, (le.al _ (H.lt _ _ h)).trans e⟩

theorem St.bind (H : St n₀ E W G s hR hO) (w : Val) : St n₀ E (W.bind w) G s hR hO := H.lift (W.le_bind w) H.rel
theorem St.skip (H : St n₀ E W G s hR hO) {n : Nat} (h : W.n ≤ n) : St n₀ E (W.skip n) G s hR hO :=
  H.lift (W.le_skip h) H.rel

/-- An operation on visible values. -/
theorem St.visible (H : St n₀ E W G s hR hO) (hr : Rel n₀ W.ρ G hR' hO') (S : Same G hR hR') :
    St n₀ E W G s hR' hO' where
  rel := hr
  lt := H.lt
  virt c rc tag os ss h := by
    obtain ⟨a, o, b, r⟩ := H.virt c rc tag os ss h
    exact ⟨a, o, (S _ a).trans b, r⟩
  real := H.real
  inj := H.inj
  taken := H.taken
  apart := H.apart
  tight a o hg hl := H.tight a o hg ((S a hg).symm.trans hl)

theorem get_of_del {c c' : Nat} {o : SCell} (h : (s.del c).get c' = some o) : c' ≠ c ∧ s.get c' = some o := by
  rw [get_del] at h
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

theorem St.del (H : St n₀ E W G s hR hO) {c rc tag : Nat} {os : List SV} {ss : List (ScalarTy × SV)}
    (h : s.get c = some (.virt rc tag os ss)) : St n₀ E W G (s.del c) (hR.eraseCell (W.α c)) hO := by
  have hg := (H.virt _ _ _ _ _ h).1
  refine ⟨H.rel.erase_hidden hg, fun c' o e => H.lt c' o (get_of_del e).2, ?_, fun c' y e => H.real c' y (get_of_del e).2,
    fun c1 c2 _ _ _ _ _ _ _ _ e e' => H.inj c1 c2 _ _ _ _ _ _ _ _ (get_of_del e).2 (get_of_del e').2, H.taken,
    fun c' _ _ _ _ e => H.apart c' _ _ _ _ (get_of_del e).2, ?_⟩
  · intro c' rc' tag' os' ss' e
    obtain ⟨hne, e⟩ := get_of_del e
    obtain ⟨a, o, b, r⟩ := H.virt _ _ _ _ _ e
    exact ⟨a, o, (lookup_eraseCell_ne _ (fun x => hne (H.inj _ _ _ _ _ _ _ _ _ _ e h x.symm))).trans b, r⟩
  · intro a o hg hl
    have hne : W.α c ≠ a := fun x => by rw [x, lookup_eraseCell_self] at hl; cases hl
    refine (H.tight a o hg ((lookup_eraseCell_ne _ hne).symm.trans hl)).imp_left ?_
    rintro ⟨c', _, _, _, _, e, x⟩
    exact ⟨c', _, _, _, _, by rw [get_del, ite_eq_right fun (y : c' = c) => hne (y ▸ x)]; exact e, x⟩

theorem St.upd (H : St n₀ E W G s hR hO) {c rc tag : Nat} {os : List SV} {ss : List (ScalarTy × SV)}
    (h : s.get c = some (.virt rc tag os ss)) {o : HeapObj} (hp : o.pers = false) (ho : 1 ≤ o.rc) {os' : List SV}
    {ss' : List (ScalarTy × SV)} (h1 : SVsRel W os' o.objs) (h2 : ScsRel W ss' o.scalars) :
    St n₀ E W G (s.set c (.virt o.rc o.tag os' ss')) (hR.writeCell (W.α c) o) hO := by
  have hg := (H.virt _ _ _ _ _ h).1
  have ho : o.minRc ≤ o.rc := by simpa only [HeapObj.minRc, hp, Bool.false_eq_true, ↓reduceIte] using ho
  have key : ∀ {c' o'}, (s.set c (.virt o.rc o.tag os' ss')).get c' = some o' →
      (c' = c ∧ o' = .virt o.rc o.tag os' ss') ∨ (c' ≠ c ∧ s.get c' = some o') := by
    intro c' o' e
    rw [get_set] at e
    split at e
    · cases e; exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by assumption, e⟩
  refine ⟨H.rel.write_hidden hg ho, ?_, ?_, ?_, ?_, H.taken, ?_, ?_⟩
  · intro c' o' e
    rcases key e with ⟨rfl, _⟩ | ⟨_, e⟩
    · exact H.lt _ _ h
    · exact H.lt _ _ e
  · intro c' rc' tag' os1 ss1 e
    rcases key e with ⟨rfl, e0⟩ | ⟨hne, e⟩
    · cases e0; exact ⟨hg, o, lookup_writeCell_self _ _ _ ho, rfl, rfl, h1, h2, hp⟩
    · obtain ⟨a, o', b, r⟩ := H.virt _ _ _ _ _ e
      exact ⟨a, o', (lookup_writeCell_ne _ _ (fun x => hne (H.inj _ _ _ _ _ _ _ _ _ _ e h x.symm))).trans b, r⟩
  · intro c' y e
    rcases key e with ⟨rfl, e0⟩ | ⟨hne, e⟩
    · cases e0
    · exact H.real _ _ e
  · intro c1 c2 _ _ _ _ _ _ _ _ e1 e2 x
    rcases key e1 with ⟨r1, _⟩ | ⟨_, e1⟩ <;> rcases key e2 with ⟨r2, _⟩ | ⟨_, e2⟩
    · rw [r1, r2]
    · rw [r1] at x ⊢; exact H.inj _ _ _ _ _ _ _ _ _ _ h e2 x
    · rw [r2] at x ⊢; exact H.inj _ _ _ _ _ _ _ _ _ _ e1 h x
    · exact H.inj _ _ _ _ _ _ _ _ _ _ e1 e2 x
  · intro c' _ _ _ _ e
    rcases key e with ⟨rfl, _⟩ | ⟨_, e⟩
    · exact H.apart _ _ _ _ _ h
    · exact H.apart _ _ _ _ _ e
  · intro a o1 hg' hl
    by_cases hne : W.α c = a
    · exact .inl ⟨c, _, _, _, _, by rw [get_set, ite_eq_left rfl], hne⟩
    refine (H.tight a o1 hg' ((lookup_writeCell_ne _ _ hne).symm.trans hl)).imp_left ?_
    rintro ⟨c', _, _, _, _, e, x⟩
    exact ⟨c', _, _, _, _, by rw [get_set, ite_eq_right fun (y : c' = c) => hne (y ▸ x)]; exact e, x⟩

/-- The world after an object that stays virtual was allocated. -/
def World.cell (W : World) (a : Addr) : World :=
  { W with α := fun c => if c = W.n then a else W.α c, n := W.n + 1 }

theorem World.le_cell (W : World) (a : Addr) : W.Le (W.cell a) where
  rho := aext_refl _
  n := Nat.le_succ _
  env _ _ := rfl
  jo _ _ := rfl
  al c h := by simp only [World.cell, Nat.ne_of_lt h, ↓reduceIte]

/-- A symbolic cell for an object that was in no cell. -/
theorem St.add {a : Addr} (H : St n₀ (a :: E) W G s hR hO) (ha : a ∉ E) {o : HeapObj} (hp : o.pers = false)
    (hl : hR.lookup? a = some o) {os : List SV} {ss : List (ScalarTy × SV)} (h1 : SVsRel W os o.objs)
    (h2 : ScsRel W ss o.scalars) : St n₀ E (W.cell a) G (s.set W.n (.virt o.rc o.tag os ss)) hR hO := by
  have le := W.le_cell a
  have H' := H.lift le H.rel
  have hα : (W.cell a).α W.n = a := by simp [World.cell]
  have hn' : ∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → (W.cell a).α c ≠ a := by
    intro c _ _ _ _ e x; exact H'.apart c _ _ _ _ e (by rw [x]; exact List.mem_cons_self)
  have key : ∀ {c' o'}, (s.set W.n (.virt o.rc o.tag os ss)).get c' = some o' →
      (c' = W.n ∧ o' = .virt o.rc o.tag os ss) ∨ (c' ≠ W.n ∧ s.get c' = some o') := by
    intro c' o' e
    rw [get_set] at e
    split at e
    · cases e; exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by assumption, e⟩
  have hg := H.taken a List.mem_cons_self
  refine ⟨H.rel, ?_, ?_, ?_, ?_, fun x hx => H.taken x (List.mem_cons_of_mem _ hx), ?_, ?_⟩
  · intro c' o' e
    rcases key e with ⟨rfl, _⟩ | ⟨_, e⟩
    · exact Nat.lt_succ_self _
    · exact H'.lt _ _ e
  · intro c' _ _ _ _ e
    rcases key e with ⟨rfl, e0⟩ | ⟨_, e⟩
    · cases e0; rw [hα]; exact ⟨hg, o, hl, rfl, rfl, svsRel_mono le h1, scsRel_mono le h2, hp⟩
    · exact H'.virt _ _ _ _ _ e
  · intro c' y e
    rcases key e with ⟨rfl, e0⟩ | ⟨_, e⟩
    · cases e0
    · exact H'.real _ _ e
  · intro c1 c2 _ _ _ _ _ _ _ _ e1 e2 x
    rcases key e1 with ⟨r1, _⟩ | ⟨_, e1⟩ <;> rcases key e2 with ⟨r2, _⟩ | ⟨_, e2⟩
    · rw [r1, r2]
    · rw [r1, hα] at x; exact absurd x.symm (hn' _ _ _ _ _ e2)
    · rw [r2, hα] at x; exact absurd x (hn' _ _ _ _ _ e1)
    · exact H'.inj _ _ _ _ _ _ _ _ _ _ e1 e2 x
  · intro c' _ _ _ _ e
    rcases key e with ⟨rfl, _⟩ | ⟨_, e⟩
    · rw [hα]; exact ha
    · exact fun hm => H'.apart _ _ _ _ _ e (List.mem_cons_of_mem _ hm)
  · intro x o1 hg' hl'
    rcases H'.tight x o1 hg' hl' with ⟨c', _, _, _, _, e, y⟩ | hm
    · exact .inl ⟨c', _, _, _, _, by rw [get_set, ite_eq_right (Nat.ne_of_lt (H.lt _ _ e))]; exact e, y⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl ⟨W.n, _, _, _, _, by rw [get_set, ite_eq_left rfl], hα⟩
      · exact .inr hm

theorem St.alloc (H : St n₀ E W G s hR hO) {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (ha : heapAlloc hR tag objs scs = some (v, hR')) {os : List SV} {ss : List (ScalarTy × SV)}
    (h1 : SVsRel W os objs) (h2 : ScsRel W ss scs) :
    ∃ a G', v = .ptr a ∧ St n₀ E (W.cell a) G' (s.set W.n (.virt 1 tag os ss)) hR' hO := by
  unfold heapAlloc at ha
  split at ha
  · cases ha
  · simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨hl, hr, hg⟩ := H.rel.next_none
    have look : ∀ x, x ≠ hR.nextAddr → ({ hR.writeCell hR.nextAddr ⟨1, tag, objs, scs, false⟩ with
        nextAddr := hR.nextAddr + 1 } : Heap).lookup? x = hR.lookup? x := fun x hx =>
      lookup_writeCell_ne hR _ (Ne.symm hx)
    have ne : ∀ x, G x = true → x ≠ hR.nextAddr := fun x hx e => by rw [e, hg] at hx; cases hx
    have H1 : St n₀ (hR.nextAddr :: E) W (more G hR.nextAddr) s _ hO :=
      { rel := H.rel.alloc_hidden ⟨1, tag, objs, scs, false⟩ (Nat.le_refl 1)
        lt := H.lt
        virt := fun c rc tag os ss h => by
          obtain ⟨a, o, b, r⟩ := H.virt c rc tag os ss h
          exact ⟨by simp [more, a], o, (look _ (ne _ a)).trans b, r⟩
        real := H.real
        inj := H.inj
        taken := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [more]
          · simp [more, H.taken x hx]
        apart := fun c _ _ _ _ h hm => by
          rcases List.mem_cons.mp hm with e | hm
          · exact ne _ (H.virt _ _ _ _ _ h).1 e
          · exact H.apart _ _ _ _ _ h hm
        tight := fun x o hx hl' => by
          by_cases e : x = hR.nextAddr
          · exact .inr (e ▸ List.mem_cons_self)
          · exact (H.tight x o (by simpa [more, e] using hx) ((look x e).symm.trans hl')).imp_right
              (List.mem_cons_of_mem _) }
    exact ⟨_, _, rfl, H1.add (o := ⟨1, tag, objs, scs, false⟩) (fun hm => ne _ (H.taken _ hm) rfl) rfl
      (lookup_writeCell_self hR _ _ (Nat.le_refl 1)) h1 h2⟩

/-- After a step on cells that both heaps have. -/
theorem St.step (H : St n₀ E W G s hR hO) (le : W.Le W') (hr : Rel n₀ W'.ρ G hR' hO') (S : Same G hR hR') :
    St n₀ E W' G s hR' hO' where
  rel := hr
  lt c o h := Nat.lt_of_lt_of_le (H.lt c o h) le.n
  virt c rc tag os ss h := by
    obtain ⟨g, o, h1, h2, h3, h4, h5, h6⟩ := H.virt c rc tag os ss h
    rw [le.al c (H.lt _ _ h)]
    exact ⟨g, o, (S _ g).trans h1, h2, h3, svsRel_mono le h4, scsRel_mono le h5, h6⟩
  real c y h := by rw [le.al c (H.lt _ _ h)]; exact svRel_mono le (H.real c y h)
  inj c c' _ _ _ _ _ _ _ _ h h' e := H.inj c c' _ _ _ _ _ _ _ _ h h' (by
    rwa [le.al c (H.lt _ _ h), le.al c' (H.lt _ _ h')] at e)
  taken := H.taken
  apart c _ _ _ _ h := by rw [le.al c (H.lt _ _ h)]; exact H.apart _ _ _ _ _ h
  tight a o hg hl := (H.tight a o hg ((S a hg).symm.trans hl)).imp_left fun ⟨c, _, _, _, _, h, e⟩ =>
    ⟨c, _, _, _, _, h, (le.al _ (H.lt _ _ h)).trans e⟩

/-- Nothing is virtual in `s`. -/
def NoVirt (s : Cells) : Prop := ∀ c rc tag os ss, s.get c ≠ some (.virt rc tag os ss)

/-- Without virtual objects no cell is hidden. -/
theorem St.clear (H : St n₀ [] W G s hR hO) (hn : NoVirt s) : Rel n₀ W.ρ (fun _ => false) hR hO :=
  H.rel.clear fun a hg => by
    cases hl : hR.lookup? a with
    | none => rfl
    | some o =>
      rcases H.tight a o hg hl with ⟨c, _, _, _, _, h, _⟩ | h
      · exact absurd h (hn _ _ _ _ _)
      · cases h

/-- After other code ran in the meantime. -/
theorem St.after (H : St n₀ E W G s hR hO) (hn : NoVirt s) (le : W.Le W')
    (hr : Rel n₀ W'.ρ (fun _ => false) hR' hO') : St n₀ [] W' (fun _ => false) s hR' hO' where
  rel := hr
  lt c o h := Nat.lt_of_lt_of_le (H.lt c o h) le.n
  virt c _ _ _ _ h := absurd h (hn _ _ _ _ _)
  real c y h := by rw [le.al _ (H.lt _ _ h)]; exact svRel_mono le (H.real c y h)
  inj c _ _ _ _ _ _ _ _ _ h := absurd h (hn _ _ _ _ _)
  taken _ h := by cases h
  apart c _ _ _ _ h := absurd h (hn _ _ _ _ _)
  tight _ _ h := by cases h

/-- Where nothing is virtual, the state says the same of fewer cells. -/
theorem St.drop {s0 : Cells} (H : St n₀ E W G s hR hO) (hn : NoVirt s) (hs : ∀ c o, s0.get c = some o → s.get c = some o) :
    St n₀ E W G s0 hR hO where
  rel := H.rel
  lt c o h := H.lt c o (hs _ _ h)
  virt c _ _ _ _ h := absurd (hs _ _ h) (hn _ _ _ _ _)
  real c y h := H.real c y (hs _ _ h)
  inj c _ _ _ _ _ _ _ _ _ h := absurd (hs _ _ h) (hn _ _ _ _ _)
  taken := H.taken
  apart c _ _ _ _ h := absurd (hs _ _ h) (hn _ _ _ _ _)
  tight a o hg hl := (H.tight a o hg hl).imp_left fun ⟨_, _, _, _, _, h, _⟩ => absurd h (hn _ _ _ _ _)

theorem noVirt_nil : NoVirt [] := fun _ _ _ _ _ h => by simp [Cells.get] at h

/-- The start of a function. -/
theorem St.start (hr : Rel n₀ W.ρ (fun _ => false) hR hO) : St n₀ [] W (fun _ => false) [] hR hO where
  rel := hr
  lt _ _ h := by simp [Cells.get] at h
  virt _ _ _ _ _ h := absurd h (noVirt_nil _ _ _ _ _)
  real _ _ h := by simp [Cells.get] at h
  inj _ _ _ _ _ _ _ _ _ _ h := absurd h (noVirt_nil _ _ _ _ _)
  taken _ h := by cases h
  apart _ _ _ _ _ h := absurd h (noVirt_nil _ _ _ _ _)
  tight _ _ h := by cases h

end

/-! ## Steps with code -/

/-- What the simulation uses of `lean_native_rt_ctor_set`, for every value `v`. The assumption about the C function is
    `UnpackExt.ObjSetterSpec`, which speaks only of objects as `v`. -/
def SetterStep (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ (a : Addr) (w : BitVec 64) (v : Val) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop),
    h.lookup? a = some o → o.rc = 1 → w.toNat < o.objs.length → o.tag < 244 → o.objs.length < 256 →
    (ext setter [.ptr a, .word .i32 w, v] h Q ↔ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }))

/-- What the simulation uses of the runtime. `del`, `arith` and `cmp` say what a call of the old code gave; `test`, `word`
    and `box` are for calls that the new code makes. `test` speaks of every value, as `store` does; the assumption about the
    C function is only about objects (`UnpackExt.wide`). -/
structure RuntimeStep (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop where
  store : SetterStep ext
  del : ∀ (a : Addr) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop), h.lookup? a = some o → o.pers = false →
    ext deleter [.ptr a] h Q → Q .unit (h.eraseCell a)
  test : ∀ (v : Val) (h : Heap) (Q : Val → Heap → Prop),
    Q (.word .i8 (if NatCountdownSpecProofs.small v then 1 else 0)) h → ext scalarSym [v] h Q
  word : ∀ n, n < 2 ^ 63 → ∀ (h : Heap) (Q : Val → Heap → Prop), Q (word64 n) h → ext wordSym [.imm n] h Q
  box : ∀ n, n < 2 ^ 63 → ∀ (h : Heap) (Q : Val → Heap → Prop), Q (.imm n) h → ext boxSym [word64 n] h Q
  arith : ∀ (op : Arith) n m, n < 2 ^ 63 → m < 2 ^ 63 → op.eval n m < 2 ^ 63 → ∀ (h : Heap) (Q : Val → Heap → Prop),
    ext op.sym [.imm n, .imm m] h Q → Q (.imm (op.eval n m)) h
  cmp : ∀ op n m, n < 2 ^ 63 → m < 2 ^ 63 → ∀ (h : Heap) (Q : Val → Heap → Prop),
    ext (cmpSym op) [.imm n, .imm m] h Q → Q (.word .i8 (if op.eval n m then 1 else 0)) h

/-- The program calls the functions of the runtime by these names, and their contracts hold. -/
structure SetterOK (prog : ProgEnv) : Prop where
  spec : RuntimeStep prog.extCall
  free : ∀ fn ∈ reserved, prog.decls.find? (·.name == fn) = none

section
variable {prog : ProgEnv}

/-- The steps `a` lead from one state of the new run to another. -/
def Goes (prog : ProgEnv) (env : VarEnv) (jo : JPEnv) (h : Heap) (a : List Step) (env' : VarEnv) (h' : Heap) : Prop :=
  ∀ k R, OmniEval prog env' jo h' k R → OmniEval prog env jo h (wrap a k) R

theorem wrap_append : ∀ (a b : List Step) (k : Code), wrap (a ++ b) k = wrap a (wrap b k)
  | [], _, _ => rfl
  | .lit .. :: r, b, k => by simp only [List.cons_append, wrap, wrap_append r]
  | .alloc .. :: r, b, k => by simp only [List.cons_append, wrap, wrap_append r]
  | .set .. :: r, b, k => by simp only [List.cons_append, wrap, wrap_append r]
  | .inc .. :: r, b, k => by simp only [List.cons_append, wrap, wrap_append r]
  | .dec .. :: r, b, k => by simp only [List.cons_append, wrap, wrap_append r]

theorem Goes.nil {env : VarEnv} {jo : JPEnv} {h : Heap} : Goes prog env jo h [] env h := fun _ _ e => e

theorem Goes.append {env env' env'' : VarEnv} {jo : JPEnv} {h h' h'' : Heap} {a b : List Step}
    (x : Goes prog env jo h a env' h') (y : Goes prog env' jo h' b env'' h'') :
    Goes prog env jo h (a ++ b) env'' h'' := fun k R e => by rw [wrap_append]; exact x _ _ (y _ _ e)

theorem clamp32_small {i : Nat} (h : i < 256) : (ScalarTy.i32.clamp (BitVec.ofNat 64 i)).toNat = i := by
  rw [clamp_toNat, BitVec.toNat_ofNat]
  simp only [ScalarTy.bits]
  omega

theorem set_append (pre : List Val) (x v : Val) (r : List Val) :
    (pre ++ x :: r).set pre.length v = pre ++ v :: r := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The heap in which the object under construction has the fields `os`. -/
def built (h : Heap) (b : Addr) (tag : Nat) (scs : List (ScalarTy × BitVec 64)) (N : Nat) (os : List Val) : Heap :=
  { h.writeCell b ⟨1, tag, os, scs, false⟩ with nextAddr := N }

theorem built_write (h : Heap) (b : Addr) (tag : Nat) (scs : List (ScalarTy × BitVec 64)) (N : Nat) (os os' : List Val) :
    (built h b tag scs N os).writeCell b ⟨1, tag, os', scs, false⟩ = built h b tag scs N os' := by
  simp [built, Heap.writeCell, List.filter_filter, Bool.and_self]

theorem fill_ok (hs : SetterOK prog) {jo : JPEnv} {h : Heap} {b : Addr} {tag N : Nat} (ht : tag < 244)
    {scs : List (ScalarTy × BitVec 64)} {y : VarId} : ∀ (xs : List VarId) (ws : List Val) (n i : Nat) (pre : List Val)
    (env : VarEnv) (st : List Step) (n' : Nat), fill y n i xs = (st, n') → y < n → env.lookup? y = some (.ptr b) →
    All2 (fun x w => x < n ∧ env.lookup? x = some w) xs ws → pre.length = i → i + xs.length < 256 →
    ∃ env', n ≤ n' ∧ (∀ z, z < n → env'.lookup? z = env.lookup? z) ∧
      Goes prog env jo (built h b tag scs N (pre ++ xs.map fun _ => .imm 0)) st env' (built h b tag scs N (pre ++ ws))
  | [], [], n, i, pre, env, st, n', hf, _, _, _, _, _ => by
    simp only [fill, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨env, Nat.le_refl _, fun _ _ => rfl, Goes.nil⟩
  | x :: xs, w :: ws, n, i, pre, env, st, n', hf, hy, hb, ⟨⟨hx, hxw⟩, hr⟩, hp, hlen => by
    simp only [fill, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp only [List.length_cons] at hlen
    let w1 : Val := .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i))
    let env1 := (env.bind n w1).bind (n + 1) .unit
    have look : ∀ z, z < n → env1.lookup? z = env.lookup? z := fun z hz => by
      exact (lookup_bind_lt _ _ (Nat.lt_succ_of_lt hz)).trans (lookup_bind_lt _ _ hz)
    obtain ⟨env', h1, h2, h3⟩ := fill_ok hs ht xs ws (n + 2) (i + 1) (pre ++ [w]) env1 _ _ rfl (Nat.lt_add_right 2 hy)
      ((look y hy).trans hb)
      (All2.mono (fun a c ⟨h1, h2⟩ => ⟨Nat.lt_add_right 2 h1, (look a h1).trans h2⟩) hr) (by simp [hp]) (by omega)
    refine ⟨env', by omega, fun z hz => (h2 z (Nat.lt_add_right 2 hz)).trans (look z hz), ?_⟩
    intro k R e
    have e1 := h3 k R (by simpa using e)
    simp only [wrap]
    refine .letLit (.callExtern (argVals := [.ptr b, w1, w]) (Qmid := fun v h' => v = .unit ∧
      h' = built h b tag scs N ((pre ++ [w]) ++ xs.map fun _ => .imm 0)) ?_ (hs.free setter (by simp [reserved])) ?_ ?_)
    · have a1 : (env.bind n w1).lookup? y = some (.ptr b) := (lookup_bind_lt _ _ hy).trans hb
      have a2 : (env.bind n w1).lookup? n = some w1 := lookup_bind_self _ _ _
      have a3 : (env.bind n w1).lookup? x = some w := (lookup_bind_lt _ _ hx).trans hxw
      show [y, n, x].mapM (env.bind n w1).lookup? = _
      simp [List.mapM_cons, a1, a2, a3]
    · have hi : (ScalarTy.i32.clamp (BitVec.ofNat 64 i)).toNat = i := clamp32_small (by omega)
      let os0 : List Val := pre ++ (x :: xs).map fun _ => .imm 0
      refine (hs.spec.store b _ w (built h b tag scs N os0) ⟨1, tag, os0, scs, false⟩ _
        (lookup_writeCell_self h b ⟨1, tag, os0, scs, false⟩ (Nat.le_refl 1)) rfl (by rw [hi]; simp [os0, hp]) ht (by simp [os0]; omega)).2 ?_
      refine ⟨rfl, ?_⟩
      show Heap.writeCell _ _ ⟨1, tag, os0.set _ w, scs, false⟩ = _
      rw [hi, built_write]
      simp only [os0]
      subst hp
      simp only [List.map_cons, set_append, List.append_assoc, List.singleton_append]
    · rintro v hM ⟨rfl, rfl⟩
      exact e1
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => h.elim

theorem alloc_empty (h : Heap) (tag : Nat) (scs : List (ScalarTy × BitVec 64)) (xs : List VarId) :
    heapAlloc h tag (xs.map fun _ => .imm 0) scs =
      some (.ptr h.nextAddr, built h h.nextAddr tag scs (h.nextAddr + 1) (xs.map fun _ => .imm 0)) := by
  have : (xs.map fun _ => Val.imm 0).all (valWellFormed h) = true := by
    simp [List.all_eq_true, valWellFormed]
  simp [heapAlloc, this, built]

/-- Fields of types `ts` read from `vs`. -/
def Reads : List ScalarTy → List Val → List (ScalarTy × BitVec 64) → Prop
  | [], [], [] => True
  | t :: ts, v :: vs, q :: qs => readSc t v = some q ∧ Reads ts vs qs
  | _, _, _ => False

theorem scs_split {W : World} : ∀ {ss : List (ScalarTy × SV)} {scs : List (ScalarTy × BitVec 64)}, FieldsRel W ss scs →
    ∃ vs, SVsRel W (ss.map (·.2)) vs ∧ Reads (ss.map (·.1)) vs scs
  | [], [], _ => ⟨[], trivial, trivial⟩
  | _ :: _, _ :: _, ⟨⟨v, a, b⟩, r⟩ => by
    obtain ⟨vs, c, d⟩ := scs_split r
    exact ⟨v :: vs, ⟨a, c⟩, b, d⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem scs_join {W : World} : ∀ {ts : List ScalarTy} {svs : List SV} {vs : List Val}
    {scs : List (ScalarTy × BitVec 64)}, SVsRel W svs vs → Reads ts vs scs → FieldsRel W (ts.zip svs) scs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, v :: _, _ :: _, h, h' => ⟨⟨v, h.1, h'.1⟩, scs_join h.2 h'.2⟩
  | _ :: _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim
  | [], _, _ :: _, _, _, h => by cases h
  | [], [], [], _ :: _, _, h => h.elim
  | _ :: _, _, [], _, _, h => by cases h
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-- The variables `ys` hold `vs`. -/
abbrev VarsRel (W : World) (ys : List VarId) (vs : List Val) : Prop := All2 (fun y v => SVRel W (.var y) v) ys vs

theorem varsRel_mono {W W' : World} (h : W.Le W') {ys : List VarId} {vs : List Val} (H : VarsRel W ys vs) :
    VarsRel W' ys vs := All2.mono (fun _ _ => svRel_mono h) H

theorem varsRel_vals {W : World} : ∀ {ys : List VarId} {vs : List Val}, VarsRel W ys vs →
    ∃ ws, ys.mapM W.env.lookup? = some ws ∧ ValsRel W.ρ vs ws ∧
      All2 (fun y w => y < W.n ∧ W.env.lookup? y = some w) ys ws
  | [], [], _ => ⟨[], rfl, trivial, trivial⟩
  | _ :: _, _ :: _, ⟨⟨a, w, b, c⟩, r⟩ => by
    obtain ⟨ws, d, e, f⟩ := varsRel_vals r
    exact ⟨w :: ws, by simp [List.mapM_cons, b, d], ⟨c, e⟩, ⟨a, b⟩, f⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem reads_mapM {W : World} : ∀ {ys : List VarId} {ts : List ScalarTy} {vs : List Val}
    {scs : List (ScalarTy × BitVec 64)}, VarsRel W ys vs → Reads ts vs scs →
    (ys.zip ts).mapM (scRead W.env) = some scs
  | [], [], [], [], _, _ => rfl
  | y :: ys, t :: ts, v :: vs, q :: qs, ⟨⟨_, w, b, c⟩, r⟩, ⟨h, h'⟩ => by
    have hv : ∀ a, v ≠ .ptr a := fun a e => by subst e; cases h
    rw [valRel_nonptr hv c] at b
    simp only [List.zip_cons_cons, List.mapM_cons, scRead_eq, b, Option.bind_some, h, Option.bind_eq_bind,
      reads_mapM r h']
    rfl
  | _ :: _, _, [], _, h, _ => h.elim
  | [], _, _ :: _, _, h, _ => h.elim
  | [], _ :: _, [], _, _, h => by cases h
  | [], [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _ :: _, _, _, h => by cases h
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem mapM_const {env : VarEnv} {n : VarId} {v : Val} (h : env.lookup? n = some v) :
    ∀ xs : List VarId, (xs.map fun _ => n).mapM env.lookup? = some (xs.map fun _ => v)
  | [] => rfl
  | _ :: xs => by simp [List.mapM_cons, h, mapM_const h xs]

/-- The result of `hold`. -/
structure Held (prog : ProgEnv) (n₀ : Nat) (E : List Addr) (W : World) (hR hO : Heap) (a : List Step) (n' : Nat)
    (s' : Cells) (W' : World) (G' : Addr → Bool) (hO' : Heap) : Prop where
  le : W.Le W'
  n : W'.n = n'
  jo : W'.jo = W.jo
  st : St n₀ E W' G' s' hR hO'
  goes : Goes prog W.env W.jo hO a W'.env hO'

theorem Held.trans {n₀ : Nat} {E : List Addr} {W W1 W2 : World} {hR hO h1 h2 : Heap} {a b : List Step} {n1 n2 : Nat}
    {s1 s2 : Cells} {G1 G2 : Addr → Bool} (x : Held prog n₀ E W hR hO a n1 s1 W1 G1 h1)
    (y : Held prog n₀ E W1 hR h1 b n2 s2 W2 G2 h2) : Held prog n₀ E W hR hO (a ++ b) n2 s2 W2 G2 h2 :=
  ⟨x.le.trans y.le, y.n, y.jo.trans x.jo, y.st, x.goes.append (by have := y.goes; rwa [x.jo] at this)⟩

/-- The world after a cell was built: `y` holds the new object. -/
def World.real (W : World) (a b : Addr) (env : VarEnv) (n : Nat) : World :=
  { W with ρ := allocMap W.ρ a b, env, n }

mutual
theorem hold_ok (hs : SetterOK prog) {n₀ : Nat} {E : List Addr} {hR : Heap} : ∀ (f : Nat) (s : Cells) (sv : SV)
    {W : World} {G : Addr → Bool} {hO : Heap} {v : Val} {y : VarId} {a : List Step} {n' : Nat} {s' : Cells},
    hold f W.n s sv = some (y, a, n', s') → St n₀ E W G s hR hO → SVRel W sv v →
    ∃ W' G' hO', Held prog n₀ E W hR hO a n' s' W' G' hO' ∧ SVRel W' (.var y) v
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [hold] at h
  | f + 1, s, .var x, W, G, hO, v, y, a, n', s', h, H, hv => by
    simp only [hold, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨W, G, hO, ⟨.refl _, rfl, rfl, H, Goes.nil⟩, hv⟩
  | f + 1, s, .lit l, W, G, hO, v, y, a, n', s', h, H, hv => by
    simp only [hold, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨W.bind (evalLit l), G, hO, ⟨W.le_bind _, rfl, rfl, H.bind _, fun k R e => .letLit e⟩,
      Nat.lt_succ_self _, evalLit l, ?_, ?_⟩
    · simp only [World.bind, lookup_bind, ↓reduceIte]
    · rw [show v = evalLit l from hv]; exact valRel_refl_nonptr (evalLit_ne_ptr l)
  | f + 1, s, .cell c, W, G, hO, v, y, a, n', s', h, H, hv => by
    obtain ⟨hc, rfl⟩ := hv
    simp only [hold] at h
    split at h
    · rename_i y' hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨W, G, hO, ⟨.refl _, rfl, rfl, H, Goes.nil⟩, H.real _ _ hg⟩
    · rename_i rc tag objs scs hg
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨xs, a1, n1, s1, h1, ys, a2, n2, s2, h2, h⟩ := h
      split at h
      case isFalse => cases h
      rename_i hcond
      obtain ⟨rfl, htg, hlen, hg2⟩ := hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨-, o, hl, hrc, htag, hos, hss, hpers⟩ := H.virt _ _ _ _ _ hg
      obtain ⟨scs0, hss, hsc⟩ := hss
      obtain ⟨vs0, hs1, hs2⟩ := scs_split hss
      obtain ⟨W1, G1, hO1, K1, hx⟩ := holdAll_ok hs f s objs h1 H hos
      obtain rfl := K1.n
      obtain ⟨W2, G2, hO2, K2, hy⟩ := holdAll_ok hs f s1 _ h2 K1.st (svsRel_mono K1.le hs1)
      obtain rfl := K2.n
      have hx := varsRel_mono K2.le hx
      have K := K1.trans K2
      have hαc : W2.α c = W.α c := K.le.al _ hc
      obtain ⟨hgc, o', hl', -⟩ := K.st.virt _ _ _ _ _ hg2
      rw [hαc] at hgc hl'
      obtain rfl : o' = o := Option.some.inj (hl'.symm.trans hl)
      obtain ⟨ws, hm, hvals, hall⟩ := varsRel_vals hx
      let b := hO2.nextAddr
      obtain ⟨hext, hrel⟩ := K.st.rel.reveal (o' := ⟨1, tag, ws, o'.scalars, false⟩) hgc hl ⟨hrc.symm, htag.symm, rfl, hvals, hpers.symm⟩
      let env1 := (W2.env.bind W2.n (.imm 0)).bind (W2.n + 1) (.ptr b)
      have look : ∀ z, z < W2.n → env1.lookup? z = W2.env.lookup? z := fun z hz => by
        exact (lookup_bind_lt _ _ (Nat.lt_succ_of_lt hz)).trans (lookup_bind_lt _ _ hz)
      obtain ⟨env', e1, e2, e3⟩ := fill_ok hs htg (jo := W2.jo) (h := hO2) (b := b) (tag := tag) (N := b + 1)
        (scs := o'.scalars) (y := W2.n + 1) xs ws (W2.n + 2) 0 [] env1 _ _ rfl (Nat.lt_succ_self _)
        (by simp only [env1, lookup_bind, ↓reduceIte])
        (All2.mono (fun z w ⟨p, q⟩ => ⟨Nat.lt_add_right 2 p, (look z p).trans q⟩) hall) rfl (by omega)
      let W3 := W2.real (W.α c) b env' (fill (W2.n + 1) (W2.n + 2) 0 xs).2
      have le3 : W2.Le W3 := ⟨hext, by show W2.n ≤ (fill (W2.n + 1) (W2.n + 2) 0 xs).2; omega, fun z hz => (e2 z (Nat.lt_add_right 2 hz)).trans (look z hz),
        fun _ _ => rfl, fun _ _ => rfl⟩
      have hreal : SVRel W3 (.var (W2.n + 1)) (.ptr (W.α c)) :=
        ⟨by show W2.n + 1 < (fill (W2.n + 1) (W2.n + 2) 0 xs).2; omega, .ptr b, (e2 _ (Nat.lt_succ_self _)).trans (lookup_bind_self _ _ _),
          b, by show allocMap _ _ _ _ = _; simp only [allocMap, ↓reduceIte], rfl⟩
      refine ⟨W3, less G2 (W.α c), built hO2 b tag o'.scalars (b + 1) ws, ⟨K.le.trans le3, rfl, K.jo, ?_, ?_⟩, hreal⟩
      · -- the state
        have key : ∀ {c' x}, (s2.set c (.real (W2.n + 1))).get c' = some x →
            (c' = c ∧ x = .real (W2.n + 1)) ∨ (c' ≠ c ∧ s2.get c' = some x) := by
          intro c' x e
          rw [get_set] at e
          split at e
          · cases e; exact .inl ⟨by assumption, rfl⟩
          · exact .inr ⟨by assumption, e⟩
        have hnc : W.α c ∉ E := H.apart _ _ _ _ _ hg
        refine ⟨hrel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c' x e
          rcases key e with ⟨rfl, _⟩ | ⟨_, e⟩
          · exact Nat.lt_of_lt_of_le hc (K.le.trans le3).n
          · exact Nat.lt_of_lt_of_le (K.st.lt _ _ e) le3.n
        · intro c' _ _ _ _ e
          rcases key e with ⟨rfl, e0⟩ | ⟨hne, e⟩
          · cases e0
          · obtain ⟨p, o1, q, r1, r2, r3, r4, r5⟩ := K.st.virt _ _ _ _ _ e
            refine ⟨?_, o1, q, r1, r2, svsRel_mono le3 r3, scsRel_mono le3 r4, r5⟩
            have : W2.α c' ≠ W.α c := fun x => hne (K.st.inj _ _ _ _ _ _ _ _ _ _ e hg2 (x.trans hαc.symm))
            show (W2.α c' != W.α c && G2 (W2.α c')) = true
            simp [this, p]
        · intro c' y e
          rcases key e with ⟨rfl, e0⟩ | ⟨_, e⟩
          · cases e0; show SVRel W3 _ (.ptr (W2.α c')); rw [hαc]; exact hreal
          · exact svRel_mono le3 (K.st.real _ _ e)
        · intro c1 c2 _ _ _ _ _ _ _ _ e1 e2 x
          rcases key e1 with ⟨_, e0⟩ | ⟨_, e1⟩
          · cases e0
          rcases key e2 with ⟨_, e0⟩ | ⟨_, e2⟩
          · cases e0
          exact K.st.inj _ _ _ _ _ _ _ _ _ _ e1 e2 x
        · intro a' e
          have : a' ≠ W.α c := fun x => hnc (x ▸ e)
          simp [less, this, K.st.taken _ e]
        · intro c' _ _ _ _ e
          rcases key e with ⟨_, e0⟩ | ⟨_, e⟩
          · cases e0
          · exact K.st.apart _ _ _ _ _ e
        · intro a' o1 hg' hl1
          simp only [less, Bool.and_eq_true, bne_iff_ne] at hg'
          refine (K.st.tight a' o1 hg'.2 hl1).imp_left ?_
          rintro ⟨c', _, _, _, _, e, x⟩
          exact ⟨c', _, _, _, _, by
            rw [get_set, ite_eq_right fun y => hg'.1 (by rw [← x, y, hαc])]; exact e, x⟩
      · -- the code
        refine K.goes.append ?_
        intro k R e
        rw [← K.jo]
        simp only [wrap]
        refine .letLit (.alloc (objVals := xs.map fun _ => .imm 0) (scPairs := scs0) ?_ ?_ (alloc_empty hO2 tag _ xs) ?_)
        · exact mapM_const (by simp only [lookup_bind, ↓reduceIte, evalLit]) xs
        · have hy' : VarsRel (W2.bind (.imm 0)) ys vs0 := varsRel_mono (W2.le_bind _) hy
          exact reads_mapM hy' hs2
        · have := e3 k R
          simp only [List.nil_append] at this
          rw [← hsc]
          exact this (by rw [show W2.jo = W3.jo from rfl]; exact (show W3.jo = W.jo from K.jo) ▸ e)
    · cases h

theorem holdAll_ok (hs : SetterOK prog) {n₀ : Nat} {E : List Addr} {hR : Heap} : ∀ (f : Nat) (s : Cells) (svs : List SV)
    {W : World} {G : Addr → Bool} {hO : Heap} {vs : List Val} {ys : List VarId} {a : List Step} {n' : Nat}
    {s' : Cells}, holdAll f W.n s svs = some (ys, a, n', s') → St n₀ E W G s hR hO → SVsRel W svs vs →
    ∃ W' G' hO', Held prog n₀ E W hR hO a n' s' W' G' hO' ∧ VarsRel W' ys vs
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [holdAll] at h
  | f + 1, s, [], W, G, hO, [], ys, a, n', s', h, H, _ => by
    simp only [holdAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨W, G, hO, ⟨.refl _, rfl, rfl, H, Goes.nil⟩, trivial⟩
  | f + 1, s, sv :: svs, W, G, hO, v :: vs, ys, a, n', s', h, H, ⟨hv, hvs⟩ => by
    simp only [holdAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨y, a1, n1, s1, h1, ys', a2, n2, s2, h2, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨W1, G1, hO1, K1, hy⟩ := hold_ok hs f s sv h1 H hv
    obtain rfl := K1.n
    obtain ⟨W2, G2, hO2, K2, hys⟩ := holdAll_ok hs f s1 svs h2 K1.st (svsRel_mono K1.le hvs)
    exact ⟨W2, G2, hO2, K1.trans K2, svRel_mono K2.le hy, hys⟩
  | _ + 1, _, [], _, _, _, _ :: _, _, _, _, _, _, _, h => h.elim
  | _ + 1, _, _ :: _, _, _, _, [], _, _, _, _, _, _, h => h.elim
end

/-! ## Building every object -/

theorem mem_virtuals : ∀ {s : Cells} {c rc tag : Nat} {os : List SV} {ss : List (ScalarTy × SV)},
    s.get c = some (.virt rc tag os ss) → c ∈ virtuals s
  | [], _, _, _, _, _, h => by simp [Cells.get] at h
  | (c', o) :: s, c, rc, tag, os, ss, h => by
    by_cases hc : c' = c
    · subst hc
      simp only [Cells.get, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have h : Cells.get s c = some (.virt rc tag os ss) := by
        simpa [Cells.get, List.find?_cons, hc] using h
      have := mem_virtuals h
      cases o with
      | real _ => exact this
      | virt _ _ _ _ => exact List.mem_cons_of_mem _ this

theorem virtuals_mem : ∀ {s : Cells} {c : Nat}, c ∈ virtuals s → ∃ o, s.get c = some o
  | (c', o) :: s, c, h => by
    by_cases hc : c' = c
    · subst hc; exact ⟨o, by simp [Cells.get]⟩
    · have : c ∈ virtuals s := by
        cases o with
        | real _ => exact h
        | virt _ _ _ _ => exact (List.mem_cons.mp h).resolve_left (Ne.symm hc)
      obtain ⟨o', e⟩ := virtuals_mem this
      exact ⟨o', by simpa [Cells.get, List.find?_cons, hc] using e⟩

theorem holdCells_ok (hs : SetterOK prog) {n₀ : Nat} {E : List Addr} {hR : Heap} : ∀ (cs : List Nat) (s : Cells)
    {W : World} {G : Addr → Bool} {hO : Heap} {a : List Step} {n' : Nat} {s' : Cells},
    holdCells W.n s cs = some (a, n', s') → St n₀ E W G s hR hO → (∀ c ∈ cs, c < W.n) →
    ∃ W' G' hO', Held prog n₀ E W hR hO a n' s' W' G' hO'
  | [], s, W, G, hO, a, n', s', h, H, _ => by
    simp only [holdCells, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨W, G, hO, .refl _, rfl, rfl, H, Goes.nil⟩
  | c :: cs, s, W, G, hO, a, n', s', h, H, hc => by
    simp only [holdCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨y, a1, n1, s1, h1, a2, n2, s2, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨W1, G1, hO1, K1, _⟩ := hold_ok hs _ s _ h1 H ⟨hc c List.mem_cons_self, rfl⟩
    obtain rfl := K1.n
    obtain ⟨W2, G2, hO2, K2⟩ := holdCells_ok hs cs s1 h2 K1.st fun c h =>
      Nat.lt_of_lt_of_le (hc c (List.mem_cons_of_mem _ h)) K1.le.n
    exact ⟨W2, G2, hO2, K1.trans K2⟩

theorem flush_ok (hs : SetterOK prog) {n₀ : Nat} {E : List Addr} {hR : Heap} {s : Cells} {W : World}
    {G : Addr → Bool} {hO : Heap} {a : List Step} {n' : Nat} {s' : Cells} (h : flush W.n s = some (a, n', s'))
    (H : St n₀ E W G s hR hO) : ∃ W' G' hO', Held prog n₀ E W hR hO a n' s' W' G' hO' ∧ NoVirt s' := by
  simp only [flush, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a1, n1, s1, h1, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hv
  cases h
  obtain ⟨W1, G1, hO1, K⟩ := holdCells_ok hs _ s h1 H fun c hc => H.lt _ _ (virtuals_mem hc).choose_spec
  refine ⟨W1, G1, hO1, K, fun c _ _ _ _ e => ?_⟩
  have := mem_virtuals e
  rw [List.isEmpty_iff.mp hv] at this; cases this

/-! ## Reference counts -/

section
variable {n₀ : Nat} {E : List Addr} {W : World} {G : Addr → Bool}

theorem rcInc_nonptr {h h' : Heap} {v : Val} {m : Nat} (hv : ∀ a, v ≠ .ptr a) (hm : m ≠ 0)
    (e : heapRcInc h v m = some h') : h' = h := by
  unfold heapRcInc at e
  rw [ite_eq_right (by simpa using hm)] at e
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | word _ _ => cases e; rfl
  | imm _ => cases e; rfl
  | unit => cases e; rfl

theorem incr_ok {s s' : Cells} {sv : SV} {m : Nat} {a : List Step} {hR hO hR' : Heap} {v : Val}
    (h : incr s sv m = some (a, s')) (H : St n₀ E W G s hR hO) (hv : SVRel W sv v)
    (he : heapRcInc hR v m = some hR') :
    ∃ hO', St n₀ E W G s' hR' hO' ∧ Goes prog W.env W.jo hO a W.env hO' := by
  have var : ∀ y, SVRel W (.var y) v → ∃ hO', St n₀ E W G s hR' hO' ∧
      Goes prog W.env W.jo hO [.inc y m] W.env hO' := by
    rintro y ⟨_, w, hl, hw⟩
    obtain ⟨hO', e, r, S⟩ := H.rel.rcInc hw he
    exact ⟨hO', H.visible r S, fun k R x => .rcInc hl e x⟩
  unfold incr at h
  split at h
  · cases h
  rename_i hm
  have hm : m ≠ 0 := by simpa using hm
  split at h
  · cases h; exact var _ hv
  · cases h
    rw [show v = _ from hv] at he
    rw [rcInc_nonptr (evalLit_ne_ptr _) hm he]
    exact ⟨hO, H, Goes.nil⟩
  · rename_i c
    split at h
    · rename_i y hg
      cases h
      exact var _ (by rw [hv.2]; exact H.real _ _ hg)
    · rename_i rc tag os ss hg
      cases h
      obtain ⟨-, o, hl, rfl, rfl, hos, hss, hpers⟩ := H.virt _ _ _ _ _ hg
      obtain ⟨-, rfl⟩ := hv
      unfold heapRcInc at he
      rw [ite_eq_right (by simpa using hm)] at he
      simp only [hl, hpers, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
      subst he
      exact ⟨hO, H.upd hg (o := { o with rc := o.rc + m, pers := false }) rfl (by have := lookup_rc_pos hl; simp only; omega) hos hss,
        Goes.nil⟩
    · cases h

theorem rcDec_nonptr {h h' : Heap} {v : Val} {m g : Nat} (hv : ∀ a, v ≠ .ptr a) (hm : m ≠ 0)
    (e : heapRcDecAux g h v m = some h') : h' = h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | word _ _ => simp only [heapRcDecAux] at e; cases e; rfl
  | imm _ => simp only [heapRcDecAux] at e; cases e; rfl
  | unit => simp only [heapRcDecAux] at e; cases e; rfl

mutual
theorem decr_ok : ∀ (f : Nat) {s s' : Cells} {sv : SV} {m g : Nat} {a : List Step} {hR hO hR' : Heap} {v : Val},
    decr f s sv m = some (a, s') → St n₀ E W G s hR hO → SVRel W sv v → heapRcDecAux g hR v m = some hR' →
    ∃ hO', St n₀ E W G s' hR' hO' ∧ Goes prog W.env W.jo hO a W.env hO'
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [decr] at h
  | f + 1, s, s', sv, m, g, a, hR, hO, hR', v, h, H, hv, he => by
    have var : ∀ y, SVRel W (.var y) v → ∃ hO', St n₀ E W G s hR' hO' ∧
        Goes prog W.env W.jo hO [.dec y m] W.env hO' := by
      rintro y ⟨_, w, hl, hw⟩
      obtain ⟨hO', e, r, S⟩ := H.rel.rcDecAux _ hw he
      exact ⟨hO', H.visible r S, fun k R x => .rcDec hl (heapRcDec_of_aux e) x⟩
    unfold decr at h
    split at h
    · cases h
    rename_i hm
    have hm : m ≠ 0 := by simpa using hm
    split at h
    · cases h; exact var _ hv
    · cases h
      rw [show v = _ from hv] at he
      rw [rcDec_nonptr (evalLit_ne_ptr _) hm he]
      exact ⟨hO, H, Goes.nil⟩
    · rename_i c
      split at h
      · rename_i y hg
        cases h
        exact var _ (by rw [hv.2]; exact H.real _ _ hg)
      · rename_i rc tag os ss hg
        obtain ⟨-, o, hl, rfl, rfl, hos, hss, hpers⟩ := H.virt _ _ _ _ _ hg
        obtain ⟨-, rfl⟩ := hv
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, hpers, Bool.false_eq_true, ↓reduceIte] at he
        split at h
        · rename_i hlt
          cases h
          rw [ite_eq_right (by omega), ite_eq_left hlt] at he
          cases he
          exact ⟨hO, H.upd hg (o := { o with rc := o.rc - (m + 1), pers := false }) rfl (by simp only; omega) hos hss, Goes.nil⟩
        · split at h
          · rename_i hnl heq
            have heq : m + 1 = o.rc := by simpa using heq
            rw [ite_eq_right (by omega), ite_eq_right (by omega)] at he
            cases g with
            | zero => cases he
            | succ g => exact decrAll_ok f h (H.del hg) hos he
          · cases h
      · cases h
  termination_by f => f

theorem decrAll_ok : ∀ (f : Nat) {s s' : Cells} {svs : List SV} {g : Nat} {a : List Step} {hR hO hR' : Heap}
    {vs : List Val}, decrAll f s svs = some (a, s') → St n₀ E W G s hR hO → SVsRel W svs vs →
    heapRcDecList g hR vs = some hR' → ∃ hO', St n₀ E W G s' hR' hO' ∧ Goes prog W.env W.jo hO a W.env hO'
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [decrAll] at h
  | f + 1, s, s', [], g, a, hR, hO, hR', [], h, H, _, he => by
    simp only [decrAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [heapRcDecList, Option.some.injEq] at he
    exact ⟨hO, he ▸ H, Goes.nil⟩
  | f + 1, s, s', sv :: svs, g, a, hR, hO, hR', v :: vs, h, H, ⟨hv, hvs⟩, he => by
    simp only [decrAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨a1, s1, h1, a2, s2, h2, rfl, rfl⟩ := h
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨hR1, e1, e2⟩ := he
    obtain ⟨hO1, H1, g1⟩ := decr_ok f h1 H hv e1
    obtain ⟨hO2, H2, g2⟩ := decrAll_ok f h2 H1 hvs e2
    exact ⟨hO2, H2, g1.append g2⟩
  | _ + 1, _, _, [], _, _, _, _, _, _ :: _, _, _, h, _ => h.elim
  | _ + 1, _, _, _ :: _, _, _, _, _, _, [], _, _, h, _ => h.elim
  termination_by f => f
end

/-! ## Operations on virtual objects -/

theorem norm_ok {s : Cells} {hR hO : Heap} (H : St n₀ E W G s hR hO) {sv : SV} {v : Val} (hv : SVRel W sv v) :
    SVRel W (norm s sv) v := by
  unfold norm
  split
  · split
    · rename_i hg; rw [hv.2]; exact H.real _ _ hg
    · exact hv
  · exact hv

theorem norms_ok {s : Cells} {hR hO : Heap} (H : St n₀ E W G s hR hO) {svs : List SV} {vs : List Val}
    (hv : SVsRel W svs vs) : SVsRel W (svs.map (norm s)) vs :=
  All2.map_left.mpr (All2.mono (fun _ _ => norm_ok H) hv)

theorem clamp64 {s : ScalarTy} (h : s.bits = 64) (b : BitVec 64) : s.clamp b = b := by
  apply BitVec.eq_of_toNat_eq
  rw [clamp_toNat, h, Nat.mod_eq_of_lt b.isLt]

theorem scalarAt_ok : ∀ {ss : List (ScalarTy × SV)} {scs : List (ScalarTy × BitVec 64)} {off : Nat} {t : ScalarTy}
    {sv : SV} {b : BitVec 64}, FieldsRel W ss scs → scalarAt off t ss = some sv →
    lookupScalarAtByte? off t (layoutScalars scs) = some b → SVRel W sv (.word t b)
  | [], _, _, _, _, _, _, h, _ => by simp [scalarAt] at h
  | _ :: _, [], _, _, _, _, h, _, _ => h.elim
  | (t', sv') :: ss, q :: scs, off, t, sv, b, ⟨⟨v, hv, hr⟩, hrest⟩, h, h' => by
    cases v with
    | ptr _ => cases hr
    | imm _ => cases hr
    | unit => cases hr
    | word t3 b3 =>
    simp only [readSc] at hr
    split at hr
    case isFalse => cases hr
    rename_i h3
    cases hr
    have e2 : t' = t3 := by cases t' <;> cases t3 <;> first | rfl | cases h3
    subst e2
    rw [layout_cons] at h'
    cases off with
    | zero =>
      simp only [scalarAt] at h
      split at h
      case isFalse => cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      cases h
      have e1 : t' = t := by cases t' <;> cases t <;> first | rfl | cases hc1
      subst e1
      rw [lookup_slotBytes, clamp64 hc2, clamp64 hc2] at h'
      cases h'
      exact hv
    | succ off =>
      simp only [scalarAt] at h
      split at h
      · cases h
      · rename_i hlt
        have hd := lookup_drop _ t'.byteSize (off + 1 - t'.byteSize) t _
          (drop_slotBytes (t', t'.clamp b3) (layoutScalars scs))
        rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] at hd
        exact scalarAt_ok hrest h (hd.symm.trans h')

theorem clamp_twice (s : ScalarTy) (b : BitVec 64) : s.clamp (s.clamp b) = s.clamp b := by
  unfold ScalarTy.clamp; rw [BitVec.and_assoc, BitVec.and_self]

theorem scalarTy_eq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | cases h

theorem scalarTy_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem foldLit_ok {op : PrimOp} {ls : List Lit} {l : Lit} (h : foldLit op ls = some l) :
    evalPrimOp op (ls.map evalLit) {} = some (evalLit l) := by
  unfold foldLit at h
  split at h
  · split at h
    · rename_i s s1 a s2 b hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨h1, h2⟩ := hc
      cases scalarTy_eq h1; cases scalarTy_eq h2
      cases h
      simp only [List.map, evalLit, evalPrimOp, scalarTy_self, Bool.and_self, ↓reduceIte, clamp_twice]
      split <;> rfl
    · cases h
  · split at h
    · rename_i s s1 a s2 b hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨h1, h2⟩ := hc
      cases scalarTy_eq h1; cases scalarTy_eq h2
      cases h
      simp only [List.map, evalLit, evalPrimOp, scalarTy_self, Bool.and_self, ↓reduceIte, clamp_twice]
      split <;> rfl
    · cases h
  · cases h; rfl
  · split at h
    · rename_i s s1 a hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h1, hb⟩ := hc
      cases scalarTy_eq h1
      cases h
      simp [evalLit, evalPrimOp, hb, clamp_twice, scalarTy_self]
    · cases h
  · split at h
    · rename_i s n hb
      cases h
      simp [evalLit, evalPrimOp, hb]
    · cases h
  · cases h

theorem pickLit_ok {l : Lit} {b : Code} {d : Option Code} (h : Heap) (env : VarEnv) :
    ∀ {alts}, pickLit l alts d = some b → matchCases (evalLit l) h env alts d = some (env, b)
  | [], hp => by simp only [pickLit] at hp; subst hp; rfl
  | .litAlt l' b' :: r, hp => by
    have e : (evalLit l'.normalized == evalLit l) = (l'.normalized == l.normalized) := by
      cases l' <;> cases l <;> simp only [evalLit, Lit.normalized, clamp_twice] <;> rfl
    simp only [pickLit] at hp
    simp only [matchCases, e]
    split at hp
    · rename_i hc; cases hp; rw [ite_eq_left hc]
    · rename_i hc; rw [ite_eq_right hc]; exact pickLit_ok h env hp
  | .ctorAlt t os ss b' :: r, hp => by
    simp only [pickLit] at hp
    split at hp
    · simp only [matchCases, evalLit]
      split at hp
      · rename_i hc; cases hp; rw [ite_eq_left hc]
      · rename_i hc; rw [ite_eq_right hc]; exact pickLit_ok h env hp
    · cases hp

theorem litsOf_ok : ∀ {svs : List SV} {ls : List Lit} {vs : List Val}, litsOf svs = some ls → SVsRel W svs vs →
    vs = ls.map evalLit
  | [], ls, [], h, _ => by simp [litsOf] at h; subst h; rfl
  | .lit l :: r, ls, v :: vs, h, ⟨a, b⟩ => by
    simp only [litsOf, Option.map_eq_some_iff] at h
    obtain ⟨ls', h, rfl⟩ := h
    rw [litsOf_ok h b, show v = evalLit l from a]; rfl
  | .var _ :: _, _, _, h, _ => by simp [litsOf] at h
  | .cell _ :: _, _, _, h, _ => by simp [litsOf] at h
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim

theorem noPtr_lits (ls : List Lit) : NoPtr (ls.map evalLit) := by
  intro a h
  obtain ⟨l, _, e⟩ := List.mem_map.mp h
  exact evalLit_ne_ptr l a e

theorem fold_ok {s : Cells} {op : PrimOp} {svs : List SV} {sv : SV} {hR hO : Heap} {vs : List Val} {v : Val}
    (h : fold s op svs = some sv) (H : St n₀ E W G s hR hO) (hvs : SVsRel W svs vs)
    (he : evalPrimOp op vs hR = some v) : SVRel W sv v := by
  unfold fold at h
  split at h
  · -- copy
    cases h
    match vs, hvs with
    | [v'], ⟨hv, _⟩ =>
      simp only [evalPrimOp] at he
      split at he
      · cases he; exact hv
      · cases he
  · rename_i op c _
    match vs, hvs with
    | [v'], ⟨hv, _⟩ =>
    obtain ⟨_, rfl⟩ := hv
    split at h
    · rename_i rc tag os ss hg
      obtain ⟨-, o, hl, rfl, rfl, hos, hss, hpers⟩ := H.virt _ _ _ _ _ hg
      split at h
      · simp only [evalPrimOp, hl, Option.bind_some] at he
        exact hos.get h he
      · split at h
        · cases h
        rename_i hlt
        rw [hos.length] at h hlt
        simp only [evalPrimOp, hl, Option.bind_eq_bind, Option.bind_some, hlt, ↓reduceIte,
          Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨b, hb, rfl⟩ := he
        obtain ⟨scs, hf, e⟩ := hss
        exact scalarAt_ok hf h (e ▸ hb)
      · cases h
        simp only [evalPrimOp, hl, Option.map_some, Option.some.injEq] at he
        exact he.symm
      · cases h
        simp only [evalPrimOp, hl, Option.map_some, Option.some.injEq] at he
        rw [← he]
        show Val.word .i8 _ = Val.word .i8 (ScalarTy.i8.clamp _)
        congr 1
        split <;> rfl
      · cases h
    · cases h
  · rename_i op a r _ _
    split at h
    · rename_i ls hls
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨l, h1, rfl⟩ := h
      rw [litsOf_ok hls hvs, evalPrimOp_noPtr_indep _ _ _ {} (noPtr_lits ls), foldLit_ok h1] at he
      cases he
      rfl
    · cases h
  · cases h

theorem store_ok {s s' : Cells} {svs : List SV} {hR hO : Heap} {vs : List Val} {Q : Val → Heap → Prop}
    (hs : SetterStep prog.extCall) (h : store s svs = some s') (H : St n₀ E W G s hR hO) (hvs : SVsRel W svs vs)
    (hx : prog.extCall setter vs hR Q) : ∃ hR', Q .unit hR' ∧ St n₀ E W G s' hR' hO := by
  unfold store at h
  split at h
  · rename_i c i sv
    split at h
    · rename_i rc tag os ss hg
      dsimp only at h
      split at h
      case isFalse => cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hi⟩, ht⟩, hn⟩ := hc
      cases h
      match vs, hvs with
      | [_, _, v], ⟨⟨_, e1⟩, e2, hv, _⟩ =>
        subst e1
        rw [show _ = evalLit _ from e2] at hx
        obtain ⟨-, o, hl, hrc, rfl, hos, hss, hpers⟩ := H.virt _ _ _ _ _ hg
        have hq := (hs _ _ v hR o Q hl hrc (by rw [← hos.length]; exact hi) ht (by rw [← hos.length]; exact hn)).1 hx
        refine ⟨_, hq, ?_⟩
        have := H.upd hg (o := { o with objs := o.objs.set (ScalarTy.i32.clamp i).toNat v })
          hpers (by simp only [hrc, Nat.le_refl]) (hos.set hv _) hss
        simpa only [hrc] using this
    · cases h
  · cases h

theorem delete_ok {s s' : Cells} {svs : List SV} {hR hO : Heap} {vs : List Val} {Q : Val → Heap → Prop}
    (hs : RuntimeStep prog.extCall) (h : delete s svs = some s') (H : St n₀ E W G s hR hO) (hvs : SVsRel W svs vs)
    (hx : prog.extCall deleter vs hR Q) : ∃ hR', Q .unit hR' ∧ St n₀ E W G s' hR' hO := by
  unfold delete at h
  split at h
  · rename_i c
    split at h
    · rename_i rc tag os ss hg
      cases h
      match vs, hvs with
      | [_], ⟨⟨_, e1⟩, _⟩ =>
        subst e1
        obtain ⟨-, o, hl, -, -, -, -, hpers⟩ := H.virt _ _ _ _ _ hg
        exact ⟨_, hs.del _ _ o Q hl hpers hx, H.del hg⟩
    · cases h
  · cases h

/-- A call of the runtime that only changes a virtual object. -/
theorem shim_ok {fn : String} {s s' : Cells} {svs : List SV} {hR hO : Heap} {vs : List Val} {Q : Val → Heap → Prop}
    (hs : RuntimeStep prog.extCall) (h : shim fn s svs = some s') (H : St n₀ E W G s hR hO) (hvs : SVsRel W svs vs)
    (hx : prog.extCall fn vs hR Q) : ∃ hR', Q .unit hR' ∧ St n₀ E W G s' hR' hO := by
  unfold shim at h
  split at h
  · rename_i e; exact store_ok hs.store h H hvs (beq_iff_eq.mp e ▸ hx)
  · split at h
    · rename_i e; exact delete_ok hs h H hvs (beq_iff_eq.mp e ▸ hx)
    · cases h
end

end

end LeanNative.Proofs.Passes.UnpackState
