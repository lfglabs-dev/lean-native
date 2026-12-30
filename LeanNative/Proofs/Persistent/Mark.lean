import LeanNative.Proofs.Passes.HeapRename
import LeanNative.Semantics.Persistent

/-!
# What marking does (`LeanNative.Proofs.Persistent.Mark`)

- `markPersistent_closed`: after it, `v` is marked. If what a marked cell points to was marked before, it still is.
  Without that premise it is false (`Witness.open_heap_stays_open`).
- `markPersistent_cell`: a cell keeps its contents; at most it gets the mark.
- `markPersistent_frame`: a cell that `v` does not reach is unchanged.
- `markPersistent_total`: it succeeds on every heap without dangling pointers, so the fuel is enough.
-/

namespace LeanNative.Proofs.Persistent

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

theorem lookup_mark_self (h : Heap) (a : Addr) (o : HeapObj) : (h.writeCell a o.mark).lookup? a = some o.mark :=
  lookup_writeCell_self h a o.mark (by simp [HeapObj.mark, HeapObj.minRc])

theorem marked_mark (h : Heap) (a : Addr) (o : HeapObj) (b : Addr) :
    (h.writeCell a o.mark).Marked b ↔ b = a ∨ h.Marked b := by
  by_cases e : a = b
  · subst e
    exact ⟨fun _ => .inl rfl, fun _ => ⟨_, lookup_mark_self h a o, rfl⟩⟩
  · simp only [Heap.Marked, lookup_writeCell_ne h _ e]
    exact ⟨.inr, fun x => x.resolve_left fun x => e x.symm⟩

/-- `PersClosed` but for the pointers still on the work list. -/
def ClosedUpTo (h : Heap) (vs : List Val) : Prop :=
  ∀ a o, h.lookup? a = some o → o.pers = true → ∀ b, Val.ptr b ∈ o.objs → h.Marked b ∨ Val.ptr b ∈ vs

theorem markAux_closed : ∀ (fuel : Nat) (h : Heap) (vs : List Val) (h' : Heap), ClosedUpTo h vs →
    markPersistentAux fuel h vs = some h' →
      h'.PersClosed ∧ (∀ a, h.Marked a → h'.Marked a) ∧ ∀ a, Val.ptr a ∈ vs → h'.Marked a := by
  intro fuel
  induction fuel with
  | zero =>
    intro h vs h' H e
    cases vs with
    | nil =>
      simp only [markPersistentAux, Option.some.injEq] at e; subst e
      exact ⟨fun a o ho hp b hb => (H a o ho hp b hb).resolve_right (by simp), fun _ => id, by simp⟩
    | cons => simp [markPersistentAux] at e
  | succ f ih =>
    intro h vs h' H e
    cases vs with
    | nil =>
      simp only [markPersistentAux, Option.some.injEq] at e; subst e
      exact ⟨fun a o ho hp b hb => (H a o ho hp b hb).resolve_right (by simp), fun _ => id, by simp⟩
    | cons v vs =>
      cases v with
      | ptr a =>
        simp only [markPersistentAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        split at e
        · rename_i hp
          have hm : h.Marked a := ⟨o, ho, hp⟩
          obtain ⟨h1, h2, h3⟩ := ih h vs h' (fun b o' ho' hp' c hc => by
            rcases H b o' ho' hp' c hc with h | h
            · exact .inl h
            · rcases List.mem_cons.1 h with h | h
              · cases h; exact .inl hm
              · exact .inr h) e
          exact ⟨h1, h2, fun b hb => by
            rcases List.mem_cons.1 hb with hb | hb
            · cases hb; exact h2 _ hm
            · exact h3 _ hb⟩
        · obtain ⟨h1, h2, h3⟩ := ih _ _ h' (fun b o' ho' hp' c hc => by
            rw [marked_mark]
            by_cases e : a = b
            · subst e
              rw [lookup_mark_self] at ho'; cases ho'
              exact .inr (List.mem_append_left _ hc)
            · rw [lookup_writeCell_ne h _ e] at ho'
              rcases H b o' ho' hp' c hc with h | h
              · exact .inl (.inr h)
              · rcases List.mem_cons.1 h with h | h
                · cases h; exact .inl (.inl rfl)
                · exact .inr (List.mem_append_right _ h)) e
          exact ⟨h1, fun b hb => h2 b ((marked_mark h a o b).2 (.inr hb)), fun b hb => by
            rcases List.mem_cons.1 hb with hb | hb
            · cases hb; exact h2 _ ((marked_mark h a o a).2 (.inl rfl))
            · exact h3 _ (List.mem_append_right _ hb)⟩
      | _ =>
        simp only [markPersistentAux] at e
        obtain ⟨h1, h2, h3⟩ := ih h vs h' (fun b o' ho' hp' c hc =>
          (H b o' ho' hp' c hc).imp id fun h => by simpa using h) e
        exact ⟨h1, h2, fun b hb => h3 b (by simpa using hb)⟩

/-- **Marking keeps the invariant** that what a persistent object points to is persistent, and marks `v`. -/
theorem markPersistent_closed {h h' : Heap} {v : Val} (H : h.PersClosed) (e : h.markPersistent v = some h') :
    h'.PersClosed ∧ (∀ a, h.Marked a → h'.Marked a) ∧ ∀ a, v = .ptr a → h'.Marked a := by
  obtain ⟨h1, h2, h3⟩ := markAux_closed _ h [v] h' (fun a o ho hp b hb => .inl (H a o ho hp b hb)) e
  exact ⟨h1, h2, fun a ha => h3 a (by simp [ha])⟩

/-- What marking may do to the cell at one address. -/
def MarkStep (x y : Option HeapObj) : Prop := y = x ∨ ∃ o, x = some o ∧ o.pers = false ∧ y = some o.mark

theorem MarkStep.trans {x y z : Option HeapObj} (h1 : MarkStep x y) (h2 : MarkStep y z) : MarkStep x z := by
  rcases h1 with rfl | ⟨o, rfl, hp, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨o', ho', hp', -⟩
    · exact .inr ⟨o, rfl, hp, rfl⟩
    · cases ho'; simp [HeapObj.mark] at hp'

theorem markAux_cell : ∀ (fuel : Nat) (h : Heap) (vs : List Val) (h' : Heap), markPersistentAux fuel h vs = some h' →
    h'.nextAddr = h.nextAddr ∧ ∀ a, MarkStep (h.lookup? a) (h'.lookup? a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro h vs h' e
    cases vs <;> simp [markPersistentAux] at e
    subst e; exact ⟨rfl, fun _ => .inl rfl⟩
  | succ f ih =>
    intro h vs h' e
    cases vs with
    | nil => simp only [markPersistentAux, Option.some.injEq] at e; subst e; exact ⟨rfl, fun _ => .inl rfl⟩
    | cons v vs =>
      cases v with
      | ptr a =>
        simp only [markPersistentAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        split at e
        · exact ih _ _ _ e
        · rename_i hp
          obtain ⟨h1, h2⟩ := ih _ _ _ e
          refine ⟨h1, fun b => MarkStep.trans ?_ (h2 b)⟩
          by_cases e : a = b
          · subst e
            exact .inr ⟨o, ho, by simpa using hp, lookup_mark_self h a o⟩
          · exact .inl (lookup_writeCell_ne h _ e)
      | _ => simp only [markPersistentAux] at e; exact ih _ _ _ e

/-- **Marking changes no contents**: each cell stays as it is, or it had no mark and gets one. -/
theorem markPersistent_cell {h h' : Heap} {v : Val} (e : h.markPersistent v = some h') :
    h'.nextAddr = h.nextAddr ∧ ∀ a, MarkStep (h.lookup? a) (h'.lookup? a) :=
  markAux_cell _ _ _ _ e

/-- `S` holds every address that a cell of `S` points to. -/
def Reaches (h : Heap) (S : Addr → Prop) : Prop :=
  ∀ a o, h.lookup? a = some o → S a → ∀ b, Val.ptr b ∈ o.objs → S b

theorem markAux_frame (S : Addr → Prop) : ∀ (fuel : Nat) (h : Heap) (vs : List Val) (h' : Heap), Reaches h S →
    (∀ a, Val.ptr a ∈ vs → S a) → markPersistentAux fuel h vs = some h' → ∀ a, ¬ S a → h'.lookup? a = h.lookup? a := by
  intro fuel
  induction fuel with
  | zero =>
    intro h vs h' _ _ e
    cases vs <;> simp [markPersistentAux] at e
    subst e; exact fun _ _ => rfl
  | succ f ih =>
    intro h vs h' R V e
    cases vs with
    | nil => simp only [markPersistentAux, Option.some.injEq] at e; subst e; exact fun _ _ => rfl
    | cons v vs =>
      have V' : ∀ a, Val.ptr a ∈ vs → S a := fun a ha => V a (List.mem_cons_of_mem _ ha)
      cases v with
      | ptr a =>
        simp only [markPersistentAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        have hS : S a := V a (by simp)
        split at e
        · exact ih _ _ _ R V' e
        · intro b hb
          have hne : a ≠ b := fun e => hb (e ▸ hS)
          rw [← lookup_writeCell_ne h o.mark hne]
          refine ih _ _ _ (fun c o' ho' hc d hd => ?_) (fun c hc => ?_) e b hb
          · by_cases e : a = c
            · subst e
              rw [lookup_mark_self] at ho'; cases ho'
              exact R a o ho hS d hd
            · rw [lookup_writeCell_ne h _ e] at ho'
              exact R c o' ho' hc d hd
          · rcases List.mem_append.1 hc with hc | hc
            · exact R a o ho hS c hc
            · exact V' c hc
      | _ => simp only [markPersistentAux] at e; exact ih _ _ _ R V' e

/-- **Marking touches nothing that `v` does not reach.** -/
theorem markPersistent_frame {h h' : Heap} {v : Val} (S : Addr → Prop) (R : Reaches h S) (hv : ∀ a, v = .ptr a → S a)
    (e : h.markPersistent v = some h') {a : Addr} (ha : ¬ S a) : h'.lookup? a = h.lookup? a :=
  markAux_frame S _ _ _ _ R (fun b hb => hv b (List.mem_singleton.1 hb).symm) e a ha

/-- No live cell points to a dead address. -/
def NoDangling (h : Heap) : Prop := ∀ a o, h.lookup? a = some o → ∀ b, Val.ptr b ∈ o.objs → (h.lookup? b).isSome

theorem unmarkedFields_mark {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) (hp : o.pers = false) :
    (h.writeCell a o.mark).unmarkedFields + o.objs.length ≤ h.unmarkedFields := by
  have key : ∀ l : List (Addr × HeapObj),
      ((l.filter (·.1 != a)).map fun c => if c.2.pers then 0 else c.2.objs.length).sum +
        (match l.find? (·.1 == a) with | some c => if c.2.pers then 0 else c.2.objs.length | none => 0) ≤
      (l.map fun c => if c.2.pers then 0 else c.2.objs.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      by_cases e : c.1 = a
      · have hf : ((l.filter (·.1 != a)).map fun c => if c.2.pers then 0 else c.2.objs.length).sum ≤
          (l.map fun c => if c.2.pers then 0 else c.2.objs.length).sum := Nat.le_trans (Nat.le_add_right _ _) ih
        simp only [List.filter_cons, e, bne_self_eq_false, Bool.false_eq_true, if_false, List.find?_cons, beq_self_eq_true,
          List.map_cons, List.sum_cons]
        omega
      · have e1 : (c.1 != a) = true := by simpa using e
        have e2 : (c.1 == a) = false := by simpa using e
        simp only [List.filter_cons, e1, if_true, List.find?_cons, e2, List.map_cons, List.sum_cons]
        omega
  have k := key h.cells
  have hc : h.cells.find? (·.1 == a) = some (a, o) := by
    unfold Heap.lookup? at ho
    split at ho
    · rename_i x y hf
      split at ho <;> cases ho
      have := List.find?_some hf
      simp only [beq_iff_eq] at this; subst this; exact hf
    · cases ho
  rw [hc] at k
  simp only [hp, Bool.false_eq_true, if_false] at k
  simpa [Heap.unmarkedFields, Heap.writeCell, HeapObj.mark] using k

theorem markAux_total : ∀ (fuel : Nat) (h : Heap) (vs : List Val), NoDangling h →
    (∀ a, Val.ptr a ∈ vs → (h.lookup? a).isSome) → h.unmarkedFields + vs.length ≤ fuel →
    ∃ h', markPersistentAux fuel h vs = some h' := by
  intro fuel
  induction fuel with
  | zero =>
    intro h vs _ _ hf
    cases vs with
    | nil => exact ⟨h, by simp [markPersistentAux]⟩
    | cons => simp at hf
  | succ f ih =>
    intro h vs D V hf
    cases vs with
    | nil => exact ⟨h, by simp [markPersistentAux]⟩
    | cons v vs =>
      have V' : ∀ a, Val.ptr a ∈ vs → (h.lookup? a).isSome := fun a ha => V a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons] at hf
      cases v with
      | ptr a =>
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (V a (by simp))
        simp only [markPersistentAux, Option.bind_eq_bind, ho, Option.bind_some]
        by_cases hp : o.pers = true
        · rw [if_pos hp]; exact ih h vs D V' (by omega)
        · rw [if_neg hp]
          have live : ∀ b, (h.lookup? b).isSome → ((h.writeCell a o.mark).lookup? b).isSome := fun b hb => by
            by_cases e : a = b
            · subst e; rw [lookup_mark_self]; rfl
            · rw [lookup_writeCell_ne h _ e]; exact hb
          have hm := unmarkedFields_mark ho (by simpa using hp)
          refine ih _ _ (fun b o' ho' c hc => live c ?_) (fun b hb => live b ?_) (by
            simp only [List.length_append]; omega)
          · by_cases e : a = b
            · subst e
              rw [lookup_mark_self] at ho'; cases ho'
              exact D a o ho c hc
            · rw [lookup_writeCell_ne h _ e] at ho'
              exact D b o' ho' c hc
          · rcases List.mem_append.1 hb with hb | hb
            · exact D a o ho b hb
            · exact V' b hb
      | _ => simp only [markPersistentAux]; exact ih h vs D V' (by omega)

/-- **Marking ends**: the fuel is enough on every heap without dangling pointers. -/
theorem markPersistent_total {h : Heap} {v : Val} (D : NoDangling h) (hv : valWellFormed h v = true) :
    ∃ h', h.markPersistent v = some h' :=
  markAux_total _ h [v] D (fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact hv) (by simp)

end LeanNative.Proofs.Persistent
