import LeanNative.Proofs.Lowering.RtKeeps
import LeanNative.Proofs.Passes.OwnCases2
import LeanNative.Proofs.Passes.PerceusUniqStep

/-!
# A check of the code that gives `Keeps` (`RtCounts`)

`incs W [] c = some w`: on every path of `c`, the amounts of the `rcInc` and the bounds of the called functions add up to at most
`w`. `W` has the bounds. A loop or a recursion passes only if the way from one round to the next costs zero.

`keeps_of_incs`: then a run of `c` keeps every count below `2 ^ 31`, if the start heap leaves room for `w` more, and it
does not change the objects in `P`, if the arguments do not reach them. An object with the persistent mark needs no place in `P`:
its count never changes, so nothing is asked of it, and the function may reach it.

The room in the start heap has to be asked for: `inc_leaves` is one `rcInc` at the limit. The check conservatively rejects
positive-cost cycles, also a loop with `rcInc` and then `rcDec` in each round, where one spare reference would do (this is not proved here).
`loop_leaves` exhibits a loop for which no initial headroom suffices: it returns for each number of rounds, and from each start
count some number of rounds takes it over the limit.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Lowering.ObjRel

/-! ## The check -/

mutual
/-- A bound on the references that a run of the code takes, of all objects together. `W` bounds the functions, `Δ` the join points.
The body of a join point is counted twice: first as if a jump back to it cost nothing, then with that result. -/
def incs (W : String → Option Nat) : List (JoinPointId × Nat) → Code → Option Nat
  | _, .ret _ => some 0
  | _, .unreachable => some 0
  | Δ, .letLit _ _ _ k => incs W Δ k
  | Δ, .letOp _ _ _ _ k => incs W Δ k
  | Δ, .alloc _ _ _ _ k => incs W Δ k
  | Δ, .reuse _ _ _ _ _ k => incs W Δ k
  | Δ, .rcInc _ n k => (incs W Δ k).map (n + ·)
  | Δ, .rcDec _ _ k => incs W Δ k
  | Δ, .call _ _ f _ k => (W f).bind fun w => (incs W Δ k).map (w + ·)
  | Δ, .cases _ alts none => incsAlts W Δ alts
  | Δ, .cases _ alts (some c) => (incsAlts W Δ alts).bind fun w => (incs W Δ c).map (max w)
  | Δ, .jp id _ body k => (incs W ((id, 0) :: Δ.filter (·.1 != id)) body).bind fun w =>
      (incs W ((id, w) :: Δ.filter (·.1 != id)) body).bind fun w' =>
        if w' ≤ w then incs W ((id, w) :: Δ.filter (·.1 != id)) k else none
  | Δ, .jmp id _ => (Δ.find? (·.1 == id)).map (·.2)
  | _, .guard _ _ _ => none

/-- The same for the branches of a `cases`: the largest of them. -/
def incsAlts (W : String → Option Nat) : List (JoinPointId × Nat) → List (Alt Code) → Option Nat
  | _, [] => some 0
  | Δ, .litAlt _ b :: r => (incs W Δ b).bind fun w => (incsAlts W Δ r).map (max w)
  | Δ, .ctorAlt _ _ _ b :: r => (incs W Δ b).bind fun w => (incsAlts W Δ r).map (max w)
end

/-! ## What a run keeps -/

/-- `v` is not a pointer to an object in `P`. -/
def Outside (P : Addr → Prop) (v : Val) : Prop := ∀ a, v = .ptr a → ¬ P a

def EnvOutside (P : Addr → Prop) (env : VarEnv) : Prop := ∀ x ∈ env, Outside P x.2

/-- Every count outside `P` can still be raised `b` times (an object with the persistent mark has no count), no object outside `P` points into `P`, and the objects in `P`
are as they were in `h0`. -/
structure Room (P : Addr → Prop) (h0 : Heap) (b : Nat) (h : Heap) : Prop where
  fresh : b + 1 < 2 ^ 31
  next : ∀ a, P a → a < h.nextAddr
  held : ∀ c, P c.1 → (c ∈ h.cells ↔ c ∈ h0.cells)
  free : ∀ c ∈ h.cells, ¬ P c.1 → (c.2.pers = false → c.2.rc + b < 2 ^ 31) ∧ ∀ v ∈ c.2.objs, Outside P v

/-- What a declared function may do to the heap: the cells at the addresses in `P` are the same before and after, none is
deleted, changed or added. Every other cell after the call has no pointer into `P`. It has the persistent mark, or its count is at most
`w + 1`, or it had no mark before the call either and its count is at most `w` more than then. Nothing is said about the other cells that are gone. -/
structure Raises (P : Addr → Prop) (w : Nat) (h h' : Heap) : Prop where
  next : h.nextAddr ≤ h'.nextAddr
  held : ∀ c, P c.1 → (c ∈ h'.cells ↔ c ∈ h.cells)
  free : ∀ c ∈ h'.cells, ¬ P c.1 → (∀ v ∈ c.2.objs, Outside P v) ∧
    (c.2.pers = true ∨ c.2.rc ≤ w + 1 ∨ ∃ o, (c.1, o) ∈ h.cells ∧ o.pers = false ∧ c.2.rc ≤ o.rc + w)

/-- The law of the declared functions that `keeps_of_incs` assumes: `grow` bounds how often `f` raises one count, if `f` is
called with arguments that do not reach `P`. `ext` may also admit results that raise more: the law only asks that it admits a stronger postcondition
without them. -/
def ExtRaises (grow : String → Option Nat) (P : Addr → Prop)
    (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ f w vals h Q, grow f = some w → (∀ a, P a → a < h.nextAddr) → (∀ v ∈ vals, Outside P v) →
    (∀ c ∈ h.cells, ¬ P c.1 → ∀ v ∈ c.2.objs, Outside P v) → ext f vals h Q →
    ∃ Q', ext f vals h Q' ∧ ∀ v h', Q' v h' → Q v h' ∧ Outside P v ∧ Raises P w h h'

section Lemmas
variable {P : Addr → Prop} {h0 h h' : Heap} {b b' n : Nat} {env env' : VarEnv} {v : Val}

theorem Room.mono (H : Room P h0 b h) (hb : b' ≤ b) : Room P h0 b' h :=
  ⟨by have := H.fresh; omega, H.next, H.held, fun c hc hp => ⟨fun hm => by have := (H.free c hc hp).1 hm; omega, (H.free c hc hp).2⟩⟩

theorem Room.raise {w : Nat} (H : Room P h0 (w + b) h) (R : Raises P w h h') : Room P h0 b h' := by
  refine ⟨by have := H.fresh; omega, fun a ha => Nat.lt_of_lt_of_le (H.next a ha) R.next,
    fun c hp => (R.held c hp).trans (H.held c hp), fun c hc hp => ⟨fun hm => ?_, (R.free c hc hp).1⟩⟩
  rcases (R.free c hc hp).2 with e | e | ⟨o, ho, ho', e⟩
  · rw [hm] at e; cases e
  · have := H.fresh; omega
  · have := (H.free _ ho hp).1 ho'; simp only at this; omega

theorem mem_of_lookup {a : Addr} {o : HeapObj} (e : h.lookup? a = some o) : (a, o) ∈ h.cells := by
  unfold Heap.lookup? at e
  split at e
  · rename_i a' o' hf
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    subst this
    split at e <;> cases e
    exact List.mem_of_find?_eq_some hf
  · cases e

theorem held_write {a : Addr} {o : HeapObj} (ha : ¬ P a) (c : Addr × HeapObj) (hp : P c.1) :
    c ∈ (h.writeCell a o).cells ↔ c ∈ h.cells := by
  have : c.1 ≠ a := fun e => ha (e ▸ hp)
  have hne : c ≠ (a, o) := fun e => this (congrArg Prod.fst e)
  simp [Heap.writeCell, hne, this]

theorem held_erase {a : Addr} (ha : ¬ P a) (c : Addr × HeapObj) (hp : P c.1) : c ∈ (h.eraseCell a).cells ↔ c ∈ h.cells := by
  have : c.1 ≠ a := fun e => ha (e ▸ hp)
  simp [Heap.eraseCell, this]

theorem Room.write {a : Addr} {o : HeapObj} (H : Room P h0 b h) (hb : b' ≤ b) (ha : ¬ P a)
    (ho : o.pers = false → o.rc + b' < 2 ^ 31)
    (hs : ∀ v ∈ o.objs, Outside P v) : Room P h0 b' (h.writeCell a o) := by
  refine ⟨by have := H.fresh; omega, H.next, fun c hp => (held_write ha c hp).trans (H.held c hp), fun c hc hp => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨ho, hs⟩
  · exact (H.mono hb).free c (List.mem_filter.1 hc).1 hp

theorem Room.erase {a : Addr} (H : Room P h0 b h) (ha : ¬ P a) : Room P h0 b (h.eraseCell a) :=
  ⟨H.fresh, H.next, fun c hp => (held_erase ha c hp).trans (H.held c hp),
    fun c hc hp => H.free c (List.mem_filter.1 hc).1 hp⟩

theorem Room.alloc {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} (H : Room P h0 b h)
    (ho : ∀ v ∈ objs, Outside P v) (e : heapAlloc h tag objs scs = some (v, h')) : Room P h0 b h' ∧ Outside P v := by
  obtain ⟨-, rfl, rfl⟩ := Passes.PerceusUniq.heapAlloc_eq e
  have hn : ¬ P h.nextAddr := fun hp => Nat.lt_irrefl _ (H.next _ hp)
  have hw := H.write (o := { rc := 1, tag := tag, objs := objs, scalars := scs }) (Nat.le_refl b) hn
    (fun _ => by have := H.fresh; simp only; omega) ho
  exact ⟨⟨hw.fresh, fun a ha => Nat.lt_succ_of_lt (H.next a ha), hw.held, hw.free⟩, fun a e => by cases e; exact hn⟩

theorem Room.inc (H : Room P h0 (n + b) h) (hv : Outside P v) (e : heapRcInc h v n = some h') : Room P h0 b h' := by
  have H' := H.mono (Nat.le_add_left b n)
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact H'
  · split at e
    · cases e; exact H'
    · cases e; exact H'
    · cases e; exact H'
    · rename_i a
      split at e
      · cases e
      · rename_i o ho
        split at e <;> cases e
        · exact H'
        have hc := H.free _ (mem_of_lookup ho) (hv a rfl)
        exact H.write (Nat.le_add_left b n) (hv a rfl) (fun hm => by have := hc.1 hm; simp only at this ⊢; omega) hc.2

/-- What releasing references keeps: the objects in `P` are those of `h0`, and the count of every other object without the persistent mark has the property `B`,
which holds for all smaller counts too. -/
structure Kept (P : Addr → Prop) (h0 : Heap) (N : Nat) (B : Addr → Nat → Prop) (h : Heap) : Prop where
  next : N ≤ h.nextAddr
  held : ∀ c, P c.1 → (c ∈ h.cells ↔ c ∈ h0.cells)
  free : ∀ c ∈ h.cells, ¬ P c.1 → (c.2.pers = false → B c.1 c.2.rc) ∧ ∀ v ∈ c.2.objs, Outside P v

section Kept
variable {N : Nat} {B : Addr → Nat → Prop}

theorem Kept.write {a : Addr} {o : HeapObj} (H : Kept P h0 N B h) (ha : ¬ P a) (hb : o.pers = false → B a o.rc)
    (hs : ∀ v ∈ o.objs, Outside P v) : Kept P h0 N B (h.writeCell a o) := by
  refine ⟨H.next, fun c hp => (held_write ha c hp).trans (H.held c hp), fun c hc hp => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hb, hs⟩
  · exact H.free c (List.mem_filter.1 hc).1 hp

theorem Kept.erase {a : Addr} (H : Kept P h0 N B h) (ha : ¬ P a) : Kept P h0 N B (h.eraseCell a) :=
  ⟨H.next, fun c hp => (held_erase ha c hp).trans (H.held c hp), fun c hc hp => H.free c (List.mem_filter.1 hc).1 hp⟩

theorem Kept.decList_of {F : Nat} (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, Kept P h0 N B h → Outside P v →
      heapRcDecAux F h v n = some h' → Kept P h0 N B h') : ∀ {vs : List Val} {h h' : Heap}, Kept P h0 N B h →
    (∀ v ∈ vs, Outside P v) → heapRcDecList F h vs = some h' → Kept P h0 N B h'
  | [], _, _, H, _, e => by simp only [heapRcDecList, Option.some.injEq] at e; exact e ▸ H
  | v :: vs, _, _, H, hv, e => by
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e2⟩ := e
    exact Kept.decList_of hA (hA H (hv v (by simp)) e1) (fun u hu => hv u (by simp [hu])) e2

theorem Kept.decAux (hB : ∀ a r r', B a r → r' ≤ r → B a r') : ∀ (F : Nat) {h h' : Heap} {v : Val} {n : Nat},
    Kept P h0 N B h → Outside P v → heapRcDecAux F h v n = some h' → Kept P h0 N B h' := by
  intro F
  induction F with
  | zero =>
    intro h h' v n H hv e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        have hc := H.free _ (mem_of_lookup ho) (hv a rfl)
        split at e
        · cases e; exact H
        split at e
        · cases e
        · split at e <;> cases e
          exact H.write (hv a rfl) (fun hm => hB _ _ _ (hc.1 hm) (Nat.sub_le ..)) hc.2
      | word => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | imm => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | unit => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
  | succ F ih =>
    intro h h' v n H hv e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        have hc := H.free _ (mem_of_lookup ho) (hv a rfl)
        split at e
        · cases e; exact H
        split at e
        · cases e
        · split at e
          · cases e
            exact H.write (hv a rfl) (fun hm => hB _ _ _ (hc.1 hm) (Nat.sub_le ..)) hc.2
          · exact Kept.decList_of ih (H.erase (hv a rfl)) hc.2 e
      | word => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | imm => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | unit => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H

end Kept

theorem Room.kept (H : Room P h0 b h) : Kept P h0 h.nextAddr (fun _ r => r + b < 2 ^ 31) h :=
  ⟨Nat.le_refl _, H.held, H.free⟩

theorem Room.of_kept (H : Room P h0 b h) (K : Kept P h0 h.nextAddr (fun _ r => r + b < 2 ^ 31) h') : Room P h0 b h' :=
  ⟨H.fresh, fun a ha => Nat.lt_of_lt_of_le (H.next a ha) K.next, K.held, K.free⟩

theorem Room.dec (H : Room P h0 b h) (hv : Outside P v) (e : heapRcDec h v n = some h') : Room P h0 b h' :=
  H.of_kept (Kept.decAux (fun _ _ _ l i => by omega) _ H.kept hv e)

/-- `rcDec` raises no count. -/
theorem raises_dec (hF : ∀ c ∈ h.cells, ¬ P c.1 → ∀ v ∈ c.2.objs, Outside P v) (hv : Outside P v)
    (e : heapRcDec h v n = some h') : Raises P 0 h h' := by
  have K : Kept P h h.nextAddr (fun a r => ∃ o, (a, o) ∈ h.cells ∧ o.pers = false ∧ r ≤ o.rc) h' :=
    Kept.decAux (fun _ _ _ ⟨o, ho, m, l⟩ i => ⟨o, ho, m, Nat.le_trans i l⟩) _
      ⟨Nat.le_refl _, fun _ _ => Iff.rfl, fun c hc hp => ⟨fun m => ⟨_, hc, m, Nat.le_refl _⟩, hF c hc hp⟩⟩ hv e
  refine ⟨K.next, K.held, fun c hc hp => ⟨(K.free c hc hp).2, ?_⟩⟩
  cases m : c.2.pers
  · exact .inr (.inr ((K.free c hc hp).1 m))
  · exact .inl rfl

/-- An allocation after steps that raise each count at most `w` times. -/
theorem Raises.alloc {h1 : Heap} {w tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} (R : Raises P w h h1)
    (hn : ∀ a, P a → a < h.nextAddr) (ho : ∀ v ∈ objs, Outside P v) (e : heapAlloc h1 tag objs scs = some (v, h')) :
    Raises P w h h' ∧ Outside P v := by
  obtain ⟨-, rfl, rfl⟩ := Passes.PerceusUniq.heapAlloc_eq e
  have hf : ¬ P h1.nextAddr := fun hp => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hn _ hp) R.next)
  refine ⟨⟨Nat.le_succ_of_le R.next, fun c hp => (held_write (h := h1) hf c hp).trans (R.held c hp), fun c hc hp => ?_⟩,
    fun a e => by cases e; exact hf⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨ho, Or.inr (Or.inl (Nat.le_add_left ..))⟩
  · exact R.free c (List.mem_filter.1 hc).1 hp

theorem Room.reuse {sv : Val} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} (H : Room P h0 b h)
    (hs : Outside P sv) (ho : ∀ v ∈ objs, Outside P v) (e : heapReuse h sv tag objs scs = some (v, h')) :
    Room P h0 b h' ∧ Outside P v := by
  unfold heapReuse at e
  split at e
  · exact H.alloc ho e
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, hl, e⟩ := e
    split at e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hd, e1, e⟩ := e
      have H1 := (H.erase (hs a rfl)).of_kept
        (Kept.decList_of (Kept.decAux (fun _ _ _ l i => by omega) _) (H.erase (hs a rfl)).kept (H.free _ (mem_of_lookup hl) (hs a rfl)).2 e1)
      split at e
      · cases e
      · split at e
        · cases e
          exact ⟨H1.write (Nat.le_refl b) (hs a rfl) (fun _ => by have := H1.fresh; simp only; omega) ho, hs⟩
        · exact H1.alloc ho e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hd, e1, e⟩ := e
      exact (H.dec hs e1).alloc ho e
  · cases e

theorem EnvOutside.get {x : VarId} (he : EnvOutside P env) (e : env.lookup? x = some v) : Outside P v := by
  simp only [VarEnv.lookup?, Option.map_eq_some_iff] at e
  obtain ⟨y, hy, rfl⟩ := e
  exact he y (List.mem_of_find?_eq_some hy)

theorem EnvOutside.bind {x : VarId} (he : EnvOutside P env) (hv : Outside P v) : EnvOutside P (env.bind x v) := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hv
  · exact he y (List.mem_filter.1 hy).1

theorem EnvOutside.mapM (he : EnvOutside P env) : ∀ {xs : List VarId} {vs : List Val}, xs.mapM env.lookup? = some vs →
    ∀ v ∈ vs, Outside P v
  | [], vs, e, v, hv => by simp at e; subst e; cases hv
  | x :: xs, vs, e, v, hv => by
    obtain ⟨u, us, h1, h2, rfl⟩ := Passes.AiPccJoinProofs.mapM_cons_some e
    rcases List.mem_cons.1 hv with rfl | hv
    · exact he.get h1
    · exact EnvOutside.mapM he h2 v hv

theorem EnvOutside.params : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, EnvOutside P env →
    (∀ v ∈ vs, Outside P v) → bindParamList ps vs env = some env' → EnvOutside P env'
  | [], [], _, _, he, _, e => by simp only [bindParamList, Option.some.injEq] at e; exact e ▸ he
  | p :: ps, v :: vs, _, _, he, hv, e =>
    EnvOutside.params (he.bind (hv v (by simp))) (fun u hu => hv u (by simp [hu])) e
  | [], _ :: _, _, _, _, _, e => by simp [bindParamList] at e
  | _ :: _, [], _, _, _, _, e => by simp [bindParamList] at e

theorem Outside.word {s : ScalarTy} {x : BitVec 64} : Outside P (.word s x) := by intro a e; cases e

theorem EnvOutside.foldl {α : Type} {f : α → VarId × Val} : ∀ {l : List α} {env : VarEnv}, EnvOutside P env →
    (∀ x ∈ l, Outside P (f x).2) → EnvOutside P (l.foldl (fun e x => e.bind (f x).1 (f x).2) env)
  | [], _, he, _ => he
  | x :: l, _, he, hl => EnvOutside.foldl (l := l) (he.bind (hl x (by simp))) fun y hy => hl y (by simp [hy])

theorem Room.prim {op : PrimOp} {vals : List Val} (H : Room P h0 b h) (ha : ∀ u ∈ vals, Outside P u)
    (e : evalPrimOp op vals h = some v) : Outside P v := by
  rcases Passes.Own.evalPrimOp_nonptr e with rfl | ⟨i, rfl⟩ | hn
  · rw [Passes.Own.evalPrimOp_copy e] at ha; exact ha v (by simp)
  · obtain ⟨a, o, rfl, hl, hv⟩ := Passes.Own.evalPrimOp_proj e
    exact (H.free _ (mem_of_lookup hl) (ha (.ptr a) (by simp) a rfl)).2 v hv
  · exact fun a e => absurd e (hn a)

/-- The branch that `matchCases` takes is one of those that the check has counted. -/
theorem Room.branch {W : String → Option Nat} {Δ : List (JoinPointId × Nat)} {sv : Val} {d? : Option Code} {c : Code}
    (H : Room P h0 b h) (he : EnvOutside P env) (hs : Outside P sv) :
    ∀ {alts : List (Alt Code)} {w : Nat}, incsAlts W Δ alts = some w → matchCases sv h env alts d? = some (env', c) →
      EnvOutside P env' ∧ ((∃ w', incs W Δ c = some w' ∧ w' ≤ w) ∨ d? = some c)
  | [], _, _, e => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨c', rfl, rfl, rfl⟩ := e
    exact ⟨he, Or.inr rfl⟩
  | .litAlt l body :: r, w, hw, e => by
    simp only [incsAlts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨w1, h1, w2, h2, rfl⟩ := hw
    simp only [matchCases] at e
    split at e
    · cases e; exact ⟨he, Or.inl ⟨w1, h1, Nat.le_max_left ..⟩⟩
    · obtain ⟨a, ⟨w', q, l⟩ | q⟩ := Room.branch H he hs h2 e
      · exact ⟨a, Or.inl ⟨w', q, Nat.le_trans l (Nat.le_max_right ..)⟩⟩
      · exact ⟨a, Or.inr q⟩
  | .ctorAlt tag ob sb body :: r, w, hw, e => by
    simp only [incsAlts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨w1, h1, w2, h2, rfl⟩ := hw
    have next : matchCases sv h env r d? = some (env', c) →
        EnvOutside P env' ∧ ((∃ w', incs W Δ c = some w' ∧ w' ≤ max w1 w2) ∨ d? = some c) := fun e => by
      obtain ⟨a, ⟨w', q, l⟩ | q⟩ := Room.branch H he hs h2 e
      · exact ⟨a, Or.inl ⟨w', q, Nat.le_trans l (Nat.le_max_right ..)⟩⟩
      · exact ⟨a, Or.inr q⟩
    simp only [matchCases] at e
    split at e
    · split at e
      · cases e; exact ⟨he, Or.inl ⟨w1, h1, Nat.le_max_left ..⟩⟩
      · exact next e
    · rename_i a
      split at e
      · cases e
      · rename_i o ho
        have hc := (H.free _ (mem_of_lookup ho) (hs a rfl)).2
        split at e
        · split at e
          · cases e; exact ⟨he, Or.inl ⟨w1, h1, Nat.le_max_left ..⟩⟩
          · split at e
            · split at e <;> try contradiction
              rename_i hf
              cases e
              obtain ⟨_, -, rfl⟩ := ScalarLayout.scalarFields_words hf
              refine ⟨?_, Or.inl ⟨w1, h1, Nat.le_max_left ..⟩⟩
              refine EnvOutside.foldl (f := id) (EnvOutside.foldl (f := id) he fun x hx => hc _ (List.of_mem_zip hx).2)
                fun x hx => ?_
              obtain ⟨y, -, hy⟩ := List.mem_map.1 (List.of_mem_zip hx).2
              exact hy ▸ Outside.word
            · cases e
        · exact next e
    · cases e

end Lemmas

/-! ## The join points in scope -/

mutual
/-- The body of a join point, with the environment that it holds, has the bound `b`. -/
def EntryOK (W : String → Option Nat) (P : Addr → Prop) : JPEntry → Nat → Prop
  | .mk id _ cenv cjps body, b => EnvOutside P cenv ∧ ∃ Δ w, JoinsOK W P cjps Δ ∧
      incs W ((id, b) :: Δ.filter (·.1 != id)) body = some w ∧ w ≤ b

/-- `Δ` has a bound for each join point in scope. -/
def JoinsOK (W : String → Option Nat) (P : Addr → Prop) : List JPEntry → List (JoinPointId × Nat) → Prop
  | [], Δ => Δ = []
  | e :: jps, Δ => ∃ b Δ', Δ = (e.id, b) :: Δ' ∧ EntryOK W P e b ∧ JoinsOK W P jps Δ'
end

section Joins
variable {W : String → Option Nat} {P : Addr → Prop}

theorem JoinsOK.filter {id : JoinPointId} : ∀ {jps : List JPEntry} {Δ}, JoinsOK W P jps Δ →
    JoinsOK W P (jps.filter fun e => e.id != id) (Δ.filter (·.1 != id))
  | [], _, H => by simp only [JoinsOK] at H; subst H; simp [JoinsOK]
  | e :: jps, _, H => by
    simp only [JoinsOK] at H
    obtain ⟨b, Δ', rfl, h1, h2⟩ := H
    have ih := JoinsOK.filter (id := id) h2
    by_cases hi : e.id = id
    · simpa [hi] using ih
    · have hi' : (e.id != id) = true := by simpa using hi
      simp only [List.filter_cons, hi', ↓reduceIte, JoinsOK]
      exact ⟨b, _, rfl, h1, ih⟩

theorem JoinsOK.find {id : JoinPointId} : ∀ {jps : List JPEntry} {Δ e w}, JoinsOK W P jps Δ →
    jps.find? (fun e => e.id == id) = some e → (Δ.find? (·.1 == id)).map (·.2) = some w → EntryOK W P e w
  | [], _, _, _, _, hf, _ => by cases hf
  | e :: jps, _, e', w, H, hf, hw => by
    simp only [JoinsOK] at H
    obtain ⟨b, Δ', rfl, h1, h2⟩ := H
    by_cases hi : e.id = id
    · simp only [List.find?_cons, hi, beq_self_eq_true, Option.some.injEq, Option.map_some] at hf hw
      exact hf ▸ hw ▸ h1
    · have hi' : (e.id == id) = false := by simpa using hi
      simp only [List.find?_cons, hi'] at hf hw
      exact JoinsOK.find h2 hf hw

end Joins

/-! ## The check is enough -/

/-- **Code that passes the check stays in `Safe`**, if `Safe` holds as long as every count outside `P` is below `2 ^ 31` and
the objects in `P` are as they were in `h0`. -/
theorem keeps_of_incs {Safe : SafeHeap} {prog : ProgEnv} {P : Addr → Prop} {h0 h : Heap} {W grow : String → Option Nat}
    {env : VarEnv} {c : Code} {w : Nat} (hS : ∀ h', Room P h0 0 h' → Safe h')
    (hW : ∀ f d w, prog.decls.find? (·.name == f) = some d → W f = some w → ∃ w', incs W [] d.body = some w' ∧ w' ≤ w)
    (hG : ∀ f, prog.decls.find? (·.name == f) = none → W f = grow f) (hX : ExtRaises grow P prog.extCall)
    (hc : incs W [] c = some w) (hr : Room P h0 w h) (he : EnvOutside P env) : Keeps Safe prog env h c := by
  refine ⟨fun env jps h c S => EnvOutside P env ∧ ∃ Δ w K, JoinsOK W P jps Δ ∧ incs W Δ c = some w ∧
    Room P h0 (w + K) h ∧ ∀ v h', Outside P v → Room P h0 K h' → S v h', ?_,
    he, [], w, 0, by simp [JoinsOK], hc, by simpa using hr, fun _ _ _ _ => trivial⟩
  constructor
  case safe =>
    rintro _ _ _ _ _ ⟨-, _, _, _, -, -, H, -⟩
    exact hS _ (H.mono (Nat.zero_le _))
  case ret =>
    rintro _ _ _ _ _ _ ⟨he, _, _, K, -, hw, H, hS⟩ hv
    exact hS _ _ (he.get hv) (H.mono (Nat.le_add_left ..))
  case letLit =>
    rintro _ _ _ _ _ l _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩
    exact ⟨he.bind (by cases l <;> intro a e <;> cases e), Δ, w, K, hJ, by simpa only [incs] using hw, H, hS⟩
  case letOp =>
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hm hv
    exact ⟨he.bind (H.prim (he.mapM hm) hv), Δ, w, K, hJ, by simpa only [incs] using hw, H, hS⟩
  case alloc =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hm - ha
    obtain ⟨H', hv⟩ := H.alloc (he.mapM hm) ha
    exact ⟨he.bind hv, Δ, w, K, hJ, by simpa only [incs] using hw, H', hS⟩
  case reuse =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hx hm - ha
    obtain ⟨H', hv⟩ := H.reuse (he.get hx) (he.mapM hm) ha
    exact ⟨he.bind hv, Δ, w, K, hJ, by simpa only [incs] using hw, H', hS⟩
  case rcInc =>
    rintro _ _ _ _ n _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS'⟩ hx hi
    simp only [incs, Option.map_eq_some_iff] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    exact ⟨fun j h1 hj e => hS _ ((H.mono (b' := j + 0) (by omega)).inc (he.get hx) e),
      he, Δ, w, K, hJ, hw, (H.mono (b' := n + (w + K)) (by omega)).inc (he.get hx) hi, hS'⟩
  case rcDec =>
    rintro _ _ _ _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS'⟩ hx hd
    exact ⟨fun j h1 _ e => hS _ ((H.mono (Nat.zero_le _)).dec (he.get hx) e),
      he, Δ, w, K, hJ, by simpa only [incs] using hw, H.dec (he.get hx) hd, hS'⟩
  case callInternal =>
    rintro _ _ _ _ _ f _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hm hd hb
    simp only [incs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨wf, hf, w, hw, rfl⟩ := hw
    obtain ⟨w', h1, h2⟩ := hW f _ wf hd hf
    exact ⟨EnvOutside.params (fun _ h => by cases h) (he.mapM hm) hb, [], w', w + K, by simp [JoinsOK], h1,
      H.mono (by omega), fun v h' hv hr => ⟨he.bind hv, Δ, w, K, hJ, hw, hr, hS⟩⟩
  case callExtern =>
    rintro _ _ _ _ _ f _ _ _ _ Q ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hm hd hq
    simp only [incs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨wf, hf, w, hw, rfl⟩ := hw
    obtain ⟨Q', h1, h2⟩ := hX f wf _ _ Q (hG f hd ▸ hf) H.next (he.mapM hm) (fun c hc hp => (H.free c hc hp).2) hq
    refine ⟨Q', h1, fun v h' q => ⟨(h2 v h' q).1, he.bind (h2 v h' q).2.1, Δ, w, K, hJ, hw, ?_, hS⟩⟩
    exact (H.mono (b' := wf + (w + K)) (by omega)).raise (h2 v h' q).2.2
  case cases =>
    rintro _ _ _ _ alts d? _ _ _ b ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hx hm
    cases d? with
    | none =>
      simp only [incs] at hw
      obtain ⟨he', ⟨w', h1, h2⟩ | h1⟩ := H.branch he (he.get hx) hw hm
      · exact ⟨he', Δ, w', K, hJ, h1, H.mono (by omega), hS⟩
      · cases h1
    | some c =>
      simp only [incs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hw
      obtain ⟨he', ⟨w', h1, h2⟩ | h1⟩ := H.branch he (he.get hx) hw1 hm
      · exact ⟨he', Δ, w', K, hJ, h1, H.mono (by omega), hS⟩
      · cases h1
        exact ⟨he', Δ, w2, K, hJ, hw2, H.mono (by omega), hS⟩
  case jp =>
    rintro _ _ _ id ps body k _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩
    simp only [incs, Option.bind_eq_some_iff] at hw
    obtain ⟨w0, -, w1, h1, hw⟩ := hw
    split at hw
    · rename_i hl
      refine ⟨he, _, w, K, ?_, hw, H, hS⟩
      simp only [JoinsOK, JPEntry.id]
      exact ⟨w0, _, rfl, by simp only [EntryOK]; exact ⟨he, Δ, w1, hJ, h1, hl⟩, hJ.filter⟩
    · cases hw
  case jmp =>
    rintro _ _ _ id _ _ _ _ _ _ _ _ ⟨he, Δ, w, K, hJ, hw, H, hS⟩ hm hf hb
    simp only [incs] at hw
    have hE := hJ.find hf hw
    have hE' := hE
    simp only [EntryOK] at hE
    obtain ⟨hc, Δ', w', hJ', h1, h2⟩ := hE
    refine ⟨EnvOutside.params hc (he.mapM hm) hb, _, w', K, ?_, h1, H.mono (by omega), hS⟩
    simp only [JoinsOK, JPEntry.id]
    exact ⟨w, _, rfl, hE', hJ'.filter⟩

/-! ## Why the check asks for room, and refuses a loop that raises a count -/

section Limits
variable {Safe : SafeHeap} {prog : ProgEnv}

/-- One object, at address 0, with the count `r`. -/
def oneCell (r : Nat) : Heap := ⟨[(0, ⟨r, 0, [], [], false⟩)], 1⟩

theorem oneCell_inc {r n : Nat} (hr : 0 < r) (hn : n ≠ 0) : heapRcInc (oneCell r) (.ptr 0) n = some (oneCell (r + n)) := by
  have : 1 ≤ r := hr
  simp [heapRcInc, hn, oneCell, Heap.lookup?, Heap.writeCell, this]

/-- One `rcInc` at the limit leaves `Safe`. So no check of the code alone gives `Keeps` for a function that raises a count
of its argument: something has to be asked of the start heap. -/
theorem inc_leaves (hS : ∀ h, Safe h → ∀ c ∈ h.cells, c.2.rc < 2 ^ 31) :
    ¬ Keeps Safe prog [(0, .ptr 0)] (oneCell (2 ^ 31 - 1)) (.rcInc 0 1 (.ret 0)) := by
  rintro ⟨I, hI, h⟩
  have := hS _ (hI.safe (hI.rcInc h rfl (oneCell_inc (by omega) (by omega))).2) _ (List.mem_singleton.2 rfl)
  simp only at this
  omega

/-- The rounds of `loop`: while `i` is not 0, raise the count of `x` and take 1 from `i`. -/
def loopBody : Code :=
  .cases 2 [.litAlt (.word .i64 0) (.ret 0)] <| some <| .rcInc 0 1 <| .letLit 3 (.scalar .i64) (.word .i64 1) <|
    .letOp 4 (.scalar .i64) (.sub .i64) [2, 3] <| .jmp 0 [4]

/-- The body of a function of an object `x` (variable 0) and a number `n` (variable 1). -/
def loop : Code := .jp 0 [{ id := 2, ty := .scalar .i64 }] loopBody (.jmp 0 [1])

def loopStart (n : Nat) : VarEnv := [(1, .word .i64 (BitVec.ofNat 64 n)), (0, .ptr 0)]

def loopEntry (n : Nat) : JPEntry := .mk 0 [{ id := 2, ty := .scalar .i64 }] (loopStart n) [] loopBody

theorem loop_refused (W : String → Option Nat) : incs W [] loop = none := by simp [loop, loopBody, incs, incsAlts]

/-- The environment of `loopBody` when `i` rounds are left. -/
def loopEnv (n i : Nat) : VarEnv := (loopStart n).bind 2 (.word .i64 (BitVec.ofNat 64 i))

theorem loop_first {n r : Nat} {Q : Val → Heap → Prop}
    (H : OmniEval prog (loopEnv n n) [loopEntry n] (oneCell r) loopBody Q) :
    OmniEval prog (loopStart n) [] (oneCell r) loop Q :=
  .jp (.jmp (argVals := [.word .i64 (BitVec.ofNat 64 n)]) rfl rfl rfl H)

theorem i64_clamp (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

theorem word_pred (i : Nat) :
    ScalarTy.i64.clamp (BitVec.ofNat 64 (i + 1) - ScalarTy.i64.clamp 1) = BitVec.ofNat 64 i := by
  rw [i64_clamp, i64_clamp]
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
  omega

theorem loop_step {n i : Nat} {h : Heap} (hi : i + 1 < 2 ^ 64) :
    matchCases (.word .i64 (BitVec.ofNat 64 (i + 1))) h (loopEnv n (i + 1)) [.litAlt (.word .i64 0) (.ret 0)]
      (some <| .rcInc 0 1 <| .letLit 3 (.scalar .i64) (.word .i64 1) <|
        .letOp 4 (.scalar .i64) (.sub .i64) [2, 3] <| .jmp 0 [4]) =
      some (loopEnv n (i + 1), .rcInc 0 1 <| .letLit 3 (.scalar .i64) (.word .i64 1) <|
        .letOp 4 (.scalar .i64) (.sub .i64) [2, 3] <| .jmp 0 [4]) := by
  have hne : (evalLit (Lit.word .i64 0#64).normalized == Val.word .i64 (BitVec.ofNat 64 (i + 1))) = false := by
    refine Bool.eq_false_iff.2 fun e => ?_
    change (ScalarTy.i64 == ScalarTy.i64 && ScalarTy.i64.clamp 0#64 == BitVec.ofNat 64 (i + 1)) = true at e
    have := congrArg BitVec.toNat (eq_of_beq (Bool.and_eq_true_iff.1 e).2)
    simp only [i64_clamp, BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  simp [matchCases, hne]

/-- `loop` returns for every number of rounds, and each round raises the count of `x` once. -/
theorem loop_runs {n : Nat} : ∀ (i r : Nat), 0 < r → i < 2 ^ 64 →
    OmniEval prog (loopEnv n i) [loopEntry n] (oneCell r) loopBody fun v h => v = .ptr 0 ∧ h = oneCell (r + i)
  | 0, r, hr, _ => .cases rfl rfl (.ret rfl (by
      have : 1 ≤ r := hr
      simp [valWellFormed, Heap.isLive, Heap.lookup?, oneCell, this]) ⟨rfl, rfl⟩)
  | i + 1, r, hr, hi => by
    refine .cases rfl (loop_step hi) (.rcInc rfl (oneCell_inc hr (by omega)) (.letLit (.letOp (argVals :=
      [.word .i64 (BitVec.ofNat 64 (i + 1)), .word .i64 (ScalarTy.i64.clamp 1)]) rfl ?_
      (.jmp (argVals := [.word .i64 (BitVec.ofNat 64 i)]) (env' := loopEnv n i) rfl rfl rfl ?_))))
    · simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, word_pred i]
    · have := loop_runs (n := n) i (r + 1) (by omega) (by omega)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- **A loop for which no initial headroom is enough.** From every start count there is a number of rounds for which `loop`
runs and returns, but leaves `Safe`. So for this loop no premise on the start count alone gives `Keeps`: it has to speak of the
number of rounds. Nothing is said about other loops that the check refuses. -/
theorem loop_leaves (hS : ∀ h, Safe h → ∀ c ∈ h.cells, c.2.rc < 2 ^ 31) {r : Nat} (hr : 0 < r) :
    ∃ n, OmniEval prog (loopStart n) [] (oneCell r) loop (fun v h => v = .ptr 0 ∧ h = oneCell (r + n)) ∧
      ¬ Keeps Safe prog (loopStart n) (oneCell r) loop := by
  refine ⟨2 ^ 31 - r, loop_first (loop_runs _ r hr (by omega)), ?_⟩
  rintro ⟨I, hI, h⟩
  have key : ∀ (n i r : Nat) S, 0 < r → i < 2 ^ 64 → I (loopEnv n i) [loopEntry n] (oneCell r) loopBody S →
      r + i < 2 ^ 31 := by
    intro n i
    induction i with
    | zero => intro r S _ _ h; exact hS _ (hI.safe h) _ (List.mem_singleton.2 rfl)
    | succ i ih =>
      intro r S hr hi h
      have h1 := (hI.rcInc (hI.cases h rfl (loop_step hi)) rfl (oneCell_inc hr (by omega))).2
      have h2 := hI.letOp (vals := [.word .i64 (BitVec.ofNat 64 (i + 1)), .word .i64 (ScalarTy.i64.clamp 1)])
        (v := .word .i64 (BitVec.ofNat 64 i)) (hI.letLit h1) rfl
        (by simp only [evalPrimOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, word_pred i])
      have := ih (r + 1) S (by omega) (by omega)
        (hI.jmp (vals := [.word .i64 (BitVec.ofNat 64 i)]) (env' := loopEnv n i) h2 rfl rfl rfl)
      omega
  have := key _ _ r _ hr (by omega)
    (hI.jmp (vals := [.word .i64 (BitVec.ofNat 64 (2 ^ 31 - r))]) (env' := loopEnv _ (2 ^ 31 - r)) (hI.jp h) rfl rfl rfl)
  omega

end Limits

end LeanNative.Proofs.Lowering.RtSim
