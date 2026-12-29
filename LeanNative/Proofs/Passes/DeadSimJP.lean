import LeanNative.Proofs.Passes.DeadRel
import LeanNative.Proofs.Passes.PerceusSimJP

/-!
# Known constructor cells and join points for the reuse simulation (`LeanNative.Proofs.Passes.DeadSimJP`)

`PerceusReuse` fuses only at a variable that it knows to hold a heap constructor cell (`CellHint`). `BoxInv ov env` is the
part of that knowledge that the proof needs: such a variable holds a pointer. The lemmas follow the
updates of the list in `perceusCode`: `forget`, `noteOp`, `noteAlloc`, parameters, alternatives.

`DJPRel P ρ e1 e2` relates join points with bodies related by `P`: `SameBody`, or `PercBody` for the
transformed body.
-/

namespace LeanNative.Proofs.Passes.DeadRel

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop
  (Boxes KnownBox CellHint lookupHint? containsBox forget note noteOp noteAlloc isBox)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-- Every known box is a pointer. -/
def BoxInv (ov : Boxes) (env : VarEnv) : Prop :=
  ∀ e ∈ ov, ∀ v, env.lookup? e.id = some v → ∃ a, v = .ptr a

theorem boxInv_nil (env : VarEnv) : BoxInv [] env := fun _ hm => absurd hm List.not_mem_nil

theorem containsBox_mem {ov : Boxes} {x : VarId} (h : containsBox ov x = true) :
    ∃ ch, (⟨x, ch⟩ : KnownBox) ∈ ov := by
  simp only [containsBox, lookupHint?, Option.isSome_map] at h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  have hm := List.mem_of_find?_eq_some he
  have hid : e.id = x := by simpa using List.find?_some he
  cases e; dsimp only at hid; subst hid; exact ⟨_, hm⟩

theorem mem_forget {ov : Boxes} {x : VarId} {e : KnownBox} (h : e ∈ forget ov x) :
    e ∈ ov ∧ e.id ≠ x := by
  simpa [forget] using h

theorem boxInv_forget {ov : Boxes} {env : VarEnv} (h : BoxInv ov env) (dst : VarId) (v : Val) :
    BoxInv (forget ov dst) (env.bind dst v) := fun e hx w hl => by
  obtain ⟨h1, h2⟩ := mem_forget hx
  rw [lookup_bind] at hl
  simp only [h2, ↓reduceIte] at hl
  exact h e h1 w hl

theorem boxInv_note {ov : Boxes} {env : VarEnv} (h : BoxInv ov env) {x : VarId} (ch : CellHint := {})
    (hx : ∀ v, env.lookup? x = some v → ∃ a, v = .ptr a) : BoxInv (note ov x ch) env :=
  fun e hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h e (mem_forget (List.mem_of_mem_take hy)).1

theorem boxInv_noteAlloc {ov : Boxes} {env : VarEnv} (h : BoxInv ov env) (dst : VarId) (a : Addr)
    (objs : List VarId) (scs : List (VarId × ScalarTy)) :
    BoxInv (noteAlloc ov dst objs scs) (env.bind dst (.ptr a)) := by
  unfold noteAlloc
  split
  · intro e hy v hl
    rw [lookup_bind] at hl
    by_cases heq : e.id = dst
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hl; exact ⟨a, hl.symm⟩
    · simp only [heq, ↓reduceIte] at hl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd rfl heq
      · exact h e (mem_forget (List.mem_of_mem_take hy)).1 v hl
  · exact boxInv_forget h dst _

/-- A successful object or scalar field read shows that its argument is a pointer. -/
theorem boxInv_noteOp {ov : Boxes} {env : VarEnv} (h : BoxInv ov env) {dst : VarId} {op : PrimOp}
    {args : List VarId} {vals : List Val} {hp : Heap} {v : Val} (hm : args.mapM env.lookup? = some vals)
    (he : evalPrimOp op vals hp = some v) : BoxInv (noteOp ov dst op args) (env.bind dst v) := by
  unfold noteOp
  split
  · rename_i idx x
    split
    · exact boxInv_forget h dst v
    · rename_i hne
      refine boxInv_note (boxInv_forget h dst v) _ fun w hl => ?_
      rw [lookup_bind] at hl
      simp only [show x ≠ dst by simpa using hne, ↓reduceIte] at hl
      obtain ⟨u, us, hu, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hm
      obtain rfl := Option.some.inj (hu.symm.trans hl)
      obtain rfl : us = [] := by simpa using hr.symm
      cases u with
      | ptr a => exact ⟨a, rfl⟩
      | _ => simp [evalPrimOp] at he
  · rename_i byteOff s x
    split
    · exact boxInv_forget h dst v
    · rename_i hne
      refine boxInv_note (boxInv_forget h dst v) _ fun w hl => ?_
      rw [lookup_bind] at hl
      simp only [show x ≠ dst by simpa using hne, ↓reduceIte] at hl
      obtain ⟨u, us, hu, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hm
      obtain rfl := Option.some.inj (hu.symm.trans hl)
      obtain rfl : us = [] := by simpa using hr.symm
      cases u with
      | ptr a => exact ⟨a, rfl⟩
      | _ => simp [evalPrimOp] at he
  · exact boxInv_forget h dst v

theorem boxInv_params : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv} {ov : Boxes},
    BoxInv ov env → bindParamList ps vs env = some env' →
    BoxInv (ps.foldl (fun acc p => forget acc p.id) ov) env'
  | [], [], _, _, _, h, hb => by simp only [bindParamList, Option.some.injEq] at hb; exact hb ▸ h
  | p :: ps, v :: vs, env, env', ov, h, hb =>
    boxInv_params (ps := ps) (vs := vs) (env := env.bind p.id v) (ov := forget ov p.id)
      (boxInv_forget h p.id v) hb
  | [], _ :: _, _, _, _, _, hb => by simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

theorem mem_foldl_forget {α : Type} (f : α → VarId) {e : KnownBox} :
    ∀ {l : List α} {ov : Boxes}, e ∈ l.foldl (fun acc p => forget acc (f p)) ov →
      e ∈ ov ∧ e.id ∉ l.map f
  | [], _, h => ⟨h, List.not_mem_nil⟩
  | p :: l, _, h => by
    obtain ⟨h1, h2⟩ := mem_foldl_forget f (l := l) h
    obtain ⟨h3, h4⟩ := mem_forget h1
    exact ⟨h3, by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h4, h2⟩⟩

theorem boxInv_alt {ov : Boxes} {env env' : VarEnv} (h : BoxInv ov env) (a : Alt Code)
    (hl : ∀ x, x ∉ altBinders a → env'.lookup? x = env.lookup? x) : BoxInv (altOv ov a) env' := by
  intro e hx v hv
  have : e ∈ ov ∧ e.id ∉ altBinders a := by
    cases a with
    | litAlt _ _ => exact ⟨hx, List.not_mem_nil⟩
    | ctorAlt _ ob sb _ =>
      obtain ⟨h1, h2⟩ := mem_foldl_forget Prod.fst hx
      obtain ⟨h3, h4⟩ := mem_foldl_forget id h1
      rw [List.map_id] at h4
      exact ⟨h3, by simp only [altBinders, List.mem_append, not_or]; exact ⟨h4, h2⟩⟩
  exact h e this.1 v (hl e.id this.2 ▸ hv)

/-! ## Join points -/

/-- The transformed body of a join point whose known boxes hold pointers when it is captured. -/
def PercBody : JPEntry → Code → Prop
  | .mk _ ps cap _ bR, bO =>
    ∃ ov, bO = perceusCode (ps.foldl (fun acc p => forget acc p.id) ov) bR ∧ BoxInv ov cap

/-- The same body. -/
def SameBody : JPEntry → Code → Prop
  | .mk _ _ _ _ bR, bO => bO = bR

mutual
/-- A join point and its copy: related captured state, and bodies related by `P`. -/
def DJPRel (P : JPEntry → Code → Prop) (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ DJpsRel P ρ cjR cjO ∧ EnvRel ρ [] capR capO ∧
      P (.mk i ps capR cjR bR) bO

/-- Pointwise `DJPRel`. -/
def DJpsRel (P : JPEntry → Code → Prop) (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => DJPRel P ρ a b ∧ DJpsRel P ρ r s
  | _, _ => False
end

variable {P : JPEntry → Code → Prop}

mutual
theorem djpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') : ∀ {a b : JPEntry}, DJPRel P ρ a b → DJPRel P ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [DJPRel] at h ⊢
    obtain ⟨h1, h2, hJ, hE, hb⟩ := h
    exact ⟨h1, h2, djpsRel_mono he hJ, envRel_mono he (fun _ hm => hm) hE, hb⟩

theorem djpsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {l1 l2 : List JPEntry}, DJpsRel P ρ l1 l2 → DJpsRel P ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨djpRel_mono he h.1, djpsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem djpRel_id {ρ : AMap} : ∀ {a b : JPEntry}, DJPRel P ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [DJPRel] at h; simp [JPEntry.id, h.1]

theorem djpsRel_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, DJpsRel P ρ l1 l2 →
      DJpsRel P ρ (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := djpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, djpsRel_filter id h.2⟩
    · exact djpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem djpsRel_find {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, DJpsRel P ρ l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ DJPRel P ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := djpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact djpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

mutual
theorem djpRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, DJPRel P ρ e1 e2 → RJPRel (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [DJPRel] at h
    simp only [RJPRel]
    obtain ⟨-, -, hJ, hE, -⟩ := h
    exact ⟨trivial, trivial, trivial, djpsRel_self hb hJ, [], envRel_bound_self hb hE,
      fun _ hm => absurd hm List.not_mem_nil⟩

theorem djpsRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, DJpsRel P ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨djpRel_self hb h.1, djpsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

mutual
theorem djpRel_same {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, DJPRel P ρ e1 e2 → DJPRel SameBody (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [DJPRel] at h ⊢
    exact ⟨trivial, trivial, djpsRel_same hb h.2.2.1, envRel_bound_self hb h.2.2.2.1, rfl⟩

theorem djpsRel_same {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, DJpsRel P ρ l1 l2 → DJpsRel SameBody (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨djpRel_same hb h.1, djpsRel_same hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

end LeanNative.Proofs.Passes.DeadRel
