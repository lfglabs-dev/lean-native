import LeanNative.Transform.UnboxScalarTuple

/-!
# `unbox-scalar-tuple`

It needs a small box, a release of count 0, an increment that a later release balances, an object that dies in
reach, or a projection from an object that the body builds itself.
-/

namespace LeanNative.Transform.Eligible.UnboxScalarTuple
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.UnboxScalarTuple

mutual
/-- `own` lists the objects built on this path whose fields the pass may still know. `w` is the number of steps that
the search for the release of one object may take. -/
def live (w : Nat) (own : List VarId) : Code → Bool
  | .letLit _ _ _ k => live w own k
  | .rcInc x n k => n == 1 && (dropPair? x reach k).1.isSome || live w own k
  | .letOp _ _ op args k =>
    (match op, args with
      | .box s, _ => s.bits ≤ 32
      | .projObj _, [x] | .projScalar .., [x] => own.contains x
      | _, _ => false) || live w own k
  | .alloc d _ os _ k => (dropTuple? d os w k).1.isSome || live w (d :: own) k
  | .reuse d _ _ _ _ k => live w [d] k
  | .rcDec _ n k => n == 0 || live w own k
  | .call _ _ _ _ k => live w [] k
  | .cases _ as df => liveAlts w own as || liveOpt w own df
  | .jp _ _ b k => live w [] b || live w own k
  | .guard _ a b => live w own a || live w own b
  | .jmp .. | .ret _ | .unreachable => false
def liveAlts (w : Nat) (own : List VarId) : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => live w own b || liveAlts w own as
def liveOpt (w : Nat) (own : List VarId) : Option Code → Bool
  | none => false
  | some b => live w own b
end

def eligible (d : Decl) : Bool := live (dropFuel d.body) [] d.body

/-- No box is known, and every known object is one of `own`. -/
structure Quiet (w : Nat) (own : List VarId) (u : UnboxEnv) : Prop where
  fuel : u.fuel = w
  box : u.boxedScalars = []
  held : ∀ t ∈ u.heldTuples, own.contains t.1 = true
  weak : ∀ t ∈ u.weakTuples, own.contains t.1 = true
  own : ∀ t ∈ u.localTuples, own.contains t.1 = true

variable {w : Nat} {own : List VarId} {u : UnboxEnv}

theorem Quiet.erase (q : Quiet w own u) (x : VarId) : Quiet w own (u.erase x) where
  fuel := q.fuel
  box := by simp only [UnboxEnv.erase, q.box, List.filter_nil]
  held t h := q.held t (List.mem_filter.mp h).1
  weak t h := q.weak t (List.mem_filter.mp h).1
  own t h := q.own t (List.mem_filter.mp h).1

theorem Quiet.forget (q : Quiet w own u) : Quiet w [] u.clearTuples :=
  ⟨q.fuel, q.box, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem Quiet.drop (q : Quiet w own u) : Quiet w own u.drop where
  fuel := q.fuel
  box := q.box
  held t h := by
    rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_filter.mp h).1) with h | h
    · exact q.own t (List.mem_of_mem_take h)
    · exact q.held t h
  weak t h := q.weak t (List.mem_of_mem_take (List.mem_filter.mp h).1)
  own _ h := nomatch h

theorem Quiet.eraseAll {α : Type} (f : α → VarId) :
    ∀ (xs : List α) {u}, Quiet w own u → Quiet w own (xs.foldl (fun u x => u.erase (f x)) u)
  | [], _, q => q
  | x :: xs, _, q => Quiet.eraseAll f xs (q.erase (f x))

theorem Quiet.eraseVars (q : Quiet w own u) (xs : List VarId) : Quiet w own (xs.foldl UnboxEnv.erase u) :=
  Quiet.eraseAll id xs q

theorem Quiet.tuple (q : Quiet w own u) (d : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) :
    Quiet w (d :: own) (u.bindTuple d tag os ss) := by
  have old : ∀ t ∈ (u.erase d).localTuples, (d :: own).contains t.1 = true := fun t h => by
    simp only [List.contains_cons, (q.erase d).own t h, Bool.or_true]
  have held : ∀ t ∈ (u.erase d).heldTuples, (d :: own).contains t.1 = true := fun t h => by
    simp only [List.contains_cons, (q.erase d).held t h, Bool.or_true]
  have weak : ∀ t ∈ (u.erase d).weakTuples, (d :: own).contains t.1 = true := fun t h => by
    simp only [List.contains_cons, (q.erase d).weak t h, Bool.or_true]
  simp only [UnboxEnv.bindTuple]
  split
  · exact ⟨q.fuel, (q.erase d).box, held, weak, old⟩
  · refine ⟨q.fuel, (q.erase d).box, held, fun t ht => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
      · exact weak t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
      · exact old t ht

theorem find_none {β : Type} {ts : List (VarId × β)} {x : VarId}
    (all : ∀ t ∈ ts, own.contains t.1 = true) (h : own.contains x = false) :
    ts.find? (fun t => t.1 == x) = none := by
  refine List.find?_eq_none.mpr fun t ht e => ?_
  have := all t ht
  rw [beq_iff_eq.mp e, h] at this
  contradiction

theorem Quiet.objField (q : Quiet w own u) {x : VarId} (h : own.contains x = false) (i : Nat) (d : VarId) (k : Code) :
    u.objField? x i d k = none := by
  have hown : u.lookupObjField? x i = none := by simp only [UnboxEnv.lookupObjField?, find_none q.own h]; rfl
  have hheld : { u with localTuples := u.heldTuples }.lookupObjField? x i = none := by
    simp only [UnboxEnv.lookupObjField?, find_none q.held h]; rfl
  simp only [UnboxEnv.objField?, hown, hheld, ite_self]

theorem Quiet.scalarField (q : Quiet w own u) {x : VarId} (h : own.contains x = false) (o : Nat) (s s' : ScalarTy)
    (v : VarId) : u.field x o s s' ≠ .ok v := by
  have hown : u.lookupScalarField? x o s = none := by simp only [UnboxEnv.lookupScalarField?, find_none q.own h]; rfl
  have hheld : { u with localTuples := u.heldTuples }.lookupScalarField? x o s = none := by
    simp only [UnboxEnv.lookupScalarField?, find_none q.held h]; rfl
  have hweak : u.weakScalarField? x o s = none := by simp only [UnboxEnv.weakScalarField?, find_none q.weak h]; rfl
  simp only [UnboxEnv.field, UnboxEnv.scalarField?, hown, hheld, hweak]
  split <;> simp

theorem Quiet.noBox (q : Quiet w own u) (x : VarId) (s s' : ScalarTy) (v : VarId) : u.raw x s s' ≠ .ok v := by
  simp only [UnboxEnv.raw, UnboxEnv.lookupBox?, q.box, List.find?_nil, Option.map_none]
  split
  · split <;> simp
  · simp

mutual
theorem unboxAltList_same {w own u} (q : Quiet w own u) : ∀ as, liveAlts w own as = false → unboxAltList u as = as
  | [], _ => by simp only [unboxAltList]
  | .ctorAlt _ os ss b :: as, h => by
    simp only [liveAlts, Bool.or_eq_false_iff] at h
    simp only [unboxAltList, unboxAlt, unboxCode_same (q.eraseVars (os ++ ss.map Prod.fst)) b h.1,
      unboxAltList_same q as h.2]
  | .litAlt _ b :: as, h => by
    simp only [liveAlts, Bool.or_eq_false_iff] at h
    simp only [unboxAltList, unboxAlt, unboxCode_same q b h.1, unboxAltList_same q as h.2]
theorem unboxOpt_same {w own u} (q : Quiet w own u) : ∀ o, liveOpt w own o = false → unboxOpt u o = o
  | none, _ => by simp only [unboxOpt]
  | some b, h => by simp only [unboxOpt, unboxCode_same q b (by simpa only [liveOpt] using h)]
theorem unboxCode_same {w own u} (q : Quiet w own u) : ∀ c, live w own c = false → unboxCode u c = c
  | .letOp d t op args k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    have ih := unboxCode_same (q.erase d) k h.2
    have h1 := h.1
    unfold unboxCode
    split
    all_goals rename_i heq; cases heq
    · simp only [decide_eq_false_iff_not] at h1
      simp only [h1, ite_false, ih]
    · split
      next e => exact (q.noBox _ _ _ _ e).elim
      · rw [ih]
    · simp only [q.objField h1, ih]
    · split
      next e => exact (q.scalarField h1 _ _ _ _ e).elim
      · rw [ih]
    · rw [ih]
  | .letLit d _ _ k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same (q.erase d) k h]
  | .alloc d tag os ss k, h => by
    simp only [live, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp only [unboxCode, unboxCode_same (q.tuple d tag os ss) k h.2, q.fuel, h.1]
  | .reuse d slot tag os ss k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same ((q.erase slot).forget.tuple d tag os ss) k h]
  | .rcInc x n k, h => by
    simp only [live, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h
    simp only [unboxCode, unboxCode_same q k h.2, incStep_eq]
    rcases h.1 with h1 | h1
    · simp only [h1]; rfl
    · simp only [h1]; split <;> rfl
  | .rcDec x n k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    simp only [unboxCode, h.1, unboxCode_same q.drop k h.2]; rfl
  | .call d _ _ args k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same ((q.erase d).eraseVars args).forget k h]
  | .cases _ as df, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    simp only [unboxCode, unboxAltList_same q as h.1, unboxOpt_same q df h.2]
  | .jp _ ps b k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    simp only [unboxCode, unboxCode_same (Quiet.eraseAll Param.id ps q).forget b h.1, unboxCode_same q k h.2]
  | .guard _ b k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    simp only [unboxCode, unboxCode_same q b h.1, unboxCode_same q k h.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [unboxCode]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  have q : Quiet (dropFuel d.body) [] { fuel := dropFuel d.body } :=
    ⟨rfl, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  simp only [runDecl, unboxCode_same q d.body h]

end LeanNative.Transform.Eligible.UnboxScalarTuple
