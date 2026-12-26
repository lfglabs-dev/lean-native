import LeanNative.Transform.UnboxScalarTuple

/-!
# `unbox-scalar-tuple`

It needs a small box, a release of count 0, an object that dies at once, or a projection from an object that the
body builds itself.
-/

namespace LeanNative.Transform.Eligible.UnboxScalarTuple
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.UnboxScalarTuple

mutual
/-- `own` lists the objects built on this path whose fields the pass may still know. -/
def live (own : List VarId) : Code → Bool
  | .letLit _ _ _ k | .rcInc _ _ k => live own k
  | .letOp _ _ op args k =>
    (match op, args with
      | .box s, _ => s.bits ≤ 32
      | .projObj _, [x] | .projScalar .., [x] => own.contains x
      | _, _ => false) || live own k
  | .alloc d _ os _ k => (eliminateDeadTupleDrop? d os k).isSome || live (d :: own) k
  | .reuse d _ _ _ _ k => live [d] k
  | .rcDec _ n k => n == 0 || live [] k
  | .call _ _ _ _ k => live [] k
  | .cases _ as df => liveAlts own as || liveOpt own df
  | .jp _ _ b k => live [] b || live own k
  | .guard _ a b => live own a || live own b
  | .jmp .. | .ret _ | .unreachable => false
def liveAlts (own : List VarId) : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => live own b || liveAlts own as
def liveOpt (own : List VarId) : Option Code → Bool
  | none => false
  | some b => live own b
end

def eligible (d : Decl) : Bool := live [] d.body

/-- No box is known, and every known object is one of `own`. -/
structure Quiet (own : List VarId) (u : UnboxEnv) : Prop where
  box : u.boxedScalars = []
  own : ∀ t ∈ u.localTuples, own.contains t.1 = true

variable {own : List VarId} {u : UnboxEnv}

theorem Quiet.erase (q : Quiet own u) (x : VarId) : Quiet own (u.erase x) where
  box := by simp only [UnboxEnv.erase, q.box, List.filter_nil]
  own t h := q.own t (List.mem_filter.mp h).1

theorem Quiet.forget (q : Quiet own u) : Quiet [] { u with localTuples := [] } := ⟨q.box, fun _ h => nomatch h⟩

theorem Quiet.eraseAll {α : Type} (f : α → VarId) :
    ∀ (xs : List α) {u}, Quiet own u → Quiet own (xs.foldl (fun u x => u.erase (f x)) u)
  | [], _, q => q
  | x :: xs, _, q => Quiet.eraseAll f xs (q.erase (f x))

theorem Quiet.eraseVars (q : Quiet own u) (xs : List VarId) : Quiet own (xs.foldl UnboxEnv.erase u) :=
  Quiet.eraseAll id xs q

theorem Quiet.tuple (q : Quiet own u) (d : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) :
    Quiet (d :: own) (u.bindTuple d tag os ss) := by
  have old : ∀ t ∈ (u.erase d).localTuples, (d :: own).contains t.1 = true := fun t h => by
    simp only [List.contains_cons, (q.erase d).own t h, Bool.or_true]
  simp only [UnboxEnv.bindTuple]
  split
  · exact ⟨(q.erase d).box, old⟩
  · refine ⟨(q.erase d).box, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
    · exact old t ht

theorem Quiet.find (q : Quiet own u) {x : VarId} (h : own.contains x = false) :
    u.localTuples.find? (fun (t, _, _, _) => t == x) = none := by
  refine List.find?_eq_none.mpr fun t ht e => ?_
  have := q.own t ht
  rw [beq_iff_eq.mp e, h] at this
  contradiction

theorem Quiet.objField (q : Quiet own u) {x : VarId} (h : own.contains x = false) (i : Nat) :
    u.lookupObjField? x i = none := by
  simp only [UnboxEnv.lookupObjField?, q.find h]; rfl

theorem Quiet.scalarField (q : Quiet own u) {x : VarId} (h : own.contains x = false) (o : Nat) (s : ScalarTy) :
    u.lookupScalarField? x o s = none := by
  simp only [UnboxEnv.lookupScalarField?, q.find h]; rfl

theorem Quiet.noBox (q : Quiet own u) (x : VarId) (s : ScalarTy) : u.lookupBox? x s = none := by
  simp only [UnboxEnv.lookupBox?, q.box, List.find?_nil, Option.map_none]

mutual
theorem unboxAltList_same {own u} (q : Quiet own u) : ∀ as, liveAlts own as = false → unboxAltList u as = as
  | [], _ => by simp only [unboxAltList]
  | .ctorAlt _ os ss b :: as, h => by
    simp only [liveAlts, Bool.or_eq_false_iff] at h
    simp only [unboxAltList, unboxAlt, unboxCode_same (q.eraseVars (os ++ ss.map Prod.fst)) b h.1,
      unboxAltList_same q as h.2]
  | .litAlt _ b :: as, h => by
    simp only [liveAlts, Bool.or_eq_false_iff] at h
    simp only [unboxAltList, unboxAlt, unboxCode_same q b h.1, unboxAltList_same q as h.2]
theorem unboxOpt_same {own u} (q : Quiet own u) : ∀ o, liveOpt own o = false → unboxOpt u o = o
  | none, _ => by simp only [unboxOpt]
  | some b, h => by simp only [unboxOpt, unboxCode_same q b (by simpa only [liveOpt] using h)]
theorem unboxCode_same {own u} (q : Quiet own u) : ∀ c, live own c = false → unboxCode u c = c
  | .letOp d t op args k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    have ih := unboxCode_same (q.erase d) k h.2
    have h1 := h.1
    unfold unboxCode
    split
    all_goals rename_i heq; cases heq
    · simp only [decide_eq_false_iff_not] at h1
      simp only [h1, ite_false, ih]
    · simp only [q.noBox, ite_self, ih]
    · simp only [q.objField h1, ih]
    · simp only [q.scalarField h1, ite_self, ih]
    · rw [ih]
  | .letLit d _ _ k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same (q.erase d) k h]
  | .alloc d tag os ss k, h => by
    simp only [live, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp only [unboxCode, unboxCode_same (q.tuple d tag os ss) k h.2, h.1]
  | .reuse d slot tag os ss k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same ((q.erase slot).forget.tuple d tag os ss) k h]
  | .rcInc _ _ k, h => by
    simp only [live] at h
    simp only [unboxCode, unboxCode_same q k h]
  | .rcDec x n k, h => by
    simp only [live, Bool.or_eq_false_iff] at h
    simp only [unboxCode, h.1, unboxCode_same (q.erase x).forget k h.2]; rfl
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
  have q : Quiet [] {} := ⟨rfl, fun _ h => nomatch h⟩
  simp only [runDecl, unboxCode_same q d.body h]

end LeanNative.Transform.Eligible.UnboxScalarTuple
