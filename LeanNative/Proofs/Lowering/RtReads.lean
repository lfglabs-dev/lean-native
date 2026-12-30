import LeanNative.Proofs.Lowering.RtCounts

/-!
# A check of the code that gives `ReadsCtors` (`RtReads`)

`readsKnown ok X c`: the code `c` reads fields only of variables that stand for a constructor object, and reuses no others.
At the start these are the variables `X`. A `cases` on a variable adds it in the branch of a constructor tag, and an allocation adds its result.
`ok` has the functions that `c` may call.

`reads_of_known`: then a run of `c` reads fields of constructor objects only, if a declared function turns no constructor
object into another kind of object (`ExtTags`).

The check refuses a function that reads a field of a parameter without a `cases` before, as code for a structure does. LNIR0
has one type for all objects, so the code does not say that the parameter is no array: `param_read` is such a function,
and it has a run that reads the first element of an array.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Lowering.ObjRel

/-! ## The check -/

/-- The variables in `X` without `d`, which gets a new value. -/
def without (X : List VarId) (d : VarId) : List VarId := X.filter (· != d)

mutual
/-- The code reads fields only of variables that stand for a constructor object, and reuses no others. `X` has such variables. -/
def readsKnown (ok : String → Bool) : List VarId → Code → Bool
  | X, .letLit d _ _ k => readsKnown ok (without X d) k
  | X, .letOp d _ op args k =>
      (match op with
        | .projObj _ | .projScalar _ _ => args.all X.contains
        | _ => true) && readsKnown ok (without X d) k
  | X, .alloc d tag _ _ k => decide (tag < 244) && readsKnown ok (d :: without X d) k
  | X, .reuse d x tag _ _ k => X.contains x && decide (tag < 244) && readsKnown ok (d :: without X d) k
  | X, .rcInc _ _ k => readsKnown ok X k
  | X, .rcDec _ _ k => readsKnown ok X k
  | X, .call d _ f _ k => ok f && readsKnown ok (without X d) k
  | X, .cases x alts none => readsAlts ok X x alts
  | X, .cases x alts (some c) => readsAlts ok X x alts && readsKnown ok X c
  | X, .jp _ ps body k => readsKnown ok (X.filter fun x => !(ps.map (·.id)).contains x) body && readsKnown ok X k
  | _, .jmp _ _ => true
  | _, .ret _ => true
  | _, .unreachable => true
  | _, .guard _ _ _ => false

/-- The same for the branches of a `cases` on `x`. -/
def readsAlts (ok : String → Bool) (X : List VarId) (x : VarId) : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ b :: r => readsKnown ok X b && readsAlts ok X x r
  | .ctorAlt tag [] [] b :: r => readsKnown ok (if tag < 244 then x :: X else X) b && readsAlts ok X x r
  | .ctorAlt _ _ _ _ :: _ => false
end

/-! ## What a run keeps -/

/-- Every live address is below the next free one. -/
def LiveBelow (h : Heap) : Prop := ∀ a o, h.lookup? a = some o → a < h.nextAddr

/-- `h'` comes after `h`: an object of `h` that is still live has its old tag, or it is a constructor object now. -/
structure TagsKept (h h' : Heap) : Prop where
  next : h.nextAddr ≤ h'.nextAddr
  cell : ∀ a o', h'.lookup? a = some o' → a < h'.nextAddr ∧
    (a < h.nextAddr → o'.tag < 244 ∨ ∃ o, h.lookup? a = some o ∧ o.tag = o'.tag)

/-- The law of the declared functions in `ok` that `reads_of_known` assumes: a constructor object stays one while it is live.
`ext` may also admit results for which this fails: the law only asks that it admits a stronger postcondition without them. -/
def ExtTags (ok : String → Bool) (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ f vals h Q, ok f = true → LiveBelow h → ext f vals h Q →
    ∃ Q', ext f vals h Q' ∧ ∀ v h', Q' v h' → Q v h' ∧ TagsKept h h'

/-- `v` is no pointer, or it points below the next free address and not to a live object of another kind. -/
def KnownCtor (h : Heap) (v : Val) : Prop := (∀ a, v = .ptr a → a < h.nextAddr) ∧ CtorObj h v

def EnvKnown (h : Heap) (X : List VarId) (env : VarEnv) : Prop := ∀ x ∈ X, ∀ v, env.lookup? x = some v → KnownCtor h v

theorem ExtTags.mono {ok ok' : String → Bool} {ext : String → List Val → Heap → (Val → Heap → Prop) → Prop}
    (H : ExtTags ok ext) (h : ∀ f, ok' f = true → ok f = true) : ExtTags ok' ext := fun f vals h' Q hf => H f vals h' Q (h f hf)

section Lemmas
variable {h h1 h2 h' : Heap} {X : List VarId} {env env' : VarEnv} {v : Val}

theorem lookup_write_live {a b : Addr} {o o' : HeapObj} (e : (h.writeCell a o).lookup? b = some o') :
    (b = a ∧ o' = o) ∨ h.lookup? b = some o' := by
  by_cases hb : b = a
  · subst hb
    simp only [Heap.lookup?, Heap.writeCell, List.find?_cons, beq_self_eq_true] at e
    split at e <;> cases e
    exact .inl ⟨rfl, rfl⟩
  · exact .inr (by rwa [Passes.HeapRename.lookup_writeCell_ne h o (Ne.symm hb)] at e)

theorem lookup_erase_live {a b : Addr} {o' : HeapObj} (e : (h.eraseCell a).lookup? b = some o') : h.lookup? b = some o' := by
  by_cases hb : b = a
  · subst hb; rw [Passes.HeapRename.lookup_eraseCell_self] at e; cases e
  · rwa [Passes.HeapRename.lookup_eraseCell_ne h (Ne.symm hb)] at e

theorem TagsKept.refl (H : LiveBelow h) : TagsKept h h :=
  ⟨Nat.le_refl _, fun a o e => ⟨H a o e, fun _ => .inr ⟨o, e, rfl⟩⟩⟩

theorem TagsKept.below (H : TagsKept h h') : LiveBelow h' := fun a o e => (H.cell a o e).1

theorem TagsKept.trans (H : TagsKept h h1) (H' : TagsKept h1 h2) : TagsKept h h2 := by
  refine ⟨Nat.le_trans H.next H'.next, fun a o e => ⟨(H'.cell a o e).1, fun ha => ?_⟩⟩
  rcases (H'.cell a o e).2 (Nat.lt_of_lt_of_le ha H.next) with l | ⟨o1, e1, t⟩
  · exact .inl l
  · rcases (H.cell a o1 e1).2 ha with l | ⟨o2, e2, t'⟩
    · exact .inl (t ▸ l)
    · exact .inr ⟨o2, e2, t'.trans t⟩

theorem TagsKept.erase (H : TagsKept h h1) (a : Addr) : TagsKept h (h1.eraseCell a) :=
  ⟨H.next, fun b o e => H.cell b o (lookup_erase_live e)⟩

theorem TagsKept.write {a : Addr} {o : HeapObj} (H : TagsKept h h1) (ha : a < h1.nextAddr)
    (ho : o.tag < 244 ∨ ∃ o1, h1.lookup? a = some o1 ∧ o1.tag = o.tag) : TagsKept h (h1.writeCell a o) := by
  refine ⟨H.next, fun b o' e => ?_⟩
  rcases lookup_write_live e with ⟨rfl, rfl⟩ | e
  · refine ⟨ha, fun hb => ?_⟩
    rcases ho with l | ⟨o1, e1, t⟩
    · exact .inl l
    · rcases (H.cell _ o1 e1).2 hb with l | ⟨o2, e2, t'⟩
      · exact .inl (t ▸ l)
      · exact .inr ⟨o2, e2, t'.trans t⟩
  · exact H.cell b o' e

theorem TagsKept.decList_of {F : Nat} (hA : ∀ {h1 h' : Heap} {v : Val} {n : Nat}, TagsKept h h1 →
      heapRcDecAux F h1 v n = some h' → TagsKept h h') : ∀ {vs : List Val} {h1 h' : Heap}, TagsKept h h1 →
    heapRcDecList F h1 vs = some h' → TagsKept h h'
  | [], _, _, H, e => by simp only [heapRcDecList, Option.some.injEq] at e; exact e ▸ H
  | v :: vs, _, _, H, e => by
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨h2, e1, e2⟩ := e
    exact TagsKept.decList_of hA (hA H e1) e2

theorem TagsKept.decAux : ∀ (F : Nat) {h1 h' : Heap} {v : Val} {n : Nat}, TagsKept h h1 →
    heapRcDecAux F h1 v n = some h' → TagsKept h h' := by
  intro F
  induction F with
  | zero =>
    intro h1 h' v n H e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        split at e
        · cases e; exact H
        split at e
        · cases e
        · split at e <;> cases e
          exact H.write (H.cell a o ho).1 (.inr ⟨o, ho, rfl⟩)
      | word => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | imm => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | unit => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
  | succ F ih =>
    intro h1 h' v n H e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨o, ho, e⟩ := e
        split at e
        · cases e; exact H
        split at e
        · cases e
        · split at e
          · cases e
            exact H.write (H.cell a o ho).1 (.inr ⟨o, ho, rfl⟩)
          · exact TagsKept.decList_of ih (H.erase a) e
      | word => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | imm => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H
      | unit => simp only [heapRcDecAux, Option.some.injEq] at e; exact e ▸ H

theorem TagsKept.dec {n : Nat} (H : TagsKept h h1) (e : heapRcDec h1 v n = some h') : TagsKept h h' := TagsKept.decAux _ H e

theorem TagsKept.inc {n : Nat} (H : TagsKept h h1) (e : heapRcInc h1 v n = some h') : TagsKept h h' := by
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact H
  · split at e
    · cases e; exact H
    · cases e; exact H
    · cases e; exact H
    · rename_i a
      split at e
      · cases e
      · rename_i o ho
        split at e <;> cases e
        · exact H
        · exact H.write (H.cell a o ho).1 (.inr ⟨o, ho, rfl⟩)

theorem TagsKept.alloc {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} (H : TagsKept h h1)
    (e : heapAlloc h1 tag objs scs = some (v, h')) : TagsKept h h' ∧ (tag < 244 → KnownCtor h' v) := by
  obtain ⟨-, rfl, rfl⟩ := Passes.PerceusUniq.heapAlloc_eq e
  refine ⟨⟨Nat.le_succ_of_le H.next, fun b o' e => ?_⟩, fun ht => ⟨fun a e => by cases e; exact Nat.lt_succ_self _, ?_⟩⟩
  · rcases lookup_write_live (h := h1) e with ⟨rfl, rfl⟩ | e
    · exact ⟨Nat.lt_succ_self _, fun hb => absurd hb (Nat.not_lt.2 H.next)⟩
    · exact ⟨Nat.lt_succ_of_lt (H.cell b o' e).1, (H.cell b o' e).2⟩
  · intro a o' ea e
    cases ea
    have := lookup_write_live (h := h1) e
    rcases this with ⟨-, rfl⟩ | e
    · exact ht
    · exact absurd (H.cell _ _ e).1 (Nat.lt_irrefl _)

theorem TagsKept.reuse {sv : Val} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} (H : TagsKept h h1)
    (ht : tag < 244) (e : heapReuse h1 sv tag objs scs = some (v, h')) : TagsKept h h' ∧ KnownCtor h' v := by
  unfold heapReuse at e
  split at e
  · exact ⟨(H.alloc e).1, (H.alloc e).2 ht⟩
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, hl, e⟩ := e
    have ha := (H.cell a o hl).1
    split at e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hd, e1, e⟩ := e
      have hs := TagsKept.decList_of (TagsKept.decAux _) ((TagsKept.refl H.below).erase a) e1
      have H1 := H.trans hs
      split at e
      · cases e
      · split at e
        · cases e
          have ha' := Nat.lt_of_lt_of_le ha hs.next
          refine ⟨H1.write ha' (.inl ht), fun b e => by cases e; exact ha', fun b o' eb e => ?_⟩
          cases eb
          simp only [Heap.lookup?, Heap.writeCell, List.find?_cons, beq_self_eq_true] at e
          split at e <;> cases e
          exact ht
        · exact ⟨(H1.alloc e).1, (H1.alloc e).2 ht⟩
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hd, e1, e⟩ := e
      exact ⟨((H.dec e1).alloc e).1, ((H.dec e1).alloc e).2 ht⟩
  · cases e

theorem KnownCtor.keep (H : KnownCtor h v) (hT : TagsKept h h') : KnownCtor h' v := by
  refine ⟨fun a e => Nat.lt_of_lt_of_le (H.1 a e) hT.next, fun a o ea e => ?_⟩
  rcases (hT.cell a o e).2 (H.1 a ea) with l | ⟨o1, e1, t⟩
  · exact l
  · exact t ▸ H.2 a o1 ea e1

theorem EnvKnown.keep (H : EnvKnown h X env) (hT : TagsKept h h') : EnvKnown h' X env :=
  fun x hx v e => (H x hx v e).keep hT

theorem lookup_bind_other {x y : VarId} (hne : y ≠ x) : (env.bind x v).lookup? y = env.lookup? y := by
  rw [Passes.AiPccJoinProofs.lookup_bind, ite_eq_right (by simpa using hne)]

theorem EnvKnown.other {d : VarId} (H : EnvKnown h X env) : EnvKnown h (without X d) (env.bind d v) := by
  intro x hx u e
  obtain ⟨hx, hd⟩ := List.mem_filter.1 hx
  rw [lookup_bind_other (by simpa using hd)] at e
  exact H x hx u e

theorem EnvKnown.cons {x : VarId} (H : EnvKnown h X env) (hx : ∀ v, env.lookup? x = some v → KnownCtor h v) :
    EnvKnown h (x :: X) env := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact H y hy

theorem EnvKnown.result {d : VarId} (H : EnvKnown h X env) (hv : KnownCtor h v) :
    EnvKnown h (d :: without X d) (env.bind d v) :=
  H.other.cons fun u e => by simp [Passes.AiPccJoinProofs.lookup_bind] at e; exact e ▸ hv

theorem EnvKnown.params : ∀ {ps : List Param} {vs : List Val} {X : List VarId} {env env' : VarEnv}, EnvKnown h X env →
    (∀ x ∈ X, x ∉ ps.map (·.id)) → bindParamList ps vs env = some env' → EnvKnown h X env'
  | [], [], _, _, _, he, _, e => by simp only [bindParamList, Option.some.injEq] at e; exact e ▸ he
  | p :: ps, v :: vs, X, env, _, he, hX, e =>
    EnvKnown.params (X := X) (fun x hx u hu => he x hx u
      ((lookup_bind_other (x := p.id) fun hp => hX x hx (List.mem_cons.2 (.inl hp))).symm.trans hu)) (fun x hx hp => hX x hx (List.mem_cons_of_mem _ hp)) e
  | [], _ :: _, _, _, _, _, _, e => by simp [bindParamList] at e
  | _ :: _, [], _, _, _, _, _, e => by simp [bindParamList] at e

theorem EnvKnown.vals (H : EnvKnown h X env) : ∀ {xs : List VarId} {vs : List Val}, xs.mapM env.lookup? = some vs →
    xs.all X.contains = true → ∀ v ∈ vs, CtorObj h v
  | [], vs, e, _, v, hv => by simp at e; subst e; cases hv
  | x :: xs, vs, e, hx, v, hv => by
    obtain ⟨u, us, h1, h2, rfl⟩ := Passes.AiPccJoinProofs.mapM_cons_some e
    simp only [List.all_cons, Bool.and_eq_true, List.contains_iff_mem] at hx
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (H x hx.1 _ h1).2
    · exact EnvKnown.vals H h2 hx.2 v hv

/-- The branch that `matchCases` takes is one of those that the check has seen, and there `x` is known. -/
theorem EnvKnown.branch {ok : String → Bool} {x : VarId} {sv : Val} {d? : Option Code} {c : Code} (H : EnvKnown h X env)
    (hL : LiveBelow h) (hs : env.lookup? x = some sv) : ∀ {alts : List (Alt Code)}, readsAlts ok X x alts = true →
      matchCases sv h env alts d? = some (env', c) →
        env' = env ∧ ((∃ Y, readsKnown ok Y c = true ∧ EnvKnown h Y env) ∨ d? = some c)
  | [], _, e => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨c', rfl, rfl, rfl⟩ := e
    exact ⟨rfl, .inr rfl⟩
  | .litAlt l body :: r, hc, e => by
    simp only [readsAlts, Bool.and_eq_true] at hc
    simp only [matchCases] at e
    split at e
    · cases e; exact ⟨rfl, .inl ⟨X, hc.1, H⟩⟩
    · exact EnvKnown.branch H hL hs hc.2 e
  | .ctorAlt tag [] [] body :: r, hc, e => by
    simp only [readsAlts, Bool.and_eq_true] at hc
    have found : (∀ a o, sv = .ptr a → h.lookup? a = some o → o.tag = tag) → (∀ a, sv = .ptr a → a < h.nextAddr) →
        ∃ Y, readsKnown ok Y body = true ∧ EnvKnown h Y env := fun ht hb => by
      refine ⟨_, hc.1, ?_⟩
      split
      · rename_i hl
        exact H.cons fun u hu => by cases hs.symm.trans hu; exact ⟨hb, fun a o ea eo => ht a o ea eo ▸ hl⟩
      · exact H
    simp only [matchCases] at e
    split at e
    · split at e
      · cases e; exact ⟨rfl, .inl (found (fun _ _ e => by cases e) fun _ e => by cases e)⟩
      · exact EnvKnown.branch H hL hs hc.2 e
    · rename_i a
      split at e
      · cases e
      · rename_i o ho
        split at e
        · rename_i ht
          simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨rfl, .inl (found (fun b o' eb eo => by cases eb; cases ho.symm.trans eo; exact eq_of_beq ht)
            fun b eb => by cases eb; exact hL _ _ ho)⟩
        · exact EnvKnown.branch H hL hs hc.2 e
    · cases e
  | .ctorAlt _ (_ :: _) _ _ :: _, hc, _ => by simp [readsAlts] at hc
  | .ctorAlt _ [] (_ :: _) _ :: _, hc, _ => by simp [readsAlts] at hc

end Lemmas

/-! ## The join points in scope -/

mutual
/-- The body of a join point passes the check, with what is known in the environment that it holds. -/
def EntryKnown (ok : String → Bool) (h : Heap) : JPEntry → Prop
  | .mk _ ps cenv cjps body => JoinsKnown ok h cjps ∧ ∃ X, EnvKnown h X cenv ∧
      readsKnown ok (X.filter fun x => !(ps.map (·.id)).contains x) body = true

def JoinsKnown (ok : String → Bool) (h : Heap) : List JPEntry → Prop
  | [] => True
  | e :: jps => EntryKnown ok h e ∧ JoinsKnown ok h jps
end

section Joins
variable {ok : String → Bool} {h h' : Heap}

mutual
theorem EntryKnown.keep (hT : TagsKept h h') : ∀ {e : JPEntry}, EntryKnown ok h e → EntryKnown ok h' e
  | .mk _ _ _ _ _, H => by
    simp only [EntryKnown] at H ⊢
    exact ⟨JoinsKnown.keep hT H.1, H.2.imp fun _ H => ⟨H.1.keep hT, H.2⟩⟩

theorem JoinsKnown.keep (hT : TagsKept h h') : ∀ {jps : List JPEntry}, JoinsKnown ok h jps → JoinsKnown ok h' jps
  | [], _ => by simp only [JoinsKnown]
  | _ :: _, H => by
    simp only [JoinsKnown] at H ⊢
    exact ⟨EntryKnown.keep hT H.1, JoinsKnown.keep hT H.2⟩
end

theorem JoinsKnown.filter (p : JPEntry → Bool) : ∀ {jps : List JPEntry}, JoinsKnown ok h jps → JoinsKnown ok h (jps.filter p)
  | [], H => H
  | e :: jps, H => by
    simp only [JoinsKnown] at H
    have ih := JoinsKnown.filter p H.2
    simp only [List.filter_cons]
    split
    · simp only [JoinsKnown]; exact ⟨H.1, ih⟩
    · exact ih

theorem JoinsKnown.find {p : JPEntry → Bool} : ∀ {jps : List JPEntry} {e}, JoinsKnown ok h jps → jps.find? p = some e →
    EntryKnown ok h e
  | [], _, _, hf => by cases hf
  | e :: jps, _, H, hf => by
    simp only [JoinsKnown] at H
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact H.1
    · exact JoinsKnown.find H.2 hf

end Joins

/-! ## The check is enough -/

/-- **Code that passes the check reads fields of constructor objects only.** `hW`: the functions of the program that it
reaches pass too. -/
theorem reads_of_known {prog : ProgEnv} {ok : String → Bool} {env : VarEnv} {h : Heap} {c : Code}
    (hW : ∀ f d, prog.decls.find? (·.name == f) = some d → ok f = true → readsKnown ok [] d.body = true)
    (hX : ExtTags (fun f => ok f && (prog.decls.find? (·.name == f)).isNone) prog.extCall) (hc : readsKnown ok [] c = true) (hL : LiveBelow h) : ReadsCtors prog env h c := by
  have none {h : Heap} {env : VarEnv} : EnvKnown h [] env := fun _ h => by cases h
  refine ⟨fun env jps h c S => LiveBelow h ∧ JoinsKnown ok h jps ∧ (∃ X, readsKnown ok X c = true ∧ EnvKnown h X env) ∧
    ∀ v h', TagsKept h h' → S v h', ?_, ?_, hL, by simp only [JoinsKnown], ⟨[], hc, none⟩, fun _ _ _ => trivial⟩
  · constructor
    case safe => intros; trivial
    case ret => rintro _ _ _ _ _ _ ⟨hL, -, -, hS⟩ -; exact hS _ _ (.refl hL)
    case letLit =>
      rintro _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩
      simp only [readsKnown] at hc
      exact ⟨hL, hJ, ⟨_, hc, hE.other⟩, hS⟩
    case letOp =>
      rintro _ _ _ _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - -
      simp only [readsKnown, Bool.and_eq_true] at hc
      exact ⟨hL, hJ, ⟨_, hc.2, hE.other⟩, hS⟩
    case alloc =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - - ha
      simp only [readsKnown, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hT, hv⟩ := (TagsKept.refl hL).alloc ha
      exact ⟨hT.below, hJ.keep hT, ⟨_, hc.2, (hE.keep hT).result (hv hc.1)⟩, fun v h' t => hS v h' (hT.trans t)⟩
    case reuse =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - - - ha
      simp only [readsKnown, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hT, hv⟩ := (TagsKept.refl hL).reuse hc.1.2 ha
      exact ⟨hT.below, hJ.keep hT, ⟨_, hc.2, (hE.keep hT).result hv⟩, fun v h' t => hS v h' (hT.trans t)⟩
    case rcInc =>
      rintro _ _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - hi
      simp only [readsKnown] at hc
      have hT := (TagsKept.refl hL).inc hi
      exact ⟨fun _ _ _ _ => trivial, hT.below, hJ.keep hT, ⟨_, hc, hE.keep hT⟩, fun v h' t => hS v h' (hT.trans t)⟩
    case rcDec =>
      rintro _ _ _ _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - hi
      simp only [readsKnown] at hc
      have hT := (TagsKept.refl hL).dec hi
      exact ⟨fun _ _ _ _ => trivial, hT.below, hJ.keep hT, ⟨_, hc, hE.keep hT⟩, fun v h' t => hS v h' (hT.trans t)⟩
    case callInternal =>
      rintro _ _ _ _ _ f _ _ _ _ _ _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - hd -
      simp only [readsKnown, Bool.and_eq_true] at hc
      exact ⟨hL, by simp only [JoinsKnown], ⟨[], hW f _ hd hc.1, none⟩, fun v h' hT =>
        ⟨hT.below, hJ.keep hT, ⟨_, hc.2, (hE.keep hT).other⟩, fun v h2 t => hS v h2 (hT.trans t)⟩⟩
    case callExtern =>
      rintro _ _ _ _ _ f _ _ _ _ Q ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ - hd hq
      simp only [readsKnown, Bool.and_eq_true] at hc
      obtain ⟨Q', h1, h2⟩ := hX f _ _ Q (by simp only [hc.1, hd, Option.isNone_none, Bool.and_self]) hL hq
      refine ⟨Q', h1, fun v h' q => ⟨(h2 v h' q).1, ?_⟩⟩
      have hT := (h2 v h' q).2
      exact ⟨hT.below, hJ.keep hT, ⟨_, hc.2, (hE.keep hT).other⟩, fun v h2 t => hS v h2 (hT.trans t)⟩
    case cases =>
      rintro _ _ _ _ alts d? _ _ _ b ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ hx hm
      cases d? with
      | none =>
        simp only [readsKnown] at hc
        obtain ⟨rfl, h1 | h1⟩ := hE.branch hL hx hc hm
        · exact ⟨hL, hJ, h1, hS⟩
        · cases h1
      | some c =>
        simp only [readsKnown, Bool.and_eq_true] at hc
        obtain ⟨rfl, h1 | h1⟩ := hE.branch hL hx hc.1 hm
        · exact ⟨hL, hJ, h1, hS⟩
        · cases h1; exact ⟨hL, hJ, ⟨X, hc.2, hE⟩, hS⟩
    case jp =>
      rintro _ _ _ id ps body k _ ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩
      simp only [readsKnown, Bool.and_eq_true] at hc
      refine ⟨hL, ?_, ⟨X, hc.2, hE⟩, hS⟩
      simp only [JoinsKnown, EntryKnown]
      exact ⟨⟨hJ, X, hE, hc.1⟩, hJ.filter _⟩
    case jmp =>
      rintro _ _ _ id _ _ _ ps _ _ _ _ ⟨hL, hJ, -, hS⟩ - hf hb
      have hK := hJ.find hf
      have hK' := hK
      simp only [EntryKnown] at hK
      obtain ⟨hJ', X, hE, hc⟩ := hK
      refine ⟨hL, ?_, ⟨_, hc, EnvKnown.params (fun x hx => hE x (List.mem_filter.1 hx).1) (fun x hx hp => ?_) hb⟩, hS⟩
      · simp only [JoinsKnown]; exact ⟨hK', hJ'.filter _⟩
      · have := (List.mem_filter.1 hx).2
        rw [List.contains_iff_mem.2 hp] at this
        cases this
  · constructor
    case letOp =>
      rintro _ _ _ _ _ op args _ _ vals ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ hm
      simp only [readsKnown, Bool.and_eq_true] at hc
      cases op <;> first | exact trivial | exact hE.vals hm hc.1
    case reuse =>
      rintro _ _ _ _ x _ _ _ _ _ sv ⟨hL, hJ, ⟨X, hc, hE⟩, hS⟩ hx
      simp only [readsKnown, Bool.and_eq_true] at hc
      exact (hE x (List.contains_iff_mem.1 hc.1.1) sv hx).2

/-! ## Why the check refuses a read of a parameter -/

/-- A function that returns the first field of its parameter 0, and a heap with an array (tag 246) of one element. -/
def firstField : Code := .letOp 1 .obj (.projObj 0) [0] (.ret 1)

def oneArray : Heap := ⟨[(0, ⟨1, 246, [.imm 7], [], false⟩)], 1⟩

/-- **No check of the code alone can accept `firstField`.** From `oneArray`, LNIR0 returns the element. In C,
`lean_ctor_get(o, 0)` reads the size of the array. -/
theorem param_read (prog : ProgEnv) :
    OmniEval prog [(0, .ptr 0)] [] oneArray firstField (fun v h => v = .imm 7 ∧ h = oneArray) ∧
      ¬ ReadsCtors prog [(0, .ptr 0)] oneArray firstField := by
  refine ⟨.letOp (argVals := [.ptr 0]) (v := .imm 7) rfl rfl (.ret (v := .imm 7) rfl rfl ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨I, -, hr, i⟩
  exact absurd (hr.letOp i rfl (.ptr 0) (List.mem_singleton.2 rfl) 0 _ rfl rfl) (by decide)

/-- LNIR0 reuses the cell of the array for an object with one field: the address stays 0. In C, `reuse_or_alloc_ctor` frees
the array and allocates, since the tag 246 is above `LeanMaxCtorTag`. So the check refuses a `reuse` of a parameter too. -/
theorem array_reuse : (heapReuse oneArray (.ptr 0) 0 [.imm 7] []).map (·.1) = some (.ptr 0) ∧
    readsKnown (fun _ => false) [] (.reuse 1 0 0 [] [] (.ret 1)) = false := by
  refine ⟨?_, by decide⟩
  simp [heapReuse, oneArray, Heap.lookup?, Heap.eraseCell, heapRcDecList, heapRcDecAux, valWellFormed]

/-- After a `cases` on the constructor tag 1, the same read passes. -/
theorem case_read : readsKnown (fun _ => false) [] firstField = false ∧
    readsKnown (fun _ => false) [] (.cases 0 [.ctorAlt 1 [] [] firstField] none) = true := by decide

end LeanNative.Proofs.Lowering.RtSim
