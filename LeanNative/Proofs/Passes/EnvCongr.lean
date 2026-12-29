import LeanNative.Semantics.ScalarLayout
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-! Code runs the same in two environments that agree on the variables it reads.
Heap, result and join points are identical; only unread variables may differ. -/
namespace LeanNative.Proofs.Passes.EnvCongr
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

def Reads (c : Code) (e o : VarEnv) := ∀ x, c.usesVar x = true → o.lookup? x = e.lookup? x

mutual
def Entry : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' => i = i' ∧ ps = ps' ∧ b = b' ∧ Stack js ks ∧
    ∀ x, b.usesVar x = true → x ∈ ps.map Param.id ∨ o.lookup? x = e.lookup? x
def Stack : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry r s ∧ Stack rs ss
  | _, _ => False
end

mutual
theorem entry_refl : ∀ r, Entry r r
  | .mk _ _ _ js _ => ⟨rfl, rfl, rfl, stack_refl js, fun _ _ => .inr rfl⟩
theorem stack_refl : ∀ js, Stack js js
  | [] => trivial
  | r :: rs => ⟨entry_refl r, stack_refl rs⟩
end

variable {e o : VarEnv} {js ks : JPEnv} {h : Heap} {x : VarId}

private theorem sameId {r s : JPEntry} (a : Entry r s) : r.id = s.id := by
  cases r; cases s; exact a.1

private theorem filterStack (i : JoinPointId) : ∀ {js ks : JPEnv}, Stack js ks →
    Stack (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], _ => trivial
  | r :: rs, s :: ss, a => by
    simp only [List.filter_cons, sameId (show Entry r s from a.1)]
    split
    · exact ⟨a.1, filterStack i a.2⟩
    · exact filterStack i a.2
  | [], _ :: _, a | _ :: _, [], a => a.elim

private theorem findStack (i : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry r s
  | [], _, _, _, h => by cases h
  | r :: rs, s :: ss, _, a, h => by
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId (show Entry r s from a.1)]
    split at h
    · cases h; exact ⟨_, rfl, a.1⟩
    · exact findStack i a.2 h
  | _ :: _, [], _, a, _ => a.elim

theorem mapM_agree {α β : Type} {f g : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, g x = f x) →
    xs.mapM g = xs.mapM f
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.mapM_cons, a x List.mem_cons_self, mapM_agree fun y hy => a y (List.mem_cons_of_mem _ hy)]

theorem bind_agree {d : VarId} (v : Val) (a : x = d ∨ o.lookup? x = e.lookup? x) :
    (o.bind d v).lookup? x = (e.bind d v).lookup? x := by
  simp only [lookup_bind]; split
  · rfl
  · exact a.resolve_left ‹_›

/-- A variable that the fold does not bind keeps its value. -/
theorem fold_other {xs : List VarId} (vs : List Val) (hx : x ∉ xs) :
    ((xs.zip vs).foldl (fun r p => r.bind p.1 p.2) e).lookup? x = e.lookup? x := by
  induction xs generalizing vs e with
  | nil => rfl
  | cons d xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons, not_or] at hx
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih vs hx.2]; simp [lookup_bind, hx.1]

theorem fold_agree {xs : List VarId} {vs : List Val} (len : xs.length = vs.length)
    (a : x ∈ xs ∨ o.lookup? x = e.lookup? x) :
    ((xs.zip vs).foldl (fun r p => r.bind p.1 p.2) o).lookup? x =
      ((xs.zip vs).foldl (fun r p => r.bind p.1 p.2) e).lookup? x := by
  induction xs generalizing vs e o with
  | nil => exact a.resolve_left List.not_mem_nil
  | cons d xs ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      refine ih (by simpa using len) ?_
      by_cases hx : x ∈ xs
      · exact .inl hx
      · exact .inr (bind_agree v (a.imp_left fun h => (List.mem_cons.mp h).resolve_right hx))

theorem bindParams_other : ∀ {ps : List Param} {vs : List Val} {e e' : VarEnv},
    bindParamList ps vs e = some e' → x ∉ ps.map Param.id → e'.lookup? x = e.lookup? x
  | [], [], _, _, hb, _ => by cases hb; rfl
  | p :: ps, v :: vs, _, _, hb, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [bindParams_other (ps := ps) hb hx.2]; simp [lookup_bind, hx.1]
  | [], _ :: _, _, _, hb, _ | _ :: _, [], _, _, hb, _ => by cases hb

theorem bindParams_agree : ∀ {ps : List Param} {vs : List Val} {e o e' : VarEnv},
    bindParamList ps vs e = some e' → ∃ o', bindParamList ps vs o = some o' ∧
      ∀ x, x ∈ ps.map Param.id ∨ o.lookup? x = e.lookup? x → o'.lookup? x = e'.lookup? x
  | [], [], _, o, _, hb => by cases hb; exact ⟨o, rfl, fun _ a => a.resolve_left List.not_mem_nil⟩
  | p :: ps, v :: vs, e, o, _, hb => by
    obtain ⟨o', ho, a⟩ := bindParams_agree (ps := ps) (o := o.bind p.id v) hb
    refine ⟨o', ho, fun x hx => a x ?_⟩
    by_cases hm : x ∈ ps.map Param.id
    · exact .inl hm
    · exact .inr (bind_agree v (Or.imp_left (fun h => (List.mem_cons.mp h).resolve_right hm) hx))
  | [], _ :: _, _, _, _, hb | _ :: _, [], _, _, _, hb => by cases hb

theorem uses_cases {y : VarId} {as : List (Alt Code)} {df : Option Code} :
    (Code.cases y as df).usesVar x = true ↔
      y = x ∨ Code.usesVarAltList x as = true ∨ df.any (·.usesVar x) = true := by
  cases df <;> simp [Code.usesVar, or_assoc]

theorem branch_agree {v : Val} {as : List (Alt Code)} {df : Option Code} {e' : VarEnv} {b : Code}
    (a : ∀ x, (Code.usesVarAltList x as || df.any (·.usesVar x)) = true →
      o.lookup? x = e.lookup? x)
    (hm : matchCases v h e as df = some (e', b)) :
    ∃ o', matchCases v h o as df = some (o', b) ∧ Reads b e' o' := by
  induction as with
  | nil =>
    cases df <;> cases hm
    exact ⟨o, rfl, fun x hx => a x (by simp [Code.usesVarAltList, hx])⟩
  | cons alt as ih =>
    have rest : ∀ x, (Code.usesVarAltList x as || df.any (·.usesVar x)) = true →
        o.lookup? x = e.lookup? x := fun x hx => a x (by
      simp only [Code.usesVarAltList, Bool.or_eq_true] at hx ⊢; exact Or.imp_left .inr hx)
    cases alt with
    | litAlt l body =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hit
        rw [ite_eq_left hit]
        cases hm
        exact ⟨o, rfl, fun x hx => a x (by simp [Code.usesVarAltList, Code.usesVarAlt, hx])⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih rest hm
    | ctorAlt t os ss body =>
      have here : ∀ x, body.usesVar x = true → x ∈ os ∨ x ∈ ss.map Prod.fst ∨
          o.lookup? x = e.lookup? x := by
        intro x hx
        by_cases h1 : x ∈ os
        · exact .inl h1
        by_cases h2 : x ∈ ss.map Prod.fst
        · exact .inr (.inl h2)
        refine .inr (.inr (a x ?_))
        have h2' : ss.any (·.1 == x) = false := by
          rw [List.any_eq_false]; intro p hp he
          exact h2 (List.mem_map.mpr ⟨p, hp, by simpa using he⟩)
        simp [Code.usesVarAltList, Code.usesVarAlt, h1, h2', hx]
      cases v with
      | imm n =>
        simp only [matchCases] at hm ⊢
        split at hm
        · rename_i hit
          rw [ite_eq_left hit]
          cases hm
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hit
          obtain ⟨⟨_, rfl⟩, rfl⟩ := hit
          exact ⟨o, rfl, fun x hx => by simpa using here x hx⟩
        · rename_i miss; rw [ite_eq_right miss]; exact ih rest hm
      | ptr p =>
        simp only [matchCases] at hm ⊢
        split at hm <;> try contradiction
        rename_i c hc
        split at hm
        · rename_i hit
          simp only [hit, ↓reduceIte]
          split at hm
          · rename_i nil
            rw [ite_eq_left nil]
            cases hm
            simp only [Bool.and_eq_true, List.isEmpty_iff] at nil
            obtain ⟨rfl, rfl⟩ := nil
            exact ⟨o, rfl, fun x hx => by simpa using here x hx⟩
          · rename_i nil
            rw [ite_eq_right nil]
            split at hm <;> try contradiction
            rename_i len
            rw [ite_eq_left len]
            split at hm <;> try contradiction
            rename_i hf
            cases hm
            simp only [beq_iff_eq] at len
            refine ⟨_, rfl, fun x hx => ?_⟩
            apply fold_agree (by simpa using (ScalarLayout.scalarFields_length hf).symm)
            rcases here x hx with h1 | h1 | h1
            · exact .inr (fold_agree len (.inl h1))
            · exact .inl h1
            · exact .inr (fold_agree len (.inr h1))
        · rename_i miss; rw [ite_eq_right miss]; exact ih rest hm
      | word _ _ => simp only [matchCases] at hm; contradiction
      | unit => simp only [matchCases] at hm; contradiction

private theorem guard_agree : ∀ {c : GuardCond}, (∀ x ∈ c.readVars, o.lookup? x = e.lookup? x) →
    evalGuard c o h = evalGuard c e h := by
  intro c a
  induction c <;> simp_all [GuardCond.readVars, evalGuard]

theorem congr {prog : ProgEnv} {c : Code} {Q : Val → Heap → Prop} (he : OmniEval prog e js h c Q) :
    ∀ o ks, Reads c e o → Stack js ks → OmniEval prog o ks h c Q := by
  have under {c k : Code} {d : VarId} {e o : VarEnv} (v : Val) (a : Reads c e o)
      (hu : ∀ x, x ≠ d → k.usesVar x = true → c.usesVar x = true) : Reads k (e.bind d v) (o.bind d v) :=
    fun x hx => bind_agree v (if h : x = d then .inl h else .inr (a x (hu x h hx)))
  induction he <;> intro o ks a j
  case ret hx hw hq => exact .ret ((a _ (by simp [Code.usesVar])).trans hx) hw hq
  case letLit ih => exact .letLit (ih _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j)
  case letOp ha hv _ ih =>
    exact .letOp ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha) hv
      (ih _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j)
  case alloc ha hs hh _ ih =>
    refine .alloc ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha)
      ((mapM_agree fun p hp => ?_).trans hs) hh
      (ih _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j)
    have := a p.1 (by simp only [Code.usesVar, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inr ⟨p, hp, by simp⟩))
    obtain ⟨y, t⟩ := p; simp only at this; simp only [this]
  case reuse hx ha hs hh _ ih =>
    refine .reuse ((a _ (by simp [Code.usesVar])).trans hx)
      ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha)
      ((mapM_agree fun p hp => ?_).trans hs) hh
      (ih _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j)
    have := a p.1 (by simp only [Code.usesVar, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inr ⟨p, hp, by simp⟩))
    obtain ⟨y, t⟩ := p; simp only at this; simp only [this]
  case rcInc hx hh _ ih =>
    exact .rcInc ((a _ (by simp [Code.usesVar])).trans hx) hh (ih _ _ (fun x hk => a x (by simp [Code.usesVar, hk])) j)
  case rcDec hx hh _ ih =>
    exact .rcDec ((a _ (by simp [Code.usesVar])).trans hx) hh (ih _ _ (fun x hk => a x (by simp [Code.usesVar, hk])) j)
  case callInternal ha hd hp hb _ _ ik =>
    exact .callInternal ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha) hd hp hb
      fun v h q => ik v h q _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j
  case callExtern ha hd hx _ ik =>
    exact .callExtern ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha) hd hx
      fun v h q => ik v h q _ _ (under _ a fun x hx hk => by simp [Code.usesVar, hk, Ne.symm hx]) j
  case cases df _ _ _ hx hm _ ih =>
    obtain ⟨_, hm', a'⟩ := branch_agree (fun x hk => a x (by
      cases df <;> simp_all [Code.usesVar, or_assoc])) hm
    exact .cases ((a _ (by cases df <;> simp [Code.usesVar])).trans hx) hm' (ih _ _ a' j)
  case jp ps _ _ _ _ ih =>
    refine .jp (ih _ _ (fun x hk => a x (by simp [Code.usesVar, hk])) ?_)
    refine ⟨⟨rfl, rfl, rfl, j, fun x hx => ?_⟩, filterStack _ j⟩
    by_cases hp : x ∈ ps.map Param.id
    · exact .inl hp
    · refine .inr (a x ?_)
      have : ps.any (fun p : Param => p.id == x) = false := by
        rw [List.any_eq_false]; intro p hm he
        exact hp (List.mem_map.mpr ⟨p, hm, by simpa using he⟩)
      simp [Code.usesVar, this, hx]
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack _ j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl, rfl, rfl, jc, ac⟩ := hr
    obtain ⟨_, hp', a'⟩ := bindParams_agree hp
    exact .jmp ((mapM_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans ha) hf hp'
      (ih _ _ (fun x hx => a' x (ac x hx)) ⟨entry, filterStack _ jc⟩)
  case guardTrue hg _ ih =>
    exact .guardTrue ((guard_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans hg)
      (ih _ _ (fun x hk => a x (by simp [Code.usesVar, hk])) j)
  case guardFalse hg _ ih =>
    exact .guardFalse ((guard_agree fun x hx => a x (by simp [Code.usesVar, hx])).trans hg)
      (ih _ _ (fun x hk => a x (by simp [Code.usesVar, hk])) j)

end LeanNative.Proofs.Passes.EnvCongr
