import LeanNative.Proofs.Passes.ScalarSetter
import LeanNative.Proofs.Passes.UnboxLookup

namespace LeanNative.Proofs.Passes.FoldScalarInitProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.FoldScalarInit LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ScalarSetter
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

variable {ext : ExtOracle} {m : Module} {e : VarEnv} {js : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop}

theorem findDecl (m : Module) (fn : String) :
    (runModule m).decls.find? (·.name == fn) =
      (m.decls.find? (·.name == fn)).map (runDecl (runtimeSetters m.decls)) := by
  unfold runModule
  rw [List.find?_map]; rfl

theorem not_defined {ds : List Decl} {fn : String} (h : fn ∈ runtimeSetters ds) :
    ds.find? (·.name == fn) = none := by
  have := (List.mem_filter.mp h).2
  simpa [List.find?_eq_none] using this

def readSlot (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) :=
  fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none

theorem slot_cons {p : VarId × ScalarTy} {ss : Slots} {fs : Fields}
    (hs : (p::ss).mapM (readSlot e) = some fs) :
    ∃ g gs, readSlot e p = some g ∧ ss.mapM (readSlot e) = some gs ∧ fs = g::gs := by
  rw [List.mapM_cons] at hs
  cases hf : readSlot e p with
  | none => simp [hf] at hs
  | some g =>
    cases ht : ss.mapM (readSlot e) with
    | none => simp [hf, ht] at hs
    | some gs => simp [hf, ht] at hs; exact ⟨g, gs, rfl, rfl, hs.symm⟩

theorem slots_bytes {ss : Slots} {fs : Fields} (hs : ss.mapM (readSlot e) = some fs) :
    bytes fs = (ss.map (·.2.byteSize)).sum := by
  induction ss generalizing fs with
  | nil => cases hs; rfl
  | cons p ss ih =>
    obtain ⟨x,s⟩ := p
    obtain ⟨_,_,hf,ht,rfl⟩ := slot_cons hs
    unfold readSlot at hf
    cases hu : e.lookup? x with
    | none => simp [hu] at hf
    | some v =>
      cases v <;> simp [hu] at hf
      obtain ⟨_, rfl⟩ := hf
      simp [bytes, ih ht]

theorem field_split {off : Nat} {ss pre post : Slots} {f : VarId × ScalarTy}
    (h : field? off ss = some (pre, f, post)) :
    ss = pre ++ f :: post ∧ off = (pre.map (·.2.byteSize)).sum := by
  induction ss generalizing off pre with
  | nil => simp [field?] at h
  | cons p ss ih =>
    obtain ⟨z,s⟩ := p
    unfold field? at h
    split at h
    · cases h; simp_all
    · split at h <;> try contradiction
      split at h <;> cases h
      rename_i hf
      obtain ⟨rfl, ho⟩ := ih hf
      refine ⟨rfl, ?_⟩
      simp only [List.map_cons, List.sum_cons]; omega

theorem slots_split {pre post : Slots} {z : VarId} {s : ScalarTy} {fs : Fields}
    (hs : (pre ++ (z,s)::post).mapM (readSlot e) = some fs) :
    ∃ fp w fq, fs = fp ++ (s,w)::fq ∧ pre.mapM (readSlot e) = some fp ∧
      post.mapM (readSlot e) = some fq := by
  induction pre generalizing fs with
  | nil =>
    obtain ⟨g,fq,hf,ht,rfl⟩ := slot_cons (ss := post) hs
    unfold readSlot at hf
    cases hu : e.lookup? z with
    | none => simp [hu] at hf
    | some v =>
      cases v <;> simp [hu] at hf
      obtain ⟨_, rfl⟩ := hf
      exact ⟨[], _, fq, rfl, rfl, ht⟩
  | cons p pre ih =>
    obtain ⟨g,_,hf,ht,rfl⟩ := slot_cons (ss := pre ++ (z,s)::post) hs
    obtain ⟨fp,w,fq,rfl,hp,hq⟩ := ih ht
    exact ⟨g::fp, w, fq, rfl, by rw [List.mapM_cons, hf, hp]; rfl, hq⟩

theorem slots_join {pre post : Slots} {x : VarId} {s : ScalarTy} {w : BitVec 64} {fp fq : Fields}
    (hp : pre.mapM (readSlot e) = some fp) (hx : e.lookup? x = some (.word s w))
    (hq : post.mapM (readSlot e) = some fq) :
    (pre ++ (x,s)::post).mapM (readSlot e) = some (fp ++ (s,s.clamp w)::fq) := by
  rw [List.mapM_append, hp, List.mapM_cons, hq]
  simp [readSlot, hx, show (s == s) = true by cases s <;> rfl]

/-- The allocated cell holds the values of the current operands. All of them still
    resolve in the environment before the allocation. -/
theorem collect_sim (law : SetterSpec ext) {d tag w : Nat} {ss vs : Slots}
    {k body : Code} {os : List Val} {fs : Fields} {bound : List VarId} {cur : VarEnv}
    (hc : collect (runtimeSetters m.decls) d (8 * os.length) w bound ss k = some (vs, body))
    (hs : ss.mapM (readSlot e) = some fs)
    (hd : cur.lookup? d = some (.ptr h.nextAddr))
    (ha : ∀ x, x ∉ bound → cur.lookup? x = e.lookup? x)
    (he : OmniEval (progOf ext (runModule m)) cur js (fresh h tag os (layoutScalars fs)) k Q) :
    ∃ out, vs.mapM (readSlot e) = some out ∧
      OmniEval (progOf ext (runModule m)) cur js (fresh h tag os (layoutScalars out)) body Q := by
  induction hz : sizeOf k using Nat.strongRecOn generalizing ss vs k body fs bound cur w with
  | ind n ih =>
    rw [collect_eq] at hc
    split at hc
    · rename_i wr bound ss i off r fn a b x k
      split at hc <;> try contradiction
      rename_i pre z s post hf
      split at hc <;> try contradiction
      rename_i ok
      obtain ⟨rfl,rfl,hi,hr,hxi,hx,hfn,hn,hcl,hb,hal⟩ := ok
      split at hc <;> try contradiction
      rename_i vs' body' hc'
      cases hc
      obtain ⟨rfl, ho⟩ := field_split hf
      obtain ⟨fp,old,fq,rfl,hp,hq⟩ := slots_split hs
      rw [← slots_bytes hp] at ho
      cases he with
      | letLit he =>
        cases he with
        | callInternal _ hint =>
          simp [progOf, findDecl, not_defined hn] at hint
        | callExtern args _ hxcall cont =>
          obtain ⟨_,_,hd',ht',rfl⟩ := mapM_cons_some args
          obtain ⟨_,_,hi',ht2,rfl⟩ := mapM_cons_some ht'
          obtain ⟨v,_,hv,ht3,rfl⟩ := mapM_cons_some ht2
          cases ht3
          simp only [lookup_bind, ite_eq_right (Ne.symm hi), hd, Option.some.injEq] at hd'
          simp only [lookup_bind, ↓reduceIte, Option.some.injEq] at hi'
          rw [← hd', ← hi'] at hxcall
          obtain ⟨v,rfl,post⟩ := law s fn h tag os fp fq old _ v _ hfn (by omega) (hcl.symm ▸ hal) hxcall
          simp only [lookup_bind, ite_eq_right hxi, ha x hx] at hv
          obtain ⟨out,hout,ev⟩ := ih (sizeOf k) (by subst hz; simp; omega) hc'
            (slots_join hp hv hq) (by simp [lookup_bind, Ne.symm hr, Ne.symm hi, hd])
            (by intro y hy; simp only [List.mem_cons, not_or] at hy
                simp [lookup_bind, hy.1, hy.2.1, ha y hy.2.2]) (cont _ _ post) rfl
          exact ⟨out, hout, .letLit (.letLit (by simpa only [evalLit] using ev))⟩
    · split at hc <;> cases hc
      exact ⟨fs, hs, he⟩

/-- A matching allocation and all its setters refine to one allocation, with
    exactly the same postcondition, heap and lexical stack. -/
theorem window_sim (law : SetterSpec ext) {d tag : Nat} {os : List VarId}
    {ss : Slots} {k : Code}
    (he : OmniEval (progOf ext (runModule m)) e js h (.alloc d tag os ss k) Q) :
    OmniEval (progOf ext (runModule m)) e js h (window (runtimeSetters m.decls) d tag os ss k) Q := by
  rw [window_eq]
  split
  case isFalse => exact he
  split
  case h_2 => exact he
  rename_i vs body hc
  cases he with
  | alloc ha hs hh ev =>
    unfold heapAlloc at hh
    split at hh
    · contradiction
    rename_i live
    cases hh
    rw [UnboxSim.mapM_length' ha] at hc
    obtain ⟨out,hout,ev'⟩ := collect_sim (h := h) (tag := tag) (e := e)
      (ext := ext) (m := m) law hc hs (by simp [lookup_bind])
      (by intro x hx; simp at hx; simp [lookup_bind,hx]) ev
    exact .alloc ha hout (by unfold heapAlloc; rw [ite_eq_right live]; rfl) ev'

theorem branchSim {v : Val} {as : List (Alt Code)} {df : Option Code}
    {e' : VarEnv} {b : Code} (ds : List String)
    (hm : matchCases v h e as df = some (e', b)) :
    matchCases v h e (foldAlts ds as) (foldOpt ds df) = some (e', foldCode ds b) := by
  induction as with
  | nil => cases df <;> cases hm; rfl
  | cons alt as ih =>
    cases alt with
    | litAlt l body =>
      simp only [foldAlts, matchCases] at hm ⊢
      split at hm
      · rename_i hit
        rw [ite_eq_left hit]
        cases hm
        rfl
      · rename_i miss; rw [ite_eq_right miss]; exact ih hm
    | ctorAlt t os ss body =>
      cases v <;> simp only [foldAlts, matchCases] at hm ⊢
      all_goals repeat' first | split at hm | contradiction
      all_goals simp_all only [↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
      all_goals first | exact ih hm | skip
      all_goals obtain ⟨rfl, rfl⟩ := hm; exact ⟨trivial, rfl⟩

variable {ds : List String}
mutual
def Entry (ds : List String) : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' =>
    i = i' ∧ ps = ps' ∧ e = o ∧ Stack ds js ks ∧ b' = foldCode ds b
def Stack (ds : List String) : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry ds r s ∧ Stack ds rs ss
  | _, _ => False
end

theorem sameId {r s : JPEntry} (a : Entry ds r s) : r.id = s.id := by
  cases r; cases s; exact a.1

theorem filterStack (i : JoinPointId) : ∀ {js ks : JPEnv}, Stack ds js ks →
    Stack ds (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], _ => trivial
  | r :: rs, s :: ss, a => by
    simp only [List.filter_cons, sameId (show Entry ds r s from a.1)]
    split
    · exact ⟨a.1, filterStack i a.2⟩
    · exact filterStack i a.2
  | [], _ :: _, a | _ :: _, [], a => a.elim

theorem findStack (i : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack ds js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry ds r s
  | [], _, _, _, h => by cases h
  | r :: rs, s :: ss, _, a, h => by
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId (show Entry ds r s from a.1)]
    split at h
    · cases h; exact ⟨_, rfl, a.1⟩
    · exact findStack i a.2 h
  | _ :: _, [], _, a, _ => a.elim

theorem fold_sim (law : SetterSpec ext) {c : Code} (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ ks, Stack (runtimeSetters m.decls) js ks →
      OmniEval (progOf ext (runModule m)) e ks h (foldCode (runtimeSetters m.decls) c) Q := by
  induction he <;> intro ks j <;> rw [foldCode]
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih _ j)
  case letOp ha hv _ ih => exact .letOp ha hv (ih _ j)
  case alloc ha hs hh _ ih => exact window_sim law (.alloc ha hs hh (ih _ j))
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih _ j)
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih _ j)
  case rcDec hx hh _ ih => exact .rcDec hx hh (ih _ j)
  case callInternal ha hd hp _ _ ib ik =>
    refine .callInternal (d := runDecl _ _) ha ((findDecl m _).trans
      (congrArg (Option.map _) hd)) hp (ib [] trivial) ?_
    exact fun v h q => ik v h q _ j
  case callExtern ha hd hx _ ik =>
    refine .callExtern ha ((findDecl m _).trans
      (congrArg (Option.map _) hd)) hx ?_
    exact fun v h q => ik v h q _ j
  case cases hx hm _ ih =>
    exact .cases hx (branchSim _ hm) (ih _ j)
  case jp ih => exact .jp (ih _ ⟨⟨rfl,rfl,rfl,j,rfl⟩, filterStack _ j⟩)
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack _ j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl,rfl,rfl,jc,rfl⟩ := hr
    exact .jmp ha hf hp (ih _ ⟨entry, filterStack _ jc⟩)
  case guardTrue hg _ ih => exact .guardTrue hg (ih _ j)
  case guardFalse hg _ ih => exact .guardFalse hg (ih _ j)

theorem foldScalarInit_passSound (law : SetterSpec ext) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, fun fn d hd => ⟨runDecl (runtimeSetters m.decls) d, by rw [findDecl, hd]; rfl, rfl, ?_⟩⟩
  intro roots env h Q _ _ he
  exact fold_sim law he [] trivial

end LeanNative.Proofs.Passes.FoldScalarInitProofs
