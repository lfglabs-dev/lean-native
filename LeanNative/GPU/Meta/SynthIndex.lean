/-!
# Typeclass Instance Head-Key Index (`LeanNative.GPU.Meta.SynthIndex`)

Self-contained typeclass instance head-key index implementing metadata/app-spine
head extraction, 64-bit signature/mask discrimination filtering, priority-ordered
deduplicated candidate retrieval, and no-false-negative theorems.
-/

namespace LeanNative.GPU.Meta.SynthIndex

inductive KeyExpr where
  | const (nameId : UInt32)
  | app (fn arg : KeyExpr)
  | mdata (inner : KeyExpr)
  | assignedMVar (inner : KeyExpr)
  | openMVar
  | other
  deriving Repr, DecidableEq, Inhabited, BEq

structure InstanceSpec where
  declId      : UInt32
  classNameId : UInt32
  priority    : UInt32 := 1000
  sig         : UInt64 := 0
  mask        : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure ClassInstanceIndex where
  allEntries   : List InstanceSpec := []
  byClass      : List (UInt32 × List InstanceSpec) := []
  classNameIds : List UInt32 := []
  deriving Repr, DecidableEq, Inhabited, BEq

def headConstId? (e : KeyExpr) : Option UInt32 :=
  match e with
  | .const nid => some nid
  | .app fn _ => headConstId? fn
  | .mdata inner => headConstId? inner
  | .assignedMVar inner => headConstId? inner
  | .openMVar | .other => none

def matchesSigMask (termSig : UInt64) (spec : InstanceSpec) : Bool :=
  (termSig &&& spec.mask) == (spec.sig &&& spec.mask)

def queryDiscrFilter (termSig : UInt64) (entries : List InstanceSpec) : List InstanceSpec :=
  entries.filter (matchesSigMask termSig)

def instBefore (a b : InstanceSpec) : Bool :=
  a.priority > b.priority || (a.priority == b.priority && a.declId < b.declId)

def hasDeclId (did : UInt32) (xs : List InstanceSpec) : Bool :=
  xs.any (fun s => s.declId == did)

def insertSorted (x : InstanceSpec) (xs : List InstanceSpec) : List InstanceSpec :=
  match xs with
  | [] => [x]
  | y :: ys => if instBefore x y then x :: y :: ys else y :: insertSorted x ys

def insertSortedDedup (x : InstanceSpec) (xs : List InstanceSpec) : List InstanceSpec :=
  if hasDeclId x.declId xs then xs else insertSorted x xs

def mergeUniqueSorted (acc extra : List InstanceSpec) : List InstanceSpec :=
  match extra with
  | [] => acc
  | x :: rest => mergeUniqueSorted (insertSortedDedup x acc) rest

def lookupClass (byClass : List (UInt32 × List InstanceSpec)) (cid : UInt32) : List InstanceSpec :=
  match byClass with
  | [] => []
  | (c, bucket) :: rest => if c == cid then bucket else lookupClass rest cid

def insertClassSpec (spec : InstanceSpec) (byClass : List (UInt32 × List InstanceSpec)) :
    List (UInt32 × List InstanceSpec) :=
  match byClass with
  | [] => [(spec.classNameId, [spec])]
  | (c, bucket) :: rest =>
    if c == spec.classNameId then (c, insertSortedDedup spec bucket) :: rest
    else (c, bucket) :: insertClassSpec spec rest

def addClassId (cid : UInt32) (cids : List UInt32) : List UInt32 :=
  if cids.contains cid then cids else cid :: cids

def buildClassIndexAux (specs : List InstanceSpec) (idx : ClassInstanceIndex) : ClassInstanceIndex :=
  match specs with
  | [] => idx
  | sp :: rest =>
    let idx1 : ClassInstanceIndex := {
      allEntries := idx.allEntries
      byClass := insertClassSpec sp idx.byClass
      classNameIds := addClassId sp.classNameId idx.classNameIds }
    buildClassIndexAux rest idx1

def buildClassIndex (specs : List InstanceSpec) : ClassInstanceIndex :=
  buildClassIndexAux specs { allEntries := specs }

def isClassGoal (cidx : ClassInstanceIndex) (goal : KeyExpr) : Bool :=
  match headConstId? goal with
  | some nid => cidx.classNameIds.contains nid
  | none => false

def collectCandidates (cidx : ClassInstanceIndex) (termSig : UInt64) (headConst? : Option UInt32) :
    List InstanceSpec :=
  let discr := mergeUniqueSorted [] (queryDiscrFilter termSig cidx.allEntries)
  let fallback := match headConst? with | some cid => lookupClass cidx.byClass cid | none => []
  mergeUniqueSorted discr fallback

theorem headConstId_strips_wrappers (fn arg : KeyExpr) :
    headConstId? (.mdata fn) = headConstId? fn ∧
    headConstId? (.assignedMVar fn) = headConstId? fn ∧
    headConstId? (.app fn arg) = headConstId? fn :=
  ⟨rfl, rfl, rfl⟩

theorem matchesSigMask_and_wildcard_no_false_negative
    (termSig : UInt64) (spec : InstanceSpec) (entries : List InstanceSpec) :
    ((termSig &&& spec.mask) = (spec.sig &&& spec.mask) → matchesSigMask termSig spec = true) ∧
    (spec ∈ entries → (termSig &&& spec.mask) = (spec.sig &&& spec.mask) →
      spec ∈ queryDiscrFilter termSig entries) ∧
    (spec ∈ entries → spec.mask = 0 → spec ∈ queryDiscrFilter termSig entries) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq; simp [matchesSigMask, heq]
  · intro hmem heq
    simp only [queryDiscrFilter, List.mem_filter]
    exact ⟨hmem, by simp [matchesSigMask, heq]⟩
  · intro hmem hzero
    simp only [queryDiscrFilter, List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp [matchesSigMask, hzero]

private theorem hasDeclId_iff (did : UInt32) (xs : List InstanceSpec) :
    hasDeclId did xs = true ↔ ∃ s ∈ xs, s.declId = did := by
  induction xs with
  | nil => simp [hasDeclId]
  | cons y ys ih =>
    simp only [hasDeclId, List.any_cons, Bool.or_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · intro h
      rcases h with heq | htail
      · exact ⟨y, List.mem_cons_self, heq⟩
      · rcases ih.mp htail with ⟨s, hs, hd⟩
        exact ⟨s, List.mem_cons_of_mem _ hs, hd⟩
    · intro ⟨s, hs, hd⟩
      rcases List.mem_cons.mp hs with rfl | htail
      · exact Or.inl hd
      · exact Or.inr (ih.mpr ⟨s, htail, hd⟩)

private theorem mem_insertSorted (x s : InstanceSpec) (xs : List InstanceSpec) :
    s ∈ insertSorted x xs ↔ s = x ∨ s ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    by_cases h : instBefore x y = true
    · simp [insertSorted, h, List.mem_cons]
    · simp only [insertSorted, h, Bool.false_eq_true, ite_false, List.mem_cons, ih]
      exact ⟨fun hm => by rcases hm with rfl | rfl | hm <;> simp [*],
             fun hm => by rcases hm with rfl | rfl | hm <;> simp [*]⟩

private theorem mem_insertSortedDedup_old (x s : InstanceSpec) (xs : List InstanceSpec)
    (hs : s ∈ xs) : s ∈ insertSortedDedup x xs := by
  by_cases h : hasDeclId x.declId xs = true
  · simp [insertSortedDedup, h, hs]
  · simp only [insertSortedDedup, h, Bool.false_eq_true, ite_false]
    exact (mem_insertSorted x s xs).mpr (Or.inr hs)

private theorem exists_declId_insertSortedDedup (x : InstanceSpec) (xs : List InstanceSpec) :
    ∃ t ∈ insertSortedDedup x xs, t.declId = x.declId := by
  by_cases h : hasDeclId x.declId xs = true
  · rcases (hasDeclId_iff x.declId xs).mp h with ⟨t, ht, hd⟩
    exact ⟨t, by simp [insertSortedDedup, h, ht], hd⟩
  · refine ⟨x, ?_, rfl⟩
    simp only [insertSortedDedup, h, Bool.false_eq_true, ite_false]
    exact (mem_insertSorted x x xs).mpr (Or.inl rfl)

private theorem mem_mergeUniqueSorted_old (acc extra : List InstanceSpec) (s : InstanceSpec)
    (hs : s ∈ acc) : s ∈ mergeUniqueSorted acc extra := by
  induction extra generalizing acc with
  | nil => exact hs
  | cons x rest ih => exact ih _ (mem_insertSortedDedup_old x s acc hs)

private theorem exists_declId_mergeUniqueSorted (acc extra : List InstanceSpec) (s : InstanceSpec)
    (hs : s ∈ extra) : ∃ t ∈ mergeUniqueSorted acc extra, t.declId = s.declId := by
  induction extra generalizing acc with
  | nil => cases hs
  | cons x rest ih =>
    rcases List.mem_cons.mp hs with rfl | htail
    · rcases exists_declId_insertSortedDedup s acc with ⟨t, ht, hd⟩
      exact ⟨t, mem_mergeUniqueSorted_old _ rest t ht, hd⟩
    · exact ih _ htail

private theorem lookup_insertClassSpec_old
    (sp s : InstanceSpec) (byClass : List (UInt32 × List InstanceSpec)) (cid : UInt32)
    (hmem : s ∈ lookupClass byClass cid) :
    s ∈ lookupClass (insertClassSpec sp byClass) cid := by
  induction byClass with
  | nil => simp [lookupClass] at hmem
  | cons entry rest ih =>
    rcases entry with ⟨c, bucket⟩
    by_cases hc : c = sp.classNameId
    · have hcB : (c == sp.classNameId) = true := beq_iff_eq.mpr hc
      by_cases hq : c = cid
      · have hqB : (c == cid) = true := beq_iff_eq.mpr hq
        simp only [insertClassSpec, hcB, ite_true, lookupClass, hqB] at hmem ⊢
        exact mem_insertSortedDedup_old sp s bucket hmem
      · have hqB : (c == cid) = false := beq_false_of_ne hq
        simp only [insertClassSpec, hcB, ite_true, lookupClass, hqB, Bool.false_eq_true, ite_false] at hmem ⊢
        exact hmem
    · have hne : (c == sp.classNameId) = false := beq_false_of_ne hc
      by_cases hq : c = cid
      · have hqB : (c == cid) = true := beq_iff_eq.mpr hq
        simp only [insertClassSpec, hne, Bool.false_eq_true, ite_false, lookupClass, hqB, ite_true] at hmem ⊢
        exact hmem
      · have hnq : (c == cid) = false := beq_false_of_ne hq
        simp only [insertClassSpec, hne, Bool.false_eq_true, ite_false, lookupClass, hnq] at hmem ⊢
        exact ih hmem

private theorem buildClassIndexAux_preserves_all_and_byClass
    (specs : List InstanceSpec) (idx : ClassInstanceIndex) (cid : UInt32) (s : InstanceSpec) :
    (buildClassIndexAux specs idx).allEntries = idx.allEntries ∧
    (s ∈ lookupClass idx.byClass cid → s ∈ lookupClass (buildClassIndexAux specs idx).byClass cid) := by
  induction specs generalizing idx with
  | nil => exact ⟨rfl, fun h => h⟩
  | cons sp rest ih =>
    have hrest := ih {
      allEntries := idx.allEntries
      byClass := insertClassSpec sp idx.byClass
      classNameIds := addClassId sp.classNameId idx.classNameIds }
    refine ⟨hrest.1, fun hmem => hrest.2 (lookup_insertClassSpec_old sp s idx.byClass cid hmem)⟩

private theorem buildClassIndexAux_inserts_byClass
    (specs : List InstanceSpec) (idx : ClassInstanceIndex) (sp : InstanceSpec)
    (hsp : sp ∈ specs) :
    ∃ t ∈ lookupClass (buildClassIndexAux specs idx).byClass sp.classNameId, t.declId = sp.declId := by
  induction specs generalizing idx with
  | nil => cases hsp
  | cons x rest ih =>
    rcases List.mem_cons.mp hsp with rfl | htail
    · have hhead : ∃ t ∈ lookupClass (insertClassSpec sp idx.byClass) sp.classNameId, t.declId = sp.declId := by
        induction idx.byClass with
        | nil => exact ⟨sp, by simp [insertClassSpec, lookupClass], rfl⟩
        | cons entry restBc ihBc =>
          rcases entry with ⟨c, bucket⟩
          by_cases hc : c = sp.classNameId
          · subst hc
            rcases exists_declId_insertSortedDedup sp bucket with ⟨t, ht, hd⟩
            exact ⟨t, by simp [insertClassSpec, lookupClass, ht], hd⟩
          · have hne : (c == sp.classNameId) = false := beq_false_of_ne hc
            rcases ihBc with ⟨t, ht, hd⟩
            exact ⟨t, by simp [insertClassSpec, hne, lookupClass, ht], hd⟩
      rcases hhead with ⟨t, ht, hd⟩
      exact ⟨t, (buildClassIndexAux_preserves_all_and_byClass rest _ sp.classNameId t).2 ht, hd⟩
    · exact ih _ htail

theorem collectCandidates_no_false_negative
    (specs : List InstanceSpec) (spec : InstanceSpec) (termSig : UInt64) (cid : UInt32)
    (hmem : spec ∈ specs)
    (hmatch : (termSig &&& spec.mask) = (spec.sig &&& spec.mask) ∨ spec.classNameId = cid) :
    ∃ s ∈ collectCandidates (buildClassIndex specs) termSig (some cid), s.declId = spec.declId := by
  rcases hmatch with hsig | hcid
  · have hall : (buildClassIndex specs).allEntries = specs :=
      (buildClassIndexAux_preserves_all_and_byClass specs { allEntries := specs } cid spec).1
    have hfilt : spec ∈ queryDiscrFilter termSig (buildClassIndex specs).allEntries := by
      rw [hall]
      exact (matchesSigMask_and_wildcard_no_false_negative termSig spec specs).2.1 hmem hsig
    rcases exists_declId_mergeUniqueSorted [] _ spec hfilt with ⟨t, ht, hdt⟩
    exact ⟨t, mem_mergeUniqueSorted_old _ _ t ht, hdt⟩
  · rcases buildClassIndexAux_inserts_byClass specs { allEntries := specs } spec hmem with ⟨t, ht, hdt⟩
    rw [hcid] at ht
    rcases exists_declId_mergeUniqueSorted _ _ t ht with ⟨s, hs, hds⟩
    exact ⟨s, hs, hds.trans hdt⟩

private theorem map_declId_insertSorted_nodup (x : InstanceSpec) (xs : List InstanceSpec)
    (hnot : hasDeclId x.declId xs = false) (hnodup : (xs.map (fun s => s.declId)).Nodup) :
    ((insertSorted x xs).map (fun s => s.declId)).Nodup := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hne : x.declId ≠ y.declId := by
      intro heq
      have ht : hasDeclId x.declId (y :: ys) = true := by simp [hasDeclId, heq]
      simp [hnot] at ht
    have hnot_ys : hasDeclId x.declId ys = false := by
      cases hys : hasDeclId x.declId ys
      · rfl
      · rcases (hasDeclId_iff x.declId ys).mp hys with ⟨z, hz, hzd⟩
        have ht : hasDeclId x.declId (y :: ys) = true :=
          (hasDeclId_iff x.declId (y :: ys)).mpr ⟨z, List.mem_cons_of_mem _ hz, hzd⟩
        simp [hnot] at ht
    have hnd_ys : (ys.map (fun s => s.declId)).Nodup := (List.nodup_cons.mp (by simpa using hnodup)).2
    have hny : y.declId ∉ ys.map (fun s => s.declId) := (List.nodup_cons.mp (by simpa using hnodup)).1
    by_cases hb : instBefore x y = true
    · simp only [insertSorted, hb, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | hys
        · exact hne heq
        · rcases List.mem_map.mp hys with ⟨z, hz, hzd⟩
          have ht : hasDeclId x.declId (y :: ys) = true :=
            (hasDeclId_iff x.declId (y :: ys)).mpr ⟨z, List.mem_cons_of_mem _ hz, hzd⟩
          simp [hnot] at ht
      · exact ⟨hny, hnd_ys⟩
    · simp only [insertSorted, hb, Bool.false_eq_true, ite_false, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnot_ys hnd_ys⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨z, hz, hzd⟩
      rcases (mem_insertSorted x z ys).mp hz with rfl | hys
      · exact hne hzd
      · exact hny (List.mem_map.mpr ⟨z, hys, hzd⟩)

theorem collectCandidates_nodup_declIds
    (cidx : ClassInstanceIndex) (termSig : UInt64) (headConst? : Option UInt32) :
    ((collectCandidates cidx termSig headConst?).map (fun s => s.declId)).Nodup := by
  have hmerge : ∀ acc extra, (acc.map (fun s => s.declId)).Nodup →
      ((mergeUniqueSorted acc extra).map (fun s => s.declId)).Nodup := by
    intro acc extra hnd
    induction extra generalizing acc with
    | nil => exact hnd
    | cons x rest ih =>
      apply ih
      by_cases h : hasDeclId x.declId acc = true
      · simp [insertSortedDedup, h, hnd]
      · have hf : hasDeclId x.declId acc = false := by cases hc : hasDeclId x.declId acc <;> simp_all
        simp only [insertSortedDedup, hf, Bool.false_eq_true, ite_false]
        exact map_declId_insertSorted_nodup x acc hf hnd
  exact hmerge _ _ (hmerge [] _ List.nodup_nil)

end LeanNative.GPU.Meta.SynthIndex
