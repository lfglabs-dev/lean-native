import LeanNative.Proofs.Passes.JoinSinkProofs
import LeanNative.Proofs.Passes.SinkBoxDropProofs
import LeanNative.Proofs.Passes.UnboxFacts
import LeanNative.Proofs.Passes.UnboxLookup

/-! `thread` and `outline` keep every run, in every module and with every external function.
Both runs have the same heap at every point, so no fact about a runtime call is needed. -/
namespace LeanNative.Proofs.Passes.ThreadCaseProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform LeanNative.Transform.ThreadCase
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)
open LeanNative.Proofs.Passes.EnvCongr (bindParams_other)
open LeanNative.Proofs.Passes.JoinSinkProofs (bindParams_length mapM_length bind_values)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.SinkBoxDropProofs
  (CellSub cellSub_refl cellSub_write heapRcDec_cellSub)

variable {ext : ExtOracle} {m : Module} {prog : ProgEnv} {e o a : VarEnv} {js ks : JPEnv}
  {h h' : Heap} {Q : Val → Heap → Prop} {K : Known} {W : Ways} {n : Nat} {x d : VarId} {v : Val}
  {f : Fact} {j : JoinPointId}

/-! ### What the pass knows is true -/

/-- `v` has the tag, and its fields are the values of `objs`. -/
structure IsObj (e : VarEnv) (h : Heap) (own : Bool) (tag : Nat) (objs : List VarId) (v : Val) : Prop where
  imm : ∀ w, v = .imm w → w = tag
  below : ∀ a : Addr, v = .ptr a → own = true → a < h.nextAddr
  cell : ∀ a : Addr, v = .ptr a → ∀ c : HeapObj, h.lookup? a = some c → c.tag = tag ∧
    ∀ (i : Nat) (y : VarId), objs[i]? = some y → ∃ u, e.lookup? y = some u ∧ c.objs[i]? = some u

def True' (e : VarEnv) (h : Heap) (f : Fact) : Prop :=
  ∃ v, e.lookup? f.name = some v ∧ IsObj e h f.own f.tag f.objs v

def Holds (K : Known) (e : VarEnv) (h : Heap) : Prop := ∀ f ∈ K, True' e h f

theorem IsObj.env {own : Bool} {tag : Nat} {objs : List VarId} (t : IsObj e h own tag objs v)
    (same : ∀ y ∈ objs, o.lookup? y = e.lookup? y) : IsObj o h own tag objs v :=
  ⟨t.imm, t.below, fun a ha c hc => ⟨(t.cell a ha c hc).1, fun i y hy => by
    rw [same y (List.mem_of_getElem? hy)]; exact (t.cell a ha c hc).2 i y hy⟩⟩

theorem Holds.erase (t : Holds K e h) (same : ∀ y, y ≠ d → o.lookup? y = e.lookup? y) :
    Holds (K.erase d) o h := by
  intro f hf
  obtain ⟨hf, hn⟩ := List.mem_filter.mp hf
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
  obtain ⟨v, hv, w⟩ := t f hf
  exact ⟨v, (same _ hn.1).trans hv, w.env fun y hy => same y fun e => hn.2 (e ▸ hy)⟩

theorem Holds.add (t : Holds K e h) (same : ∀ y, y ≠ f.name → o.lookup? y = e.lookup? y)
    (hv : o.lookup? f.name = some v) (w : IsObj e h f.own f.tag f.objs v) : Holds (K.add f) o h := by
  have old : Holds ((K.erase f.name).take reach) o h := fun g hg => t.erase same g (List.mem_of_mem_take hg)
  unfold Known.add
  dsimp only
  split
  · exact old
  · rename_i no
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨v, hv, w.env fun y hy => same y fun e => no (by simpa using e ▸ hy)⟩
    · exact old g hg

theorem bind_same (e : VarEnv) (d : VarId) (v : Val) : ∀ y, y ≠ d → (e.bind d v).lookup? y = e.lookup? y :=
  fun y hy => by simp [lookup_bind, hy]

theorem bind_self (e : VarEnv) (d : VarId) (v : Val) : (e.bind d v).lookup? d = some v := by simp [lookup_bind]

theorem get_true (t : Holds K e h) (hg : K.get? x = some f) : f.name = x ∧ True' e h f :=
  ⟨by simpa using List.find?_some hg, t f (List.mem_of_find?_eq_some hg)⟩

theorem Holds.bind {op : PrimOp} {args : List VarId} {vals : List Val} (t : Holds K e h)
    (ha : args.mapM e.lookup? = some vals) (hv : evalPrimOp op vals h = some v) :
    Holds (K.bind d op args) (e.bind d v) h := by
  unfold Known.bind
  dsimp only
  split
  · rename_i g hg
    obtain ⟨y, hy, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨hn, u, hu, w⟩ := get_true t hg
    rw [hn] at hu
    suffices u = v by subst this; exact t.add (bind_same e d u) (bind_self e d u) w
    split at hy
    · cases hy
      simp only [List.mapM_cons, List.mapM_nil, hu, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at ha
      subst ha
      simp only [evalPrimOp] at hv
      split at hv <;> simp_all
    · rename_i i z
      obtain ⟨g', hg', hi⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨hn', u', hu', w'⟩ := get_true t hg'
      rw [hn'] at hu'
      simp only [List.mapM_cons, List.mapM_nil, hu', Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at ha
      subst ha
      cases u' <;> simp only [evalPrimOp] at hv <;> try contradiction
      obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨u2, h1, h2⟩ := (w'.cell _ rfl c hc).2 i y hi
      rw [hu] at h1; cases h1
      rw [hv] at h2; exact (Option.some.inj h2).symm
    · cases hy
  · exact t.erase (bind_same e d v)

/-! ### Steps that change the heap -/

/-- The cells that are left keep tag and fields. -/
def Kept (h h' : Heap) : Prop := h'.nextAddr = h.nextAddr ∧ CellSub h h'

theorem kept_dec {n : Nat} (e : heapRcDec h v n = some h') : Kept h h' :=
  ⟨(UnboxSim.fewer_dec e).1, heapRcDec_cellSub e⟩

theorem kept_inc {n : Nat} (e : heapRcInc h v n = some h') : Kept h h' := by
  refine ⟨(UnboxSim.fewer_inc e).1, ?_⟩
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact cellSub_refl h
  · split at e
    · cases e; exact cellSub_refl h
    · cases e; exact cellSub_refl h
    · cases e; exact cellSub_refl h
    · split at e
      · cases e
      · rename_i ho; cases e; exact cellSub_write ho _

theorem Holds.kept (t : Holds K e h) (k : Kept h h') : Holds K e h' := by
  intro f hf
  obtain ⟨v, hv, w⟩ := t f hf
  refine ⟨v, hv, w.imm, fun a ha ho => k.1 ▸ w.below a ha ho, fun a ha c hc => ?_⟩
  obtain ⟨c0, h0, e1, e2, _⟩ := k.2 a c hc
  rw [e1, e2]; exact w.cell a ha c0 h0

theorem getElem_mapM {g : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val} {i : Nat} {y : VarId},
    xs.mapM g = some vs → xs[i]? = some y → ∃ u, g y = some u ∧ vs[i]? = some u
  | [], _, _, _, _, hi => by simp at hi
  | z :: xs, _, i, y, hm, hi => by
    obtain ⟨u, vs, h1, h2, rfl⟩ := mapM_cons_some hm
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨u, h1, rfl⟩
    | succ i => simpa using getElem_mapM h2 (by simpa using hi)

theorem Holds.alloc {tag : Nat} {objs : List VarId} {vals : List Val} {scs : List (ScalarTy × BitVec 64)}
    (t : Holds K e h) (ha : objs.mapM e.lookup? = some vals) (hh : heapAlloc h tag vals scs = some (v, h')) :
    Holds (Known.add (K.filter (·.own)) ⟨d, true, tag, objs.take reach⟩) (e.bind d v) h' := by
  obtain ⟨rfl, cell, -⟩ := UnboxSim.heapAlloc_cell hh
  have next : h'.nextAddr = h.nextAddr + 1 ∧ ∀ a, a < h.nextAddr → h'.lookup? a = h.lookup? a := by
    unfold heapAlloc at hh
    split at hh
    · cases hh
    · simp only [Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨-, rfl⟩ := hh
      exact ⟨rfl, fun a lt => lookup_writeCell_ne _ _ (Nat.ne_of_gt lt)⟩
  have old : Holds (K.filter (·.own)) e h' := by
    intro f hf
    obtain ⟨hf, own⟩ := List.mem_filter.mp hf
    obtain ⟨u, hu, w⟩ := t f hf
    refine ⟨u, hu, w.imm, fun a ha ho => ?_, fun a ha c hc => ?_⟩
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (w.below a ha ho)) next.1.symm
    · rw [next.2 a (w.below a ha own)] at hc; exact w.cell a ha c hc
  refine old.add (bind_same e d _) (bind_self e d _) ⟨(fun _ h => by cases h), ?_, ?_⟩
  · intro a ha _; cases ha; exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) next.1.symm
  · intro a ha c hc
    cases ha; rw [cell] at hc; cases hc
    refine ⟨rfl, fun i y hy => getElem_mapM ha ?_⟩
    rw [List.getElem?_take] at hy
    split at hy
    · exact hy
    · cases hy

/-! ### The ways of the joins around the code -/

/-- `w` describes the join that a jump finds, and its exits mean the same at the jump. -/
def WayOk (ks : JPEnv) (w : Way) : Prop :=
  ∃ ps cap ck b, ks.find? (·.id == w.join) = some (.mk w.join ps cap ck b) ∧ wayOf w.join ps b = some w ∧
    ∀ x ∈ w.exits, ks.find? (·.id == x.2.1) = ck.find? (·.id == x.2.1)

def WaysOk (W : Ways) (ks : JPEnv) : Prop := ∀ w ∈ W, WayOk ks w

theorem find_push {r : JPEntry} {i : JoinPointId} (ne : i ≠ r.id) :
    (r :: ks.filter (·.id != r.id)).find? (·.id == i) = ks.find? (·.id == i) := by
  have : (r.id == i) = false := by simpa using fun h => ne h.symm
  rw [List.find?_cons, this]
  simp only
  induction ks with
  | nil => rfl
  | cons s ks ih =>
    simp only [List.filter_cons]
    by_cases hs : s.id = r.id
    · have : (s.id == i) = false := by simpa [hs] using fun h => ne h.symm
      simp only [bne_iff_ne, ne_eq, hs, not_true_eq_false, ↓reduceIte, List.find?_cons, ih]
      rw [← hs, this]
    · simp only [bne_iff_ne, ne_eq, hs, not_false_eq_true, ↓reduceIte, List.find?_cons, ih]

theorem find_self {ps : List Param} {b : Code} {rest : JPEnv} :
    (JPEntry.mk j ps e ks b :: rest).find? (·.id == j) = some (.mk j ps e ks b) := by
  simp [JPEntry.id]

theorem exitOf_eq {t : Nat} {b : Code} {z : Nat × JoinPointId × List VarId} (h : exitOf j t b = some z) :
    b = .jmp z.2.1 z.2.2 ∧ z.1 = t ∧ z.2.1 ≠ j := by
  unfold exitOf at h
  split at h
  · split at h
    · cases h; rename_i ne; exact ⟨rfl, rfl, by simpa using ne⟩
    · cases h
  · cases h

theorem exitsOf_ne : ∀ {k : Nat} {as : List (Alt Code)}, ∀ z ∈ exitsOf j k as, z.2.1 ≠ j := by
  intro k as
  induction k, as using exitsOf.induct (j := j) with
  | case1 w t b as z hz ih =>
    intro y hy
    rw [exitsOf, hz] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (exitOf_eq hz).2.2
    · exact ih y hy
  | case2 w t b as hz => intro y hy; rw [exitsOf, hz] at hy; cases hy
  | case3 k as no => intro y hy; rw [exitsOf] at hy; cases hy; exact no

theorem wayOf_spec {ps : List Param} {b : Code} {w : Way} (hw : wayOf j ps b = some w) :
    w.join = j ∧ w.params = ids ps ∧ (ids ps).Nodup ∧ (∀ z ∈ w.exits, z.2.1 ≠ j) ∧
      ((∃ x as df, b = .cases x as df ∧ x ∈ ids ps ∧ w.test = some x ∧ w.exits = exitsOf j reach as) ∨
        (∃ t i args, b = .jmp i args ∧ w.test = none ∧ w.exits = [(t, i, args)])) := by
  unfold wayOf at hw
  dsimp only at hw
  split at hw
  · cases hw
  rename_i ok
  have nd : (ids ps).Nodup := by simp at ok; exact ok.2
  split at hw
  · split at hw
    · cases hw; rename_i x as df hx
      exact ⟨rfl, rfl, nd, exitsOf_ne, .inl ⟨x, as, df, rfl, by simpa using hx, rfl, rfl⟩⟩
    · cases hw
  · rename_i i args
    obtain ⟨z, hz, hw⟩ := Option.map_eq_some_iff.mp hw
    cases hw
    obtain ⟨h1, h2, h3⟩ := exitOf_eq hz
    obtain ⟨t, i', xs⟩ := z
    cases h1
    exact ⟨rfl, rfl, nd, by simpa using h3, .inr ⟨t, _, _, rfl, rfl, rfl⟩⟩
  · cases hw

theorem WaysOk.keep {r : JPEntry} (t : WaysOk W ks) : WaysOk (W.enter r.id none) (r :: ks.filter (·.id != r.id)) := by
  intro w hw
  obtain ⟨hw, ok⟩ := List.mem_filter.mp hw
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ok
  obtain ⟨ps, cap, ck, b, h1, h2, h3⟩ := t w hw
  exact ⟨ps, cap, ck, b, (find_push ok.1).trans h1, h2, fun x hx => (find_push (ok.2 x hx)).trans (h3 x hx)⟩

theorem WaysOk.enter {ps : List Param} {b : Code} (t : WaysOk W ks) :
    WaysOk (W.enter j (wayOf j ps b)) (.mk j ps e ks b :: ks.filter (·.id != j)) := by
  have old : WaysOk (W.enter j none) _ := t.keep (r := .mk j ps e ks b)
  cases hw : wayOf j ps b with
  | none => exact old
  | some w =>
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨rfl, _, _, ne, _⟩ := wayOf_spec hw
      exact ⟨ps, e, ks, b, find_self, hw, fun x hx => find_push (r := .mk _ ps e ks b) (ne x hx)⟩
    · exact old w' (List.mem_of_mem_take hw')

/-! ### One jump further -/

theorem value_spec : ∀ {ps : List Param} {args : List VarId} {vs : List Val} {cap a : VarEnv} {y : VarId},
    (ids ps).Nodup → args.mapM e.lookup? = some vs → bindParamList ps vs cap = some a →
    value (ids ps) args x = some y → a.lookup? x = e.lookup? y
  | [], _, _, _, _, _, _, _, _, hy => by simp [value, ids] at hy
  | p :: ps, [], _, _, _, _, _, _, _, hy => by simp [value, ids] at hy
  | p :: ps, z :: args, _, cap, a, y, nd, hv, hb, hy => by
    obtain ⟨u, vs, h1, h2, rfl⟩ := mapM_cons_some hv
    simp only [ids, List.map_cons, List.nodup_cons] at nd
    simp only [value, ids, List.map_cons, List.zip_cons_cons, List.lookup_cons] at hy
    by_cases hp : x = p.id
    · subst hp
      simp only [beq_self_eq_true, Option.some.injEq] at hy; subst hy
      rw [bindParams_other (ps := ps) hb nd.1, h1]; simp [lookup_bind]
    · have : (x == p.id) = false := by simpa using hp
      rw [this] at hy
      exact value_spec (ps := ps) nd.2 h2 hb hy

theorem values_spec {ps : List Param} {args : List VarId} {vs : List Val} {cap a : VarEnv}
    (nd : (ids ps).Nodup) (hv : args.mapM e.lookup? = some vs) (hb : bindParamList ps vs cap = some a) :
    ∀ {xs ys : List VarId}, xs.mapM (value (ids ps) args) = some ys → ys.mapM e.lookup? = xs.mapM a.lookup?
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [List.mapM_cons, ← value_spec nd hv hb h1, values_spec nd hv hb h2]

theorem exit_match {own : Bool} {tag : Nat} {objs : List VarId} (t : IsObj o h own tag objs v)
    {df : Option Code} {e' : VarEnv} {b : Code} : ∀ {k : Nat} {as : List (Alt Code)} {z},
    (exitsOf j k as).find? (·.1 == tag) = some z → matchCases v h e as df = some (e', b) →
    e' = e ∧ b = .jmp z.2.1 z.2.2 := by
  intro k as
  induction k, as using exitsOf.induct (j := j) with
  | case1 w s c as y hy ih =>
    intro z hz hm
    obtain ⟨rfl, rfl, _⟩ := exitOf_eq hy
    rw [exitsOf, hy] at hz
    simp only [List.find?_cons] at hz
    cases v with
    | imm u =>
      have := t.imm u rfl; subst this
      simp only [matchCases, List.isEmpty_nil, Bool.and_true] at hm
      by_cases eq : y.1 = u
      · simp only [eq, beq_self_eq_true, Option.some.injEq] at hz; subst hz
        simp only [eq, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨hm.1.symm, hm.2.symm⟩
      · have h1 : (y.1 == u) = false := by simpa using eq
        have h2 : (u == y.1) = false := by simpa using Ne.symm eq
        rw [h1] at hz; rw [h2] at hm
        exact ih hz hm
    | ptr p =>
      simp only [matchCases, List.isEmpty_nil, Bool.and_true] at hm
      split at hm
      · cases hm
      rename_i c' hc
      have := (t.cell p rfl _ hc).1
      by_cases eq : y.1 = tag
      · simp only [eq, beq_self_eq_true, Option.some.injEq] at hz; subst hz
        simp only [this, eq, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨hm.1.symm, hm.2.symm⟩
      · have h1 : (y.1 == tag) = false := by simpa using eq
        have h2 : (c'.tag == y.1) = false := by simpa [this] using Ne.symm eq
        rw [h1] at hz; rw [h2] at hm
        exact ih hz hm
    | word _ _ => simp only [matchCases] at hm; cases hm
    | unit => simp only [matchCases] at hm; cases hm
  | case2 w s c as hy => intro z hz; rw [exitsOf, hy] at hz; cases hz
  | case3 k as no => intro z hz; rw [exitsOf] at hz; cases hz; exact no

theorem next_run {args : List VarId} {i : JoinPointId} {xs : List VarId} (t : Holds K e h) (w : WaysOk W ks)
    (hn : next? K W j args = some (i, xs)) (he : OmniEval prog e ks h (.jmp j args) Q) :
    OmniEval prog e ks h (.jmp i xs) Q := by
  unfold next? at hn
  simp only [Option.bind_eq_bind, Option.pure_def] at hn
  obtain ⟨w', hw, hn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨_, _, hn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨⟨s, i', ys⟩, hz, hn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨zs, hy, hn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨rfl, rfl⟩ : i' = i ∧ zs = xs := by simpa using hn
  have jo : w'.join = j := by simpa using List.find?_some hw
  subst jo
  obtain ⟨ps, cap, ck, b, h1, h2, h3⟩ := w w' (List.mem_of_find?_eq_some hw)
  obtain ⟨_, hp, nd, ne, shape⟩ := wayOf_spec h2
  rw [hp] at hy
  cases he with
  | jmp ha hj hb he =>
    rw [h1] at hj; cases hj
    have go : ∀ {u a}, args.mapM e.lookup? = some u → bindParamList ps u cap = some a → (s, i', ys) ∈ w'.exits →
        OmniEval prog a (.mk w'.join ps cap ck b :: ck.filter (·.id != w'.join)) h (.jmp i' ys) Q →
        OmniEval prog e ks h (.jmp i' zs) Q := by
      intro u a ha hb mem run
      cases run with
      | jmp ha' hj' hb' run =>
        have hj' := (find_push (r := .mk w'.join ps cap ck b) (ne _ mem)).symm.trans hj'
        rw [← h3 _ mem] at hj'
        exact .jmp ((values_spec nd ha hb hy).trans ha') hj' hb' run
    rcases shape with ⟨x, as, df, rfl, hx, ht, hs⟩ | ⟨s', i2, args', rfl, ht, hs⟩
    · simp only [Way.exit?, ht] at hz
      obtain ⟨y, hv, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨f, hf, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨hn, u, hu, fact⟩ := get_true t hf
      have mem := List.mem_of_find?_eq_some hz
      cases he with
      | cases hx' hm run =>
        rw [hp] at hv
        rw [value_spec nd ha hb hv, ← hn, hu] at hx'; cases hx'
        rw [hs] at hz
        obtain ⟨rfl, rfl⟩ := exit_match fact hz hm
        exact go ha hb mem run
    · simp only [Way.exit?, ht, hs, List.head?_cons, Option.some.injEq] at hz; cases hz
      exact go ha hb (by rw [hs]; exact List.mem_cons_self) he

theorem follow_run (t : Holds K e h) (w : WaysOk W ks) : ∀ (n : Nat) {j : JoinPointId} {args : List VarId},
    OmniEval prog e ks h (.jmp j args) Q → OmniEval prog e ks h (follow K W n j args) Q
  | 0, _, _, he => he
  | n+1, j, args, he => by
    rw [follow]
    split
    · rename_i hn; exact follow_run t w n (next_run t w hn he)
    · exact he

/-! ### Runs of the threaded code -/

mutual
def Entry (n : Nat) : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' e' ks b' => i = i' ∧ ps = ps' ∧ e = e' ∧ Stack n js ks ∧
    ∃ W, WaysOk W ks ∧ b' = thread n [] (W.enter i none) b
def Stack (n : Nat) : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry n r s ∧ Stack n rs ss
  | _, _ => False
end

private theorem sameId {r r' : JPEntry} (w : Entry n r r') : r.id = r'.id := by
  cases r; cases r'; simp only [Entry] at w; exact w.1

private theorem filterStack (j : JoinPointId) : ∀ {js ks : JPEnv}, Stack n js ks →
    Stack n (js.filter (·.id != j)) (ks.filter (·.id != j))
  | [], [], _ => trivial
  | r :: rs, r' :: rs', w => by
    simp only [Stack] at w
    simp only [List.filter_cons, sameId w.1]
    split
    · exact ⟨w.1, filterStack j w.2⟩
    · exact filterStack j w.2
  | [], _ :: _, w | _ :: _, [], w => by simp only [Stack] at w

private theorem findStack (j : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack n js ks →
    js.find? (·.id == j) = some r → ∃ r', ks.find? (·.id == j) = some r' ∧ Entry n r r'
  | [], _, _, _, h => by cases h
  | r :: rs, r' :: rs', _, w, h => by
    simp only [Stack] at w
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId w.1]
    split at h
    · cases h; exact ⟨_, rfl, w.1⟩
    · exact findStack j w.2 h
  | _ :: _, [], _, w, _ => by simp only [Stack] at w

theorem holds_nil : Holds [] e h := fun _ hf => by cases hf

theorem branch_thread {x : VarId} {e' : VarEnv} {b : Code} {df : Option Code}
    (t : Holds K e h) : ∀ {as : List (Alt Code)}, e.lookup? x = some v → matchCases v h e as df = some (e', b) →
    ∃ K', Holds K' e' h ∧
      matchCases v h e (threadAlts n K W x as) (threadOpt n K W df) = some (e', thread n K' W b)
  | [], _, hm => by cases df <;> cases hm; exact ⟨K, t, rfl⟩
  | .litAlt l body :: as, hx, hm => by
    simp only [matchCases] at hm
    simp only [threadAlts, matchCases]
    split at hm
    · rename_i hit; cases hm; exact ⟨K, t, by rw [ite_eq_left hit]⟩
    · rename_i miss; rw [ite_eq_right miss]; exact branch_thread t hx hm
  | .ctorAlt s os ss body :: as, hx, hm => by
    have ih := fun hm => branch_thread (df := df) (as := as) (e' := e') (b := b) t hx hm
    by_cases nil : os = [] ∧ ss = []
    · obtain ⟨rfl, rfl⟩ := nil
      have here : (∀ w, v = .imm w → w = s) → (∀ a, v = .ptr a → ∀ c, h.lookup? a = some c → c.tag = s) →
          Holds (if (K.get? x).isSome then K else K.add ⟨x, false, s, []⟩) e h := by
        intro h1 h2
        split
        · exact t
        · exact t.add (fun _ _ => rfl) hx ⟨h1, (fun _ _ h => by cases h), fun a ha c hc => ⟨h2 a ha c hc, by simp⟩⟩
      cases v with
      | imm u =>
        simp only [matchCases] at hm
        simp only [threadAlts, matchCases]
        split at hm
        · rename_i hit; cases hm
          have hit' : u = s := by simpa using hit
          exact ⟨_, here (fun w h => by cases h; exact hit') (fun _ h => by cases h), by rw [ite_eq_left hit]⟩
        · rename_i miss; rw [ite_eq_right miss]; exact ih hm
      | ptr p =>
        simp only [matchCases] at hm
        simp only [threadAlts, matchCases]
        split at hm <;> try contradiction
        rename_i c hc
        split at hm
        · rename_i hit
          simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hm ⊢
          cases hm
          have hit' : c.tag = s := by simpa using hit
          exact ⟨_, here (fun _ h => by cases h)
            (fun a h c' hc' => by cases h; rw [hc] at hc'; cases hc'; exact hit'), by rw [ite_eq_left hit]⟩
        · rename_i miss; rw [ite_eq_right miss]; exact ih hm
      | word _ _ => simp only [matchCases] at hm; contradiction
      | unit => simp only [matchCases] at hm; contradiction
    · have eq : threadAlts n K W x (.ctorAlt s os ss body :: as) =
          .ctorAlt s os ss (thread n [] W body) :: threadAlts n K W x as := by
        rw [threadAlts]; intro h1 h2; exact nil ⟨h1, h2⟩
      rw [eq]
      cases v with
      | imm u =>
        simp only [matchCases] at hm ⊢
        split at hm
        · rename_i hit; cases hm; exact ⟨[], holds_nil, by rw [ite_eq_left hit]⟩
        · rename_i miss; rw [ite_eq_right miss]; exact ih hm
      | ptr p =>
        simp only [matchCases] at hm ⊢
        split at hm <;> try contradiction
        split at hm
        · rename_i hit
          simp only [hit, ↓reduceIte]
          split at hm
          · rename_i nil; rw [ite_eq_left nil]; cases hm; exact ⟨[], holds_nil, rfl⟩
          · rename_i nil; rw [ite_eq_right nil]
            split at hm <;> try contradiction
            rename_i len; rw [ite_eq_left len]; cases hm; exact ⟨[], holds_nil, rfl⟩
        · rename_i miss; rw [ite_eq_right miss]; exact ih hm
      | word _ _ => simp only [matchCases] at hm; contradiction
      | unit => simp only [matchCases] at hm; contradiction

/-- `threadDecl` in a whole module. -/
def threadModule (m : Module) : Module := { m with decls := m.decls.map ScalarJoinArgs.threadDecl }

theorem find_map {g : Decl → Decl} (same : ∀ d, (g d).name = d.name) (fn : String) :
    (m.decls.map g).find? (·.name == fn) = (m.decls.find? (·.name == fn)).map g := by
  simp only [List.find?_map, Function.comp_def, same]

theorem thread_sim {c : Code} (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ n K W ks, Stack n js ks → Holds K e h → WaysOk W ks →
      OmniEval (progOf ext (threadModule m)) e ks h (thread n K W c) Q := by
  have look : ∀ {fn r}, m.decls.find? (·.name == fn) = r →
      (threadModule m).decls.find? (·.name == fn) = r.map ScalarJoinArgs.threadDecl :=
    fun hd => (find_map (g := ScalarJoinArgs.threadDecl) (fun _ => rfl) _).trans (congrArg _ hd)
  induction he <;> intro n K W ks s t w <;> rw [thread]
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih _ _ _ _ s (t.erase (bind_same _ _ _)) w)
  case letOp ha hv _ ih => exact .letOp ha hv (ih _ _ _ _ s (t.bind ha hv) w)
  case alloc ha hs hh _ ih => exact .alloc ha hs hh (ih _ _ _ _ s (t.alloc ha hh) w)
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih _ _ _ _ s holds_nil w)
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih _ _ _ _ s (t.kept (kept_inc hh)) w)
  case rcDec hx hh _ ih => exact .rcDec hx hh (ih _ _ _ _ s (t.kept (kept_dec hh)) w)
  case callInternal ha hd hp _ _ ib ik =>
    exact .callInternal ha (look hd) hp (ib _ [] [] [] (by simp only [Stack]) holds_nil (fun _ h => by cases h))
      fun v h q => ik v h q _ _ _ _ s holds_nil w
  case callExtern ha hd hx _ ik =>
    exact .callExtern ha (look hd) hx fun v h q => ik v h q _ _ _ _ s holds_nil w
  case cases hx hm _ ih =>
    obtain ⟨K', t', hm'⟩ := branch_thread (n := n) (W := W) t hx hm
    exact .cases hx hm' (ih _ _ _ _ s t' w)
  case guardTrue hg _ ih => exact .guardTrue hg (ih _ _ _ _ s t w)
  case guardFalse hg _ ih => exact .guardFalse hg (ih _ _ _ _ s t w)
  case jp ih =>
    refine .jp (ih _ _ _ _ ⟨?_, filterStack _ s⟩ t w.enter)
    rw [Entry]
    exact ⟨rfl, rfl, rfl, s, W, w, rfl⟩
  case jmp ha hj hp _ ih =>
    refine follow_run t w n ?_
    obtain ⟨⟨i', ps', cap', ck, b'⟩, hf, en⟩ := findStack _ s hj
    have entry := en
    simp only [Entry] at en
    obtain ⟨rfl, rfl, rfl, sc, W', w', rfl⟩ := en
    exact .jmp ha hf hp (ih _ _ _ _ ⟨entry, filterStack _ sc⟩ holds_nil (w'.keep (r := .mk ..)))

theorem thread_refines (Adm : DeclAdmitted) (m : Module) : ModRefines ext Adm m (threadModule m) := by
  intro fn d hd
  refine ⟨ScalarJoinArgs.threadDecl d, by rw [threadModule, find_map (g := ScalarJoinArgs.threadDecl) (fun _ => rfl), hd]; rfl, rfl, ?_⟩
  intro roots env h Q _ _ he
  exact thread_sim he _ [] [] [] (by simp only [Stack]) holds_nil (fun _ h => by cases h)

mutual
theorem thread_idle : ∀ (c : Code) (K : Known) (W : Ways), thread 0 K W c = c
  | .letLit _ _ _ k, K, W | .letOp _ _ _ _ k, K, W | .alloc _ _ _ _ k, K, W | .reuse _ _ _ _ _ k, K, W
  | .rcInc _ _ k, K, W | .rcDec _ _ k, K, W | .call _ _ _ _ k, K, W => by simp only [thread, thread_idle k]
  | .cases _ as df, K, W => by simp only [thread, threadAlts_idle as, threadOpt_idle df]
  | .jp _ _ b k, K, W => by simp only [thread, thread_idle b, thread_idle k]
  | .guard _ f r, K, W => by simp only [thread, thread_idle f, thread_idle r]
  | .jmp .., _, _ => by simp only [thread, follow]
  | .ret _, _, _ | .unreachable, _, _ => by simp only [thread]
theorem threadAlts_idle : ∀ (as : List (Alt Code)) (K : Known) (W : Ways) (x : VarId), threadAlts 0 K W x as = as
  | [], _, _, _ => by simp only [threadAlts]
  | .litAlt _ b :: as, K, W, x => by simp only [threadAlts, thread_idle b, threadAlts_idle as]
  | .ctorAlt _ [] [] b :: as, K, W, x | .ctorAlt _ (_ :: _) _ b :: as, K, W, x
  | .ctorAlt _ [] (_ :: _) b :: as, K, W, x => by simp [threadAlts, thread_idle b, threadAlts_idle as]
theorem threadOpt_idle : ∀ (df : Option Code) (K : Known) (W : Ways), threadOpt 0 K W df = df
  | none, _, _ => by simp only [threadOpt]
  | some b, K, W => by simp only [threadOpt, thread_idle b]
end

/-! ### A join for each alternative

The relation speaks only of the joins that the code may use: ids below `N` that are not in `S`. -/

theorem altJoins_run {ps : List Param} {k : Code} : ∀ {as : List (Alt Code)} {j : JoinPointId} {ks : JPEnv},
    (∀ ks', (∀ i, i < j → ks'.find? (·.id == i) = ks.find? (·.id == i)) →
      (∀ (l t : Nat) (b : Code), as[l]? = some (.ctorAlt t [] [] b) → Direct b = false →
        ∃ kz, ks'.find? (·.id == j + l) = some (.mk (j + l) ps e kz b) ∧
          ∀ i, i < j → kz.find? (·.id == i) = ks.find? (·.id == i)) →
      OmniEval prog e ks' h k Q) →
    OmniEval prog e ks h (altJoins j ps k as) Q
  | [], j, ks, go => by
    rw [altJoins]; exact go ks (fun _ _ => rfl) (fun l t b hl => by simp at hl)
  | y :: as, j, ks, go => by
    have skip : (∀ t b, y = .ctorAlt t [] [] b → Direct b = true) →
        OmniEval prog e ks h (altJoins (j+1) ps k as) Q := by
      intro no
      refine altJoins_run fun ks' same mem => go ks' (fun i hi => same i (Nat.lt_succ_of_lt hi)) ?_
      intro l t b hl hd
      cases l with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hl; rw [no t b hl] at hd; cases hd
      | succ l =>
        obtain ⟨kz, h1, h2⟩ := mem l t b (by simpa using hl) hd
        rw [show j + 1 + l = j + (l + 1) from Nat.succ_add_eq_add_succ j l] at h1
        exact ⟨kz, h1, fun i hi => h2 i (Nat.lt_succ_of_lt hi)⟩
    unfold altJoins
    split
    · rename_i t b as' eq
      cases eq
      split
      · rename_i hd; exact skip fun t' b' h => by cases h; exact hd
      · rename_i hd
        refine .jp (altJoins_run fun ks' same mem => go ks' (fun i hi => ?_) ?_)
        · exact (same i (Nat.lt_succ_of_lt hi)).trans (find_push (r := .mk j ps e ks b) (Nat.ne_of_lt hi))
        · intro l t' b' hl hd'
          cases l with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hl; cases hl
            exact ⟨ks, (same j (Nat.lt_succ_self _)).trans find_self, fun _ _ => rfl⟩
          | succ l =>
            obtain ⟨kz, h1, h2⟩ := mem l t' b' (by simpa using hl) hd'
            rw [show j + 1 + l = j + (l + 1) from Nat.succ_add_eq_add_succ j l] at h1
            exact ⟨kz, h1, fun i hi => (h2 i (Nat.lt_succ_of_lt hi)).trans
              (find_push (r := .mk j ps e ks b) (Nat.ne_of_lt hi))⟩
    · rename_i no eq
      cases eq
      exact skip fun t b h => (no t b h).elim
    · rename_i eq; cases eq

/-- The same alternative is taken: its code, or a jump to its join. -/
theorem altJumps_match {args : List VarId} {df : Option Code} {e' : VarEnv} {c : Code} :
    ∀ {as : List (Alt Code)} {j : JoinPointId}, matchCases v h e as df = some (e', c) →
    matchCases v h e (altJumps j args as) df = some (e', c) ∨
      ∃ l t, as[l]? = some (.ctorAlt t [] [] c) ∧ Direct c = false ∧ e' = e ∧
        matchCases v h e (altJumps j args as) df = some (e, .jmp (j + l) args)
  | [], j, hm => .inl hm
  | y :: as, j, hm => by
    have next : matchCases v h e as df = some (e', c) →
        matchCases v h e (altJumps (j+1) args as) df = some (e', c) ∨
          ∃ l t, (y :: as)[l]? = some (.ctorAlt t [] [] c) ∧ Direct c = false ∧ e' = e ∧
            matchCases v h e (altJumps (j+1) args as) df = some (e, .jmp (j + l) args) := by
      intro hm
      rcases altJumps_match (j := j+1) hm with r | ⟨l, t, h1, h2, h3, h4⟩
      · exact .inl r
      · exact .inr ⟨l+1, t, by simpa using h1, h2, h3, by rw [h4, show j + 1 + l = j + (l + 1) from Nat.succ_add_eq_add_succ j l]⟩
    unfold altJumps
    split
    · rename_i t b as' eq
      cases eq
      have here : c = b → e' = e → (some (e, if Direct b then b else Code.jmp j args) = some (e', c)) ∨
          ∃ l s, (Alt.ctorAlt t [] [] b :: as)[l]? = some (.ctorAlt s [] [] c) ∧ Direct c = false ∧ e' = e ∧
            some (e, if Direct b then b else Code.jmp j args) = some (e, .jmp (j + l) args) := by
        rintro rfl rfl
        cases hd : Direct c with
        | true => exact .inl (by simp)
        | false => exact .inr ⟨0, t, rfl, rfl, rfl, by simp⟩
      cases v with
      | imm u =>
        simp only [matchCases, List.isEmpty_nil, Bool.and_true] at hm next ⊢
        split at hm
        · rename_i hit
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          simp only [hit, ↓reduceIte]; exact here hm.2.symm hm.1.symm
        · rename_i miss; simp only [miss, ↓reduceIte, Bool.false_eq_true]; exact next hm
      | ptr p =>
        simp only [matchCases, List.isEmpty_nil, Bool.and_true, ↓reduceIte] at hm next ⊢
        split at hm <;> try contradiction
        split at hm
        · rename_i hit
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          simp only [hit, ↓reduceIte]; exact here hm.2.symm hm.1.symm
        · rename_i miss; simp only [miss, ↓reduceIte, Bool.false_eq_true]; exact next hm
      | word _ _ => simp only [matchCases] at hm; contradiction
      | unit => simp only [matchCases] at hm; contradiction
    · rename_i z as' no eq
      cases eq
      cases y with
      | litAlt l b =>
        simp only [matchCases] at hm ⊢
        split at hm
        · rename_i hit; exact .inl (by rw [ite_eq_left hit]; exact hm)
        · rename_i miss; simp only [ite_eq_right miss]; exact next hm
      | ctorAlt t os ss b =>
        cases v with
        | imm u =>
          simp only [matchCases] at hm ⊢
          split at hm
          · rename_i hit; exact .inl (by rw [ite_eq_left hit]; exact hm)
          · rename_i miss; simp only [ite_eq_right miss]; exact next hm
        | ptr p =>
          simp only [matchCases] at hm ⊢
          cases hc : h.lookup? p with
          | none => rw [hc] at hm; cases hm
          | some o =>
            simp only [hc] at hm ⊢
            by_cases hit : (o.tag == t) = true
            · simp only [ite_eq_left hit] at hm ⊢; exact .inl hm
            · simp only [ite_eq_right hit] at hm ⊢; exact next hm
        | word _ _ => simp only [matchCases] at hm; contradiction
        | unit => simp only [matchCases] at hm; contradiction
    · rename_i eq; cases eq

/-- The code of a join after the pass: the same join, or one that jumps to the joins of its alternatives. -/
inductive Form (N : Nat) (ps : List Param) (e : VarEnv) (ks : JPEnv) : Code → Code → Prop
  | same {b} : Form N ps e ks b b
  | split {x as df m} : (ids ps).Nodup → N ≤ m →
      (∀ (l t : Nat) (b : Code), as[l]? = some (.ctorAlt t [] [] b) → Direct b = false →
        ∃ kz, ks.find? (·.id == m + l) = some (.mk (m + l) ps e kz b) ∧
          ∀ i, i < N → kz.find? (·.id == i) = ks.find? (·.id == i)) →
      Form N ps e ks (.cases x as df) (.cases x (altJumps m (ids ps) as) df)

inductive Join (sel : VarId → Bool) (N : Nat) : JPEntry → JPEntry → Prop
  | mk {i ps e js ks b b'} (S k : Nat) (f : JoinPointId → JPEntry) :
      (∀ i r, i < N → S.testBit i = false → js.find? (·.id == i) = some r → ks.find? (·.id == i) = some (f i)) →
      (∀ i r, i < N → S.testBit i = false → js.find? (·.id == i) = some r → Join sel N r (f i)) →
      inScope N (S ||| 1 <<< i) b = true → N ≤ k → Form N ps e ks (outline sel k b).1 b' →
      Join sel N (.mk i ps e js b) (.mk i ps e ks b')

def Joins (sel : VarId → Bool) (N S : Nat) (js ks : JPEnv) : Prop :=
  ∀ i r, i < N → S.testBit i = false → js.find? (·.id == i) = some r →
    ∃ r', ks.find? (·.id == i) = some r' ∧ Join sel N r r'

variable {sel : VarId → Bool} {N S : Nat}

theorem Joins.with (t : Joins sel N S js ks) {ks' : JPEnv} (same : ∀ i, i < N → ks'.find? (·.id == i) = ks.find? (·.id == i)) :
    Joins sel N S js ks' := fun i r hi hs hf => by rw [same i hi]; exact t i r hi hs hf

theorem Joins.entry {ps : List Param} {b b' : Code} {k : Nat} (t : Joins sel N S js ks)
    (sc : inScope N (S ||| 1 <<< j) b = true) (hk : N ≤ k) (w : Form N ps e ks (outline sel k b).1 b') :
    Join sel N (.mk j ps e js b) (.mk j ps e ks b') := by
  refine .mk S k (fun i => (ks.find? (·.id == i)).getD (.mk 0 [] [] [] .unreachable)) ?_ ?_ sc hk w
  · intro i r hi hs hf
    obtain ⟨r', h1, _⟩ := t i r hi hs hf
    rw [h1]; rfl
  · intro i r hi hs hf
    obtain ⟨r', h1, h2⟩ := t i r hi hs hf
    rw [h1]; exact h2

theorem testBit_or {i : Nat} : (S ||| 1 <<< j).testBit i = false ↔ S.testBit i = false ∧ i ≠ j := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact and_congr_right fun _ => ne_comm

/-- Inside the body of a join, which does not jump to itself. -/
theorem Joins.inside {r r' : JPEntry} (t : Joins sel N S js ks) (h1 : r.id = j) (h2 : r'.id = j ∨ N ≤ r'.id) :
    Joins sel N (S ||| 1 <<< j) (r :: js.filter (·.id != j)) (r' :: ks.filter (·.id != r'.id)) := by
  intro i q hi hs hf
  obtain ⟨free, ne⟩ := testBit_or.mp hs
  subst h1
  rw [find_push ne] at hf
  rw [find_push (by rcases h2 with h2 | h2; exact h2 ▸ ne; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hi h2))]
  exact t i q hi free hf

/-- After a join. -/
theorem Joins.after {r r' : JPEntry} (t : Joins sel N S js ks) (h1 : r.id = j) (h2 : r'.id = j)
    (w : Join sel N r r') : Joins sel N S (r :: js.filter (·.id != j)) (r' :: ks.filter (·.id != j)) := by
  intro i q hi hs hf
  by_cases ne : i = j
  · subst ne
    simp only [List.find?_cons, h1, beq_self_eq_true, Option.some.injEq] at hf; subst hf
    exact ⟨r', by simp [h2], w⟩
  · subst h1
    rw [find_push ne] at hf
    rw [← h2, find_push (by rw [h2]; exact ne)]
    exact t i q hi hs hf

theorem inScope_alts {n : Nat} {df : Option Code} {e' : VarEnv} {b : Code} :
    ∀ {as : List (Alt Code)}, matchCases v h e as df = some (e', b) →
      inScopeAlts n S as = true → inScopeOpt n S df = true → inScope n S b = true
  | [], hm, _, hd => by cases df <;> cases hm; exact hd
  | .litAlt l c :: as, hm, ha, hd => by
    simp only [inScopeAlts, Bool.and_eq_true] at ha
    simp only [matchCases] at hm
    split at hm
    · cases hm; exact ha.1
    · exact inScope_alts hm ha.2 hd
  | .ctorAlt t os ss c :: as, hm, ha, hd => by
    simp only [inScopeAlts, Bool.and_eq_true] at ha
    have ih := fun hm => inScope_alts (as := as) (df := df) (e' := e') (b := b) hm ha.2 hd
    cases v <;> simp only [matchCases] at hm <;> try contradiction
    · split at hm
      · cases hm; exact ha.1
      · exact ih hm
    · split at hm <;> try contradiction
      split at hm
      · split at hm
        · cases hm; exact ha.1
        · split at hm <;> try contradiction
          cases hm; exact ha.1
      · exact ih hm

mutual
theorem outline_mono : ∀ (c : Code) (n : Nat), n ≤ (outline sel n c).2
  | .letLit _ _ _ k, n | .letOp _ _ _ _ k, n | .alloc _ _ _ _ k, n | .reuse _ _ _ _ _ k, n
  | .rcInc _ _ k, n | .rcDec _ _ k, n | .call _ _ _ _ k, n => by simpa only [outline] using outline_mono k n
  | .cases _ as df, n => by
    simp only [outline]; exact Nat.le_trans (outlineAlts_mono as n) (outlineOpt_mono df _)
  | .jp _ _ b k, n => by
    have := Nat.le_trans (outline_mono b n) (outline_mono k _)
    simp only [outline]
    split
    · split
      · exact Nat.le_trans this (Nat.le_add_right _ _)
      · exact this
    · exact this
  | .guard _ f r, n => by simp only [outline]; exact Nat.le_trans (outline_mono f n) (outline_mono r _)
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [outline]; exact Nat.le_refl _
theorem outlineAlts_mono : ∀ (as : List (Alt Code)) (n : Nat), n ≤ (outlineAlts sel n as).2
  | [], _ => by simp only [outlineAlts]; exact Nat.le_refl _
  | .litAlt _ b :: as, n | .ctorAlt _ _ _ b :: as, n => by
    simp only [outlineAlts]; exact Nat.le_trans (outline_mono b n) (outlineAlts_mono as _)
theorem outlineOpt_mono : ∀ (df : Option Code) (n : Nat), n ≤ (outlineOpt sel n df).2
  | none, _ => by simp only [outlineOpt]; exact Nat.le_refl _
  | some b, n => by simp only [outlineOpt]; exact outline_mono b n
end

theorem branch_outline {e' : VarEnv} {b : Code} {df : Option Code} : ∀ {as : List (Alt Code)} {n k : Nat},
    N ≤ n → N ≤ k → matchCases v h e as df = some (e', b) →
    ∃ i, N ≤ i ∧ matchCases v h e (outlineAlts sel n as).1 (outlineOpt sel k df).1 = some (e', (outline sel i b).1)
  | [], n, k, _, hk, hm => by
    cases df <;> cases hm
    exact ⟨k, hk, by simp only [outlineAlts, outlineOpt, matchCases, Option.map_some]⟩
  | .litAlt l c :: as, n, k, hn, hk, hm => by
    simp only [matchCases] at hm
    simp only [outlineAlts, matchCases]
    split at hm
    · rename_i hit; cases hm; exact ⟨n, hn, by rw [ite_eq_left hit]⟩
    · rename_i miss; rw [ite_eq_right miss]
      exact branch_outline (Nat.le_trans hn (outline_mono c n)) hk hm
  | .ctorAlt t os ss c :: as, n, k, hn, hk, hm => by
    have ih := fun hm => branch_outline (df := df) (as := as) (e' := e') (b := b)
      (Nat.le_trans hn (outline_mono (sel := sel) c n)) hk hm
    cases v with
    | imm u =>
      simp only [matchCases] at hm
      simp only [outlineAlts, matchCases]
      split at hm
      · rename_i hit; cases hm; exact ⟨n, hn, by rw [ite_eq_left hit]⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hm
    | ptr p =>
      simp only [matchCases] at hm
      simp only [outlineAlts, matchCases]
      split at hm <;> try contradiction
      split at hm
      · rename_i hit
        simp only [hit, ↓reduceIte]
        split at hm
        · rename_i nil; rw [ite_eq_left nil]; cases hm; exact ⟨n, hn, rfl⟩
        · rename_i nil; rw [ite_eq_right nil]
          split at hm <;> try contradiction
          rename_i len; rw [ite_eq_left len]; cases hm; exact ⟨n, hn, rfl⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hm
    | word _ _ => simp only [matchCases] at hm; contradiction
    | unit => simp only [matchCases] at hm; contradiction

theorem splits_nodup {ps : List Param} {x : VarId} {as : List (Alt Code)} (h : splits sel ps x as = true) :
    (ids ps).Nodup := by
  simp only [splits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

/-- A jump with the parameters as arguments, from the body of the join. -/
theorem self_jump {ps : List Param} {vals : List Val} {cap : VarEnv} {i : JoinPointId} {b : Code} {kz : JPEnv}
    (hb : bindParamList ps vals cap = some a) (nd : (ids ps).Nodup)
    (hf : ks.find? (·.id == i) = some (.mk i ps cap kz b))
    (run : OmniEval prog a (.mk i ps cap kz b :: kz.filter (·.id != i)) h b Q) :
    OmniEval prog a ks h (.jmp i (ids ps)) Q := by
  have all : ∀ {ps : List Param} {vals : List Val} {e a : VarEnv}, (ids ps).Nodup → bindParamList ps vals e = some a →
      (ids ps).mapM a.lookup? = some vals := by
    intro ps
    induction ps with
    | nil => intro vals e a _ hb; cases vals <;> cases hb; rfl
    | cons p ps ih =>
      intro vals e a nd hb
      cases vals with
      | nil => cases hb
      | cons v vs =>
        simp only [ids, List.map_cons, List.nodup_cons] at nd
        have h1 : a.lookup? p.id = some v := by
          rw [bindParams_other (ps := ps) hb nd.1]; simp [lookup_bind]
        have h2 := ih nd.2 hb
        simp only [ids] at h2
        simp [ids, List.mapM_cons, h1, h2]
  exact .jmp (all nd hb) hf hb run

/-- The outlined declarations; one that `inScope` refuses keeps its code. -/
def outlineModule (m : Module) : Module := { m with decls := m.decls.map ScalarJoinArgs.outlineDecl }

theorem outlineDecl_name (d : Decl) : (ScalarJoinArgs.outlineDecl d).name = d.name := by
  unfold ScalarJoinArgs.outlineDecl; dsimp only; split; rfl; split <;> rfl
theorem outlineDecl_params (d : Decl) : (ScalarJoinArgs.outlineDecl d).params = d.params := by
  unfold ScalarJoinArgs.outlineDecl; dsimp only; split; rfl; split <;> rfl

theorem outline_body {d : Decl} {c : ProgEnv} (run : OmniEval c e [] h d.body Q ∧
    ∀ sel N S n ks, Joins sel N S [] ks → inScope N S d.body = true → N ≤ n →
      OmniEval c e ks h (outline sel n d.body).1 Q) :
    OmniEval c e [] h (ScalarJoinArgs.outlineDecl d).body Q := by
  unfold ScalarJoinArgs.outlineDecl
  dsimp only
  split
  · exact run.1
  · rename_i ok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ok
    split
    · exact run.1
    exact run.2 _ _ 0 _ [] (fun _ _ _ _ h => by cases h) ok.2 (Nat.le_refl _)

theorem outline_sim {c : Code} (he : OmniEval (progOf ext m) e js h c Q) :
    OmniEval (progOf ext (outlineModule m)) e js h c Q ∧
    ∀ sel N S n ks, Joins sel N S js ks → inScope N S c = true → N ≤ n →
      OmniEval (progOf ext (outlineModule m)) e ks h (outline sel n c).1 Q := by
  have look : ∀ {fn r}, m.decls.find? (·.name == fn) = r →
      (outlineModule m).decls.find? (·.name == fn) = r.map ScalarJoinArgs.outlineDecl :=
    fun hd => (find_map outlineDecl_name _).trans (congrArg _ hd)
  induction he
  case ret hx hw hq => exact ⟨.ret hx hw hq, fun _ _ _ _ _ _ _ _ => by rw [outline]; exact .ret hx hw hq⟩
  case letLit ih =>
    exact ⟨.letLit ih.1, fun _ _ _ _ _ s c k => by rw [outline]; exact .letLit (ih.2 _ _ _ _ _ s c k)⟩
  case letOp ha hv _ ih =>
    exact ⟨.letOp ha hv ih.1, fun _ _ _ _ _ s c k => by rw [outline]; exact .letOp ha hv (ih.2 _ _ _ _ _ s c k)⟩
  case alloc ha hs hh _ ih =>
    exact ⟨.alloc ha hs hh ih.1, fun _ _ _ _ _ s c k => by
      rw [outline]; exact .alloc ha hs hh (ih.2 _ _ _ _ _ s c k)⟩
  case reuse hx ha hs hh _ ih =>
    exact ⟨.reuse hx ha hs hh ih.1, fun _ _ _ _ _ s c k => by
      rw [outline]; exact .reuse hx ha hs hh (ih.2 _ _ _ _ _ s c k)⟩
  case rcInc hx hh _ ih =>
    exact ⟨.rcInc hx hh ih.1, fun _ _ _ _ _ s c k => by rw [outline]; exact .rcInc hx hh (ih.2 _ _ _ _ _ s c k)⟩
  case rcDec hx hh _ ih =>
    exact ⟨.rcDec hx hh ih.1, fun _ _ _ _ _ s c k => by rw [outline]; exact .rcDec hx hh (ih.2 _ _ _ _ _ s c k)⟩
  case callInternal d _ _ _ _ ha hd hp _ _ ib ik =>
    have hp' := (outlineDecl_params d).symm ▸ hp
    have body := outline_body ib
    exact ⟨.callInternal ha (look hd) hp' body fun v h q => (ik v h q).1, fun _ _ _ _ _ s c k => by
      rw [outline]; exact .callInternal ha (look hd) hp' body fun v h q => (ik v h q).2 _ _ _ _ _ s c k⟩
  case callExtern ha hd hx _ ik =>
    exact ⟨.callExtern ha (look hd) hx fun v h q => (ik v h q).1, fun _ _ _ _ _ s c k => by
      rw [outline]; exact .callExtern ha (look hd) hx fun v h q => (ik v h q).2 _ _ _ _ _ s c k⟩
  case cases hx hm _ ih =>
    refine ⟨.cases hx hm ih.1, fun sel N S n ks s c k => ?_⟩
    simp only [inScope, Bool.and_eq_true] at c
    rw [outline]
    obtain ⟨i, hi, hm'⟩ := branch_outline (sel := sel) k (Nat.le_trans k (outlineAlts_mono _ n)) hm
    exact .cases hx hm' (ih.2 _ _ _ _ _ s (inScope_alts hm c.1 c.2) hi)
  case guardTrue hg _ ih =>
    refine ⟨.guardTrue hg ih.1, fun _ _ _ _ _ s c k => ?_⟩
    simp only [inScope, Bool.and_eq_true] at c
    rw [outline]; exact .guardTrue hg (ih.2 _ _ _ _ _ s c.1 k)
  case guardFalse hg _ ih =>
    refine ⟨.guardFalse hg ih.1, fun _ _ _ _ _ s c k => ?_⟩
    simp only [inScope, Bool.and_eq_true] at c
    rw [outline]; exact .guardFalse hg (ih.2 _ _ _ _ _ s c.2 (Nat.le_trans k (outline_mono _ _)))
  case jp env jps _ i ps b k _ _ ih =>
    refine ⟨.jp ih.1, fun sel N S n ks s c le => ?_⟩
    simp only [inScope, Bool.and_eq_true, decide_eq_true_eq] at c
    have le' := Nat.le_trans le (outline_mono (sel := sel) b n)
    have plain : OmniEval (progOf ext (outlineModule m)) env ks _
        (.jp i ps (outline sel n b).1 (outline sel (outline sel n b).2 k).1) _ :=
      .jp (ih.2 _ _ _ _ _ (s.after rfl rfl (s.entry c.1.2 le .same)) c.2 le')
    rw [outline]
    dsimp only
    split
    · rename_i x as df hb
      split
      · rename_i ok
        have top := Nat.le_trans le' (outline_mono (sel := sel) k _)
        refine altJoins_run fun ks' same mem => .jp ?_
        have s' := s.with fun i hi => same i (Nat.lt_of_lt_of_le hi top)
        refine ih.2 _ _ _ _ _ (s'.after rfl rfl (s'.entry c.1.2 le ?_)) c.2 le'
        rw [hb]
        refine .split (splits_nodup ok) top fun l t b hl hd => ?_
        obtain ⟨kz, h1, h2⟩ := mem l t b hl hd
        exact ⟨kz, h1, fun i hi => (h2 i (Nat.lt_of_lt_of_le hi top)).trans
          (same i (Nat.lt_of_lt_of_le hi top)).symm⟩
      · exact hb ▸ plain
    · exact plain
  case jmp env jps _ i args vals ps cap cj b a _ ha hj hp _ ih =>
    refine ⟨.jmp ha hj hp ih.1, fun sel N S n ks s c _ => ?_⟩
    simp only [inScope, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at c
    obtain ⟨r', hf, en⟩ := s i _ c.1 c.2 hj
    rw [outline]
    cases en with
    | @mk _ _ _ _ ck _ b' S' k f h1 h2 sc le form =>
      have inner : Joins sel N S' cj ck := fun i r hi hs hf => ⟨f i, h1 i r hi hs hf, h2 i r hi hs hf⟩
      refine .jmp ha hf hp ?_
      generalize hc : (outline sel k b).1 = c' at form
      cases form with
      | same => exact hc ▸ ih.2 _ _ _ _ _ (inner.inside rfl (.inl rfl)) sc le
      | @split x as df m' nd top mem =>
        have run := ih.2 _ _ _ _ _ (inner.inside (r' := .mk i ps cap ck (.cases x (altJumps m' (ids ps) as) df))
          rfl (.inl rfl)) sc le
        rw [hc] at run
        cases run with
        | cases hx hm run =>
          rename_i c0
          rcases altJumps_match (j := m') (args := ids ps) hm with r | ⟨l, t, hl, hd, rfl, r⟩
          · exact .cases hx r run
          · refine .cases hx r ?_
            obtain ⟨kz, g1, g2⟩ := mem l t _ hl hd
            have far : N ≤ m' + l := Nat.le_trans top (Nat.le_add_right _ _)
            refine self_jump hp nd ((find_push (r := .mk i ps cap ck _)
              (Nat.ne_of_gt (Nat.lt_of_lt_of_le c.1 far))).trans g1) ?_
            have run' := ih.2 _ _ _ _ _ ((inner.with g2).inside (r' := .mk (m' + l) ps cap kz c0)
              rfl (.inr far)) sc le
            rw [hc] at run'
            cases run' with
            | cases hx' hm' run' =>
              rw [hx] at hx'; cases hx'
              rw [hm] at hm'; cases hm'
              exact run'

theorem outline_refines (Adm : DeclAdmitted) (m : Module) : ModRefines ext Adm m (outlineModule m) := by
  intro fn d hd
  refine ⟨ScalarJoinArgs.outlineDecl d, by rw [outlineModule, find_map outlineDecl_name, hd]; rfl,
    outlineDecl_params d, ?_⟩
  intro roots env h Q _ _ he
  exact outline_body (outline_sim he)

/-! ### All rounds -/
open LeanNative.Transform.ScalarJoinArgs

theorem idle_decl {d : Decl} (h : freshNames d = 0) : sinkDecl (threadDecl (outlineDecl d)) = d := by
  have h1 : outlineDecl d = d := by simp [outlineDecl, h]
  have h2 : threadDecl d = d := by simp only [threadDecl, h, ↓reduceIte, thread_idle]
  rw [h1, h2, JoinSinkProofs.idle_decl h]

theorem idle_decls {d : Decl} (h : freshNames d = 0) : ∀ n, sinkDecls n d = d
  | 0 => rfl
  | _+1 => ite_eq_left h

theorem rounds_step (n : Nat) (d : Decl) :
    sinkDecls (n+1) d = sinkDecls n (sinkDecl (threadDecl (outlineDecl d))) := by
  by_cases h : freshNames d = 0
  · rw [idle_decl h, idle_decls h, idle_decls h]
  · exact ite_eq_right h

theorem rounds_refine (Adm : DeclAdmitted) : ∀ n m, ModRefines ext Adm m (sinkRounds n m)
  | 0, m => by
    rw [show sinkRounds 0 m = m by simp [sinkRounds, show sinkDecls 0 = id from rfl]]
    exact .refl ext Adm m
  | n+1, m => by
    rw [show sinkRounds (n+1) m = sinkRounds n (sinkModule (threadModule (outlineModule m))) by
      simp [sinkRounds, sinkModule, threadModule, outlineModule, Function.comp_def, rounds_step]]
    exact (outline_refines Adm m).trans ((thread_refines Adm _).trans
      ((JoinSinkProofs.sink_refines Adm _).trans (rounds_refine Adm n _)))

/-! ## Planted faults -/

private def num (n : BitVec 64) : Code := .letLit 9 (.scalar .i64) (.word .i64 n) (.ret 9)
private def one (c : Code) : Module := { moduleName := "f", decls := [{ name := "f", params := [], retTy := .scalar .i64, body := c }] }

/-- An object with tag 1 goes to a join that sends tag 0 to join 1 (answer 1) and tag 1 to join 2 (answer 2).
`last` is the jump at the end. -/
def tagged (last : JoinPointId) : Code :=
  .jp 1 [{ id := 8, ty := .obj }] (num 1) <| .jp 2 [{ id := 8, ty := .obj }] (num 2) <|
    .jp 3 [{ id := 8, ty := .obj }] (.cases 8 [.ctorAlt 0 [] [] (.jmp 1 [8]), .ctorAlt 1 [] [] (.jmp 2 [8])] none) <|
      .alloc 0 1 [] [] (.jmp last [0])

/-- The pass takes the exit of tag 1. -/
theorem tagged_threaded : thread 8 [] [] (tagged 3) = tagged 2 := rfl

private theorem denote_word (h : Heap) (n : BitVec 64) :
    denote h (evalLit (.word .i64 n)) = some (.word .i64 n) := by
  have all : ScalarTy.i64.mask64 = BitVec.allOnes 64 := by decide
  simp only [denote, evalLit, denoteAux, ScalarTy.clamp, all, BitVec.and_allOnes]

private theorem word_closed (w : BitVec 64) : ObsClosed [] fun v h => denote h v = some (.word .i64 w) := by
  intro v1 h1 v2 h2 he hq
  have := congrArg Prod.fst he
  simp only [observe] at this
  show denote h2 v2 = _
  rw [← this]; exact hq

/-- The exit of the other tag changes the answer from 2 to 1. -/
theorem wrong_exit_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) (one (tagged 3)) (one (tagged 1)) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" _ rfl
  cases hd'
  have hE : OmniEval (progOf ext (one (tagged 3))) [] [] {} (tagged 3)
      (fun v h => denote h v = some (.word .i64 2)) :=
    .jp (.jp (.jp (.alloc rfl rfl rfl (.jmp rfl rfl rfl (.cases rfl rfl (.jmp rfl rfl rfl
      (.letLit (.ret rfl rfl (denote_word _ _)))))))))
  have hO := hRef [] [] {} _ trivial (word_closed 2) hE
  cases hO with
  | jp hO => cases hO with
    | jp hO => cases hO with
      | jp hO => cases hO with
        | alloc a b c hO => cases a; cases b; cases c; cases hO with
          | jmp a b c hO => cases a; cases b; cases c; cases hO with
            | letLit hO => cases hO with
              | ret a _ hv => cases a; exact absurd ((denote_word _ _).symm.trans hv) (by simp)

/-- The alternative of tag 1 jumps back to its own join. -/
def looping : Code :=
  .jp 1 [{ id := 8, ty := .obj }] (.cases 8 [.ctorAlt 0 [] [] (num 1), .ctorAlt 1 [] [] (.alloc 5 0 [] [] (.jmp 1 [5]))] none) <|
    .alloc 0 1 [] [] (.jmp 1 [0])

/-- The pass leaves such code alone. -/
theorem looping_refused : inScope (looping.maxJp + 1) 0 looping = false := by decide

/-- Outlined all the same, the alternative stands before its join and cannot jump there. So the test in
`outlineDecl` is needed. -/
theorem outline_loop_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) (one looping)
      (one (outline (fun _ => true) (looping.maxJp + 1) looping).1) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" _ rfl
  cases hd'
  have hE : OmniEval (progOf ext (one looping)) [] [] {} looping
      (fun v h => denote h v = some (.word .i64 1)) :=
    .jp (.alloc rfl rfl rfl (.jmp rfl rfl rfl (.cases rfl rfl (.alloc rfl rfl rfl (.jmp rfl rfl rfl
      (.cases rfl rfl (.letLit (.ret rfl rfl (denote_word _ _)))))))))
  have hO := hRef [] [] {} _ trivial (word_closed 1) hE
  cases hO with
  | jp hO => cases hO with
    | jp hO => cases hO with
      | jp hO => cases hO with
        | alloc a b c hO => cases a; cases b; cases c; cases hO with
          | jmp a b c hO => cases a; cases b; cases c; cases hO with
            | cases a b hO => cases a; cases b; cases hO with
              | jmp a b c hO => cases a; cases b; cases c; cases hO with
                | alloc a b c hO => cases a; cases b; cases c; cases hO with
                  | jmp a b c hO => cases b

end LeanNative.Proofs.Passes.ThreadCaseProofs
