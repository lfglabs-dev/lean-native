import LeanNative.Proofs.Passes.GuardedProofs
import LeanNative.Proofs.Passes.RangeSpecRules

/-!
# Tests and jumps of `Transform.RangeSpec` (`LeanNative.Proofs.Passes.RangeSpecJumps`)

`branch_ok`: a chain of run-time tests may choose between two correct continuations, and the tested facts
hold on the fast side. `jump_ok`: a jump that `jump` accepts establishes the certificate in the
environment of the join point.
-/

namespace LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.Proofs.Ingest (isObjVal)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.RangeFactsProofs
open LeanNative.Transform.Guarded LeanNative.Proofs.Passes.Guarded
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)

variable {M : Nat} {e o : VarEnv} {Γ Δ fs C : Facts} {x y z d a b : VarId} {v : Val} {h : Heap}
  {Q : Val → Heap → Prop} {ks : JPEnv} {t : ProgEnv} {ty : LNIRType} {k : Code}

local macro "tmp" : tactic => `(tactic| (simp only [VarId, ne_eq] at *; omega))

/-- The word of `x` is there, though perhaps not that of an immediate `Nat`. -/
def Shadow (M : Nat) (o : VarEnv) (x : VarId) : Prop := x < M ∧ ∃ w, o.lookup? (M + x) = some (.word .i64 w)

theorem Shadow.of_nat (hx : Holds M e o h (.nat x)) : Shadow M o x := by
  obtain ⟨h1, n, -, -, h2⟩ := hx; exact ⟨h1, _, h2⟩

theorem runs_op {T : VarEnv → Prop} {d : VarId} {ty : LNIRType} {op : PrimOp} {xs : List VarId} {vs : List Val} {ts : List Instr}
    (ha : xs.mapM o.lookup? = some vs) (hv : evalPrimOp op vs h = some v) (hk : Runs t h T ts (o.bind d v)) :
    Runs t h T (.op d ty op xs :: ts) o := ⟨vs, v, ha, hv, hk⟩

/-- Compare two words into the pending bit. -/
theorem ule_ok {T : VarEnv → Prop} {ts : List Instr} {b : Bool} {u w : BitVec 64} (hb : o.lookup? (2 * M) = some (bit .i8 b))
    (hx : o.lookup? x = some (.word .i64 u)) (hy : o.lookup? y = some (.word .i64 w))
    (hk : ∀ o', (∀ z, z < 2 * M → o'.lookup? z = o.lookup? z) →
      o'.lookup? (2 * M) = some (bit .i8 (b && decide (u.toNat ≤ w.toNat))) →
      (∀ Γ, Inv M Γ e o h → Inv M Γ e o' h) → Runs t h T ts o') :
    Runs t h T (.op (2 * M + 1) (.scalar .i1) (.ule .i64) [x, y] :: .op (2 * M + 2) (.scalar .i8) (.zext .i1 .i8) [2 * M + 1] ::
      .op (2 * M) (.scalar .i8) (.band .i8) [2 * M, 2 * M + 2] :: ts) o := by
  have hv : evalPrimOp (.ule .i64) [.word .i64 u, .word .i64 w] h = some (bit .i1 (decide (u.toNat ≤ w.toNat))) := by
    simp only [evalPrimOp, i64_clamp, beq64, Bool.and_self, ↓reduceIte, bit, BitVec.ule]
  refine runs_op (two hx hy rfl) hv (runs_op (one hit) (eval_widen _) (runs_op (two (skip (by tmp) (skip (by tmp) hb)) hit rfl)
    (eval_and b _) (hk _ (fun z hz => ?_) hit fun Γ i => ?_)))
  · rw [lookup_bind, ite_eq_right (by tmp), lookup_bind, ite_eq_right (by tmp), lookup_bind, ite_eq_right (by tmp)]
  · exact ((i.temp (by tmp)).temp (by tmp)).temp (by tmp)

/-- What a test may be run on: the variable, or the field it reads, holds an object. -/
def Ready (e : VarEnv) (h : Heap) : Test → Prop
  | .small x _ => ∃ v, e.lookup? x = some v ∧ isObjVal v = true
  | .field x i _ => ∃ u v, e.lookup? x = some u ∧ evalPrimOp (.projObj i) [u] h = some v ∧ isObjVal v = true
  | _ => True

/-- What `lean_native_rt_unbox` may answer for `u`: any word, but for an immediate below `2^63` its number. -/
def Unboxed (u v : Val) : Prop := ∃ w, (∀ n, u = .imm n → n < 2 ^ 63 → w = BitVec.ofNat 64 n) ∧ v = .word .i64 w

theorem unboxed (S : Shims t) (u : Val) (q : Val → Heap → Prop) (hq : ∀ v, Unboxed u v → q v h) :
    t.extCall "lean_native_rt_unbox" [u] h q := S.spec.unbox u h q fun w hw => hq _ ⟨w, hw, rfl⟩

/-- The tests are pure, and where they all hold their facts do. -/
theorem tests_ok (S : Shims t) {T : VarEnv → Prop} : ∀ {ts : List Test} {o : VarEnv} {b : Bool} {seen : Facts},
    Inv M Γ e o h → o.lookup? (2 * M) = some (bit .i8 b) → (∀ x, .nat x ∈ seen → Shadow M o x) →
    (b = true → ∀ x, .nat x ∈ seen → Holds M e o h (.nat x)) → testsOk M Γ ts seen = true →
    (∀ t ∈ ts, Ready e h t) →
    (∀ o' c, o'.lookup? (2 * M) = some (bit .i8 c) → Inv M Γ e o' h → (c = true → b = true ∧
      (∀ x, .nat x ∈ seen → o'.lookup? (M + x) = o.lookup? (M + x)) ∧ All M e o' h (testFacts ts)) → T o') →
    Runs t h T (ts.flatMap (testSteps M)) o
  | [], o, b, seen, i, hb, hs, hn, _, _, hT => hT o b hb i fun hc => ⟨hc, fun _ _ => rfl, all_nil⟩
  | t' :: ts, o, b, seen, i, hb, hs, hn, hok, hv, hT => by
    have hv' := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    -- a variable whose word is known before this test
    have known : ∀ x, (isNat Γ x || isNat seen x) = true → Shadow M o x ∧ (b = true → Holds M e o h (.nat x)) := by
      intro x hx
      rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · have := isNat_sound i.facts hx
        exact ⟨.of_nat this, fun _ => this⟩
      · have := of_decide_eq_true hx
        exact ⟨hs x this, fun hb => hn hb x this⟩
    have value : ∀ {x w}, Holds M e o h (.nat x) → o.lookup? (M + x) = some (.word .i64 w) → at? e x = some w.toNat := by
      rintro x w ⟨-, n, h2, h3, h4⟩ h5
      rw [h5, word64, Option.some.injEq, Val.word.injEq] at h4
      simp [at?, h3, RangeFactsProofs.num, h4.2, toNat_small h2]
    -- a test that adds no word
    have plain : ∀ {o1 : VarEnv} {b1 : Bool} {F : Facts}, (∀ z, z < 2 * M → o1.lookup? z = o.lookup? z) → Inv M Γ e o1 h →
        o1.lookup? (2 * M) = some (bit .i8 b1) → testsOk M Γ ts seen = true → (b1 = true → b = true) →
        (b1 = true → ∀ o', All M e o' h F) → testFacts (t' :: ts) = F ++ testFacts ts →
        Runs t h T (ts.flatMap (testSteps M)) o1 := by
      intro o1 b1 F he i1 hb1 hok hbb hF hfs
      have hz : ∀ x, .nat x ∈ seen → o1.lookup? (M + x) = o.lookup? (M + x) := fun x hx =>
        he _ (by have := (hs x hx).1; tmp)
      refine tests_ok S i1 hb1 (fun x hx => ⟨(hs x hx).1, by rw [hz x hx]; exact (hs x hx).2⟩) (fun hb x hx => ?_) hok hv' ?_
      · obtain ⟨h1, n, h2, h3, h4⟩ := hn (hbb hb) x hx
        exact ⟨h1, n, h2, h3, by rw [hz x hx, h4]⟩
      · intro o' c hc i' hall
        refine hT o' c hc i' fun h => ?_
        obtain ⟨hb, hsame, hall⟩ := hall h
        exact ⟨hbb hb, fun x hx => (hsame x hx).trans (hz x hx), hfs ▸ all_append.mpr ⟨hF hb _, hall⟩⟩
    cases t' with
    | small x hi =>
      simp only [testsOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', isNat, decide_eq_false_iff_not] at hok
      obtain ⟨⟨⟨⟨hxM, hhi⟩, hxΓ⟩, hxs⟩, hok⟩ := hok
      obtain ⟨u, hu, hob⟩ := hv _ (List.mem_cons_self ..)
      simp only [List.flatMap_cons, testSteps, List.cons_append, List.nil_append]
      have hsc : ∀ q : Val → Heap → Prop, q (bit .i8 (small u)) h → t.extCall "lean_native_rt_is_scalar" [u] h q :=
        fun q hq => S.spec.test u hob h q (by cases hsm : small u <;> simpa [bit, hsm] using hq)
      refine ⟨_, Unboxed u, one (i.look hxM hu), S.free _ (by decide), unboxed S u, ?_⟩
      rintro _ ⟨w, hw1, rfl⟩
      have i1 : Inv M Γ e (o.bind (M + x) (.word .i64 w)) h := i.high (Nat.le_add_right _ _) fun y hy eq => by
        have : x = y := by tmp
        exact hxΓ (this ▸ hy)
      refine ⟨_, (· = _), one (i1.look hxM hu), S.free _ (by decide), fun q hq => hsc q (hq _ rfl), ?_⟩
      rintro _ rfl
      refine runs_op (two (skip (by tmp) (skip (by tmp) hb)) hit rfl) (eval_and _ _) ?_
      have E : evalLit (.word .i64 (BitVec.ofNat 64 hi)) = word64 hi := by simp only [evalLit, i64_clamp, word64]
      simp only [Runs, E]
      refine ule_ok (e := e) (skip (by tmp) hit) (skip (by tmp) (skip (by tmp) (skip (by tmp) hit))) hit fun o1 he hb1 hi1 => ?_
      have i2 := hi1 Γ (((i1.temp (by tmp)).temp (by tmp)).temp (by tmp))
      have hz : ∀ z, z < 2 * M → z ≠ M + x → o1.lookup? z = o.lookup? z := fun z hz hne => by
        rw [he z hz, lookup_bind, ite_eq_right (by tmp), lookup_bind, ite_eq_right (by tmp), lookup_bind,
          ite_eq_right (by tmp), lookup_bind, ite_eq_right hne]
      have hx1 : o1.lookup? (M + x) = some (.word .i64 w) := by
        rw [he _ (by tmp)]; exact skip (by tmp) (skip (by tmp) (skip (by tmp) hit))
      have hold : ∀ y, .nat y ∈ seen → o1.lookup? (M + y) = o.lookup? (M + y) := fun y hy =>
        hz _ (by have := (hs y hy).1; tmp) fun eq => hxs (by have : x = y := by tmp
                                                             exact this ▸ hy)
      have hnew : (b && small u && decide (w.toNat ≤ (BitVec.ofNat 64 hi).toNat)) = true →
          b = true ∧ ∃ n, n < 2 ^ 63 ∧ n ≤ hi ∧ u = .imm n ∧ w = BitVec.ofNat 64 n := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, toNat_small hhi] at hc
        obtain ⟨⟨hb, hsm⟩, hle⟩ := hc
        cases u <;> simp only [small, decide_eq_true_eq, Bool.false_eq_true] at hsm
        have := hw1 _ rfl hsm
        rw [this, toNat_small hsm] at hle
        exact ⟨hb, _, hsm, hle, rfl, this⟩
      refine tests_ok S (seen := .nat x :: seen) i2 hb1 (fun y hy => ?_) (fun hc y hy => ?_) hok hv' ?_
      · rcases List.mem_cons.mp hy with eq | hy
        · cases eq; exact ⟨hxM, w, hx1⟩
        · exact ⟨(hs y hy).1, by rw [hold y hy]; exact (hs y hy).2⟩
      · obtain ⟨hb, n, hn63, -, rfl, rfl⟩ := hnew hc
        rcases List.mem_cons.mp hy with eq | hy
        · cases eq; exact ⟨hxM, n, hn63, hu, hx1⟩
        · obtain ⟨h1, n, h2, h3, h4⟩ := hn hb y hy
          exact ⟨h1, n, h2, h3, by rw [hold y hy, h4]⟩
      · intro o' c hc' i' hall
        refine hT o' c hc' i' fun h => ?_
        obtain ⟨hc, hsame, hall'⟩ := hall h
        obtain ⟨hb, n, hn63, hnhi, rfl, rfl⟩ := hnew hc
        refine ⟨hb, fun y hy => (hsame y (List.mem_cons_of_mem _ hy)).trans (hold y hy), ?_⟩
        refine all_cons.mpr ⟨⟨hxM, n, hn63, hu, ?_⟩, all_cons.mpr ⟨⟨n, ?_, Nat.zero_le _, hnhi⟩, hall'⟩⟩
        · rw [hsame x (List.mem_cons_self ..), hx1]; rfl
        · simp [at?, hu, RangeFactsProofs.num]
    | upto x hi =>
      simp only [testsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hhi, hx⟩, hok⟩ := hok
      obtain ⟨⟨hxM, w, hxw⟩, hxn⟩ := known x hx
      refine ule_ok (e := e) (skip (by tmp) hb) (skip (by tmp) hxw) hit fun o1 he hb1 hi1 => ?_
      refine plain (F := [.rng x 0 hi]) (fun z hz => (he z hz).trans ?_) (hi1 Γ (i.temp (by tmp))) hb1 hok (fun h => (Bool.and_eq_true _ _ ▸ h).1) (fun hc o' => ?_) rfl
      · rw [lookup_bind, ite_eq_right (by tmp)]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, i64_clamp, toNat_small hhi] at hc
        exact all_cons.mpr ⟨⟨_, value (hxn hc.1) hxw, Nat.zero_le _, hc.2⟩, all_nil⟩
    | least x lo =>
      simp only [testsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hhi, hx⟩, hok⟩ := hok
      obtain ⟨⟨hxM, w, hxw⟩, hxn⟩ := known x hx
      refine ule_ok (e := e) (skip (by tmp) hb) hit (skip (by tmp) hxw) fun o1 he hb1 hi1 => ?_
      refine plain (F := [.rng x lo (2 ^ 63 - 1)]) (fun z hz => (he z hz).trans ?_) (hi1 Γ (i.temp (by tmp))) hb1 hok (fun h => (Bool.and_eq_true _ _ ▸ h).1) (fun hc o' => ?_) rfl
      · rw [lookup_bind, ite_eq_right (by tmp)]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, i64_clamp, toNat_small hhi] at hc
        have hv1 := value (hxn hc.1) hxw
        obtain ⟨-, n, h2, h3, -⟩ := hxn hc.1
        have : at? e x = some n := by simp [at?, h3, RangeFactsProofs.num]
        rw [this] at hv1; cases hv1
        exact all_cons.mpr ⟨⟨_, this, hc.2, by omega⟩, all_nil⟩
    | le x y =>
      simp only [testsOk, Bool.and_eq_true] at hok
      obtain ⟨⟨hx, hy⟩, hok⟩ := hok
      obtain ⟨⟨hxM, w, hxw⟩, hxn⟩ := known x (by rw [hx, Bool.or_true])
      obtain ⟨⟨hyM, u, hyu⟩, hyn⟩ := known y (by rw [hy, Bool.or_true])
      refine ule_ok (e := e) hb hxw hyu fun o1 he hb1 hi1 => ?_
      refine plain (F := [.le x y 0]) he (hi1 Γ i) hb1 hok (fun h => (Bool.and_eq_true _ _ ▸ h).1) (fun hc o' => ?_) rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact all_cons.mpr ⟨⟨_, _, value (hxn hc.1) hxw, value (hyn hc.1) hyu, hc.2⟩, all_nil⟩
    | field x j hi =>
      simp only [testsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hxM, hhi⟩, hok⟩ := hok
      obtain ⟨p, u, hp, hu, hob⟩ := hv _ (List.mem_cons_self ..)
      simp only [List.flatMap_cons, testSteps, List.cons_append, List.nil_append]
      have hsc : ∀ q : Val → Heap → Prop, q (bit .i8 (small u)) h → t.extCall "lean_native_rt_is_scalar" [u] h q :=
        fun q hq => S.spec.test u hob h q (by cases hsm : small u <;> simpa [bit, hsm] using hq)
      refine runs_op (one (i.look hxM hp)) hu ?_
      refine ⟨_, Unboxed u, one hit, S.free _ (by decide), unboxed S u, ?_⟩
      rintro _ ⟨w, hw1, rfl⟩
      refine ⟨_, (· = _), one (skip (by tmp) hit), S.free _ (by decide), fun q hq => hsc q (hq _ rfl), ?_⟩
      rintro _ rfl
      refine runs_op (two (skip (by tmp) (skip (by tmp) (skip (by tmp) hb))) hit rfl) (eval_and _ _) ?_
      have E : evalLit (.word .i64 (BitVec.ofNat 64 hi)) = word64 hi := by simp only [evalLit, i64_clamp, word64]
      simp only [Runs, E]
      refine ule_ok (e := e) (skip (by tmp) hit) (skip (by tmp) (skip (by tmp) (skip (by tmp) hit))) hit fun o1 he hb1 hi1 => ?_
      have i2 := hi1 Γ ((((i.temp (by tmp)).temp (by tmp)).temp (by tmp)).temp (by tmp) |>.temp (by tmp))
      refine plain (F := [.fld x j hi]) (fun z hz => (he z hz).trans ?_) i2 hb1 hok
        (fun h => (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h).1).1) (fun hc o' => ?_) rfl
      · iterate 5 rw [lookup_bind, ite_eq_right (by tmp)]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, toNat_small hhi] at hc
        obtain ⟨⟨-, hsm⟩, hle⟩ := hc
        cases u <;> simp only [small, decide_eq_true_eq, Bool.false_eq_true] at hsm
        rw [hw1 _ rfl hsm, toNat_small hsm] at hle
        exact all_cons.mpr ⟨⟨p, _, hp, hu, hsm, hle⟩, all_nil⟩

/-- An instance of `guarded_ok`: `fast` may use the tested facts and the words that the tests computed. -/
theorem branch_ok (S : Shims t) {fast slow : Code} {ts : List Test} (i : Inv M Γ e o h) (hok : testsOk M Γ ts [] = true)
    (hv : ∀ t ∈ ts, Ready e h t)
    (hf : ∀ o', Inv M (testFacts ts ++ Γ) e o' h → OmniEval t o' ks h fast Q)
    (hw : ∀ o', Inv M Γ e o' h → OmniEval t o' ks h slow Q) : OmniEval t o ks h (branch M ts fast slow) Q :=
  guarded_ok (g := 2 * M) <| tests_ok S (b := true) (seen := []) (i.temp (Nat.le_refl _)) hit (by simp) (by simp) hok hv
    fun o' c hc i' hall => ⟨c, by rw [hc]; cases c <;> rfl, fun h => hf o' (i'.add (hall h).2.2), fun _ => hw o' i'⟩

/-! ## Parameters -/

theorem bind_append : ∀ {ps qs : List Param} {vs ws : List Val} {E E' : VarEnv}, bindParamList ps vs E = some E' →
    bindParamList (ps ++ qs) (vs ++ ws) E = bindParamList qs ws E'
  | [], _, [], _, _, _, h => by cases h; rfl
  | [], _, _ :: _, _, _, _, h => by cases h
  | _ :: _, _, [], _, _, _, h => by cases h
  | _ :: ps, _, _ :: _, _, _, _, h => bind_append (ps := ps) h

theorem params_ok : ∀ {ps : List Param} {vs : List Val} {Γ : Facts} {e o e' : VarEnv}, Inv M Γ e o h →
    (ps.map (·.id)).all (· < M) = true → bindParamList ps vs e = some e' →
    ∃ o', bindParamList ps vs o = some o' ∧ Inv M ((ps.map (·.id)).foldl kill Γ) e' o' h
  | [], [], _, _, o, _, i, _, h => by cases h; exact ⟨o, rfl, i⟩
  | [], _ :: _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, h => by cases h
  | p :: ps, v :: vs, _, _, _, _, i, hM, h => by
    rw [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hM
    exact params_ok (ps := ps) (i.both hM.1) hM.2 h

theorem params_old : ∀ {ps : List Param} {vs : List Val} {E E' : VarEnv}, bindParamList ps vs E = some E' →
    x ∉ ps.map (·.id) → E'.lookup? x = E.lookup? x
  | [], [], _, _, h, _ => by cases h; rfl
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | p :: ps, v :: vs, _, _, h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [params_old (ps := ps) h hx.2, lookup_bind, ite_eq_right hx.1]

/-- A parameter holds the value of the argument `pick` names. -/
theorem params_new : ∀ {ps : List Param} {args : List VarId} {vs : List Val} {E E' : VarEnv},
    args.mapM e.lookup? = some vs → bindParamList ps vs E = some E' → noDup (ps.map (·.id)) = true →
    x ∈ ps.map (·.id) → E'.lookup? x = e.lookup? (pick ps args x) ∧ pick ps args x ∈ args
  | [], _, _, _, _, _, _, _, hx => by simp at hx
  | p :: ps, [], _, _, _, ha, h, _, _ => by cases ha; cases h
  | p :: ps, a :: args, vs, E, E', ha, h, hd, hx => by
    obtain ⟨v, vs', h1, h2, rfl⟩ := mapM_cons_some ha
    simp only [List.map_cons, noDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
    by_cases hp : p.id = x
    · have hP : pick (p :: ps) (a :: args) x = a := by simp [pick, hp]
      rw [hP, params_old (ps := ps) h (hp ▸ hd.1), lookup_bind, ite_eq_left hp.symm, h1]
      exact ⟨rfl, List.mem_cons_self ..⟩
    · have hP : pick (p :: ps) (a :: args) x = pick ps args x := by simp [pick, hp]
      have hx' : x ∈ ps.map (·.id) := by
        rcases List.mem_cons.mp hx with eq | hx
        · exact absurd eq.symm hp
        · exact hx
      obtain ⟨g1, g2⟩ := params_new (ps := ps) h2 h hd.2 hx'
      rw [hP]; exact ⟨g1, List.mem_cons_of_mem _ g2⟩

theorem words_ok (W : VarId → Val) : ∀ (L : List VarId) (o : VarEnv),
    ∃ o', bindParamList (L.map fun x => ({ id := M + x, ty := i64 } : Param)) (L.map W) o = some o' ∧
      (∀ x ∈ L, o'.lookup? (M + x) = some (W x)) ∧ ∀ z, (∀ x ∈ L, z ≠ M + x) → o'.lookup? z = o.lookup? z
  | [], o => ⟨o, rfl, by simp, fun _ _ => rfl⟩
  | x :: L, o => by
    obtain ⟨o', h1, h2, h3⟩ := words_ok W L (o.bind (M + x) (W x))
    refine ⟨o', h1, fun y hy => ?_, fun z hz => ?_⟩
    · by_cases hy' : y ∈ L
      · exact h2 y hy'
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [h3 _ fun z hz eq => hy' (by have : z = y := by tmp
                                          exact this ▸ hz)]
          exact hit
        · exact absurd hy hy'
    · rw [h3 z fun y hy => hz y (List.mem_cons_of_mem _ hy), lookup_bind, ite_eq_right (hz x (List.mem_cons_self ..))]

theorem mem_natsOf : ∀ {C : Facts}, x ∈ natsOf C ↔ .nat x ∈ C
  | [] => by simp [natsOf]
  | f :: C => by cases f <;> simp [natsOf, mem_natsOf (C := C)]

/-- A jump the checker accepts establishes the certificate. The heap may have changed since the join point was bound. -/
theorem jump_ok {who : Option JoinPointId} {id : JoinPointId} {ps : List Param} {args : List VarId} {c : Code}
    {vs : List Val} {ce co e' : VarEnv} {Γc : Facts} {h₀ : Heap} (i : Inv M Γ e o h) (ic : Inv M Γc ce co h₀) (hC : certOk M ps C = true)
    (hj : jump M Γ who id ps C args = .ok c) (ha : args.mapM e.lookup? = some vs) (hbind : bindParamList ps vs ce = some e') :
    ∃ args' ws o', c = .jmp id args' ∧ args'.mapM o.lookup? = some ws ∧
      bindParamList (ps ++ wordParams M C) ws co = some o' ∧
      Inv M (C ++ (ps.map (·.id)).foldl kill (calm Γc)) e' o' h := by
  unfold jump at hj
  split at hj <;> try contradiction
  rename_i hl
  split at hj <;> try contradiction
  rename_i hmiss
  cases hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  simp only [certOk, Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨⟨⟨hdup, hM⟩, -⟩, huse⟩ := hC
  have hM' : ∀ x ∈ ps.map (·.id), x < M := fun x hx => of_decide_eq_true (hM x hx)
  have hfact := missing_sound i.facts hmiss
  obtain ⟨o1, hb1, i1⟩ := params_ok (ic.calm (h' := h)) (List.all_eq_true.mpr hM) hbind
  have new : ∀ {x}, x ∈ ps.map (·.id) →
      e'.lookup? x = e.lookup? (pick ps args x) ∧ pick ps args x ∈ args := fun {x} hx => params_new (x := x) ha hbind hdup hx
  have at' : ∀ {x}, x ∈ ps.map (·.id) → at? e' x = at? e (pick ps args x) := fun hx => by simp only [at?, (new hx).1]
  let W : VarId → Val := fun x => (o.lookup? (M + pick ps args x)).getD .unit
  obtain ⟨o2, hb2, hw, hold⟩ := words_ok (M := M) W (natsOf C) o1
  have hin : ∀ x ∈ natsOf C, x ∈ ps.map (·.id) := fun x hx => by simpa using huse _ (mem_natsOf.mp hx)
  have hshadow : ∀ x ∈ natsOf C, o.lookup? (M + pick ps args x) = some (W x) := fun x hx => by
    obtain ⟨-, n, -, -, h4⟩ := hfact _ (mem_natsOf.mp hx)
    simp only [W, h4, Option.getD_some]
  have hmap : ∀ L : List VarId, (∀ x ∈ L, o.lookup? (M + pick ps args x) = some (W x)) →
      (L.map (M + pick ps args ·)).mapM o.lookup? = some (L.map W) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x L ih => simp [hL x (List.mem_cons_self ..), ih fun y hy => hL y (List.mem_cons_of_mem _ hy)]
  refine ⟨_, vs ++ (natsOf C).map W, o2, rfl, ?_, (bind_append hb1).trans hb2, ⟨fun x hx v hv => ?_, all_append.mpr ⟨fun f hf => ?_, fun f hf => ?_⟩⟩⟩
  · rw [List.mapM_append, i.args hl.2 ha, hmap _ hshadow]; rfl
  · rw [hold x fun y _ => by tmp]
    exact i1.agree x hx v hv
  · have H := hfact f hf
    have hu := huse f hf
    cases f with
    | nat x =>
      have hx : x ∈ ps.map (·.id) := by simpa using hu
      obtain ⟨h1, n, h2, h3, h4⟩ := H
      refine ⟨hM' x hx, n, h2, by rw [(new hx).1, h3], ?_⟩
      rw [hw x (mem_natsOf.mpr hf), ← hshadow x (mem_natsOf.mpr hf), h4]
    | rng x lo hi =>
      have hx : x ∈ ps.map (·.id) := by simpa using hu
      simpa only [Fact.rename, Holds, at' hx] using H
    | le x y k =>
      have hx : x ∈ ps.map (·.id) ∧ y ∈ ps.map (·.id) := by simpa using hu
      simpa only [Fact.rename, Holds, at' hx.1, at' hx.2] using H
    | cmp => simp at hu
    | fld x j hi =>
      have hx : x ∈ ps.map (·.id) := by simpa using hu
      simpa only [Fact.rename, Holds, (new hx).1] using H
  · have H := i1.facts f hf
    cases f with
    | nat y =>
      obtain ⟨h1, n, h2, h3, h4⟩ := H
      refine ⟨h1, n, h2, h3, ?_⟩
      rw [hold (M + y) fun x hx eq => ?_, h4]
      have hxy : x = y := by tmp
      have hx' := hin x hx
      have killed : ∀ (L : List VarId) (Γ : Facts), .nat y ∈ L.foldl kill Γ → y ∉ L ∧ .nat y ∈ Γ := by
        intro L
        induction L with
        | nil => exact fun Γ h => ⟨by simp, h⟩
        | cons z L ih =>
          intro Γ h
          obtain ⟨g1, g2⟩ := ih _ h
          obtain ⟨g2, g3⟩ := mem_kill.mp g2
          refine ⟨?_, g2⟩
          simp only [Fact.uses, beq_eq_false_iff_ne] at g3
          simp only [List.mem_cons, not_or]; exact ⟨g3, g1⟩
      exact (killed _ _ hf).1 (hxy ▸ hx')
    | _ => exact H

theorem kept_bind_ok (D : List VarId) :
    ∀ {ps : List Param} {args : List VarId} {vs : List Val} {co1 co2 o1 : VarEnv},
      OmniEvalUnused.EnvEqExcept D co1 co2 →
      args.mapM o.lookup? = some vs →
      bindParamList ps vs co1 = some o1 →
      ∃ kvs ko1,
        ((ps.zip args).filterMap fun (p, a) => if D.contains p.id then none else some a).mapM o.lookup? = some kvs ∧
        bindParamList (ps.filter fun p => !D.contains p.id) kvs co2 = some ko1 ∧
        OmniEvalUnused.EnvEqExcept D o1 ko1
  | [], _, [], co1, co2, o1, hE, _, hb => by
    cases hb
    exact ⟨[], co2, by simp, rfl, hE⟩
  | [], _, _ :: _, _, _, _, _, _, hb => by cases hb
  | _ :: _, [], _, _, _, _, _, ha, hb => by simp at ha; subst ha; cases hb
  | p :: ps, a :: args, vs, co1, co2, o1, hE, ha, hb => by
    obtain ⟨v, vs', h1, h2, rfl⟩ := mapM_cons_some ha
    simp only [bindParamList, List.zip_cons_cons, List.filterMap_cons, List.filter_cons] at hb ⊢
    cases hd : D.contains p.id
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hE' : OmniEvalUnused.EnvEqExcept D (co1.bind p.id v) (co2.bind p.id v) :=
        OmniEvalUnused.envEqExcept_mono (fun _ hx => (List.mem_filter.mp hx).1)
          (OmniEvalUnused.envEqExcept_bind p.id v hE)
      obtain ⟨kvs, ko1, hm, hbk, hEk⟩ := kept_bind_ok D hE' h2 hb
      exact ⟨v :: kvs, ko1, by rw [List.mapM_cons, h1, hm]; rfl, hbk, hEk⟩
    · simp only [↓reduceIte, Bool.not_true]
      have hE' : OmniEvalUnused.EnvEqExcept D (co1.bind p.id v) co2 := by
        intro y hy
        have hne : y ≠ p.id := fun eq => hy (List.contains_iff_mem.mp (eq ▸ hd))
        rw [lookup_bind, ite_eq_right hne]
        exact hE y hy
      exact kept_bind_ok D hE' h2 hb

theorem jumpLoop_ok {L : Loop} {args : List VarId} {c : Code}
    {vs : List Val} {ce co e' : VarEnv} {Γc : Facts} {h₀ : Heap}
    (i : Inv M Γ e o h) (ic : Inv M Γc ce co h₀) (hC : certOk M L.params L.cert = true)
    (hj : jumpLoop M Γ L args = .ok c) (ha : args.mapM e.lookup? = some vs)
    (hbind : bindParamList L.params vs ce = some e') :
    ∃ args' ws o_kept o_full,
      c = .jmp L.id args' ∧
      args'.mapM o.lookup? = some ws ∧
      bindParamList (keptParams L ++ wordParams M L.cert) ws co = some o_kept ∧
      OmniEvalUnused.EnvEqExcept L.dropped o_full o_kept ∧
      Inv M (L.cert ++ (L.params.map (·.id)).foldl kill (calm Γc)) e' o_full h := by
  unfold jumpLoop at hj
  split at hj <;> try contradiction
  rename_i hl
  split at hj <;> try contradiction
  rename_i hmiss
  cases hj
  have hj' : jump M Γ none L.id L.params L.cert args =
      .ok (.jmp L.id (args ++ (natsOf L.cert).map (M + pick L.params args ·))) := by
    unfold jump; rw [ite_eq_left hl, hmiss]
  obtain ⟨_, ws_full, o_full, hceq, hmap_full, hbind_full, hinv⟩ := jump_ok i ic hC hj' ha hbind
  cases hceq
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  have ha_o : args.mapM o.lookup? = some vs := i.args hl.2 ha
  have hw_split : ∃ wvs, ((natsOf L.cert).map (M + pick L.params args ·)).mapM o.lookup? = some wvs ∧
      ws_full = vs ++ wvs := by
    rw [List.mapM_append, ha_o] at hmap_full
    cases hw : ((natsOf L.cert).map (M + pick L.params args ·)).mapM o.lookup? with
    | none => rw [hw] at hmap_full; simp at hmap_full
    | some wvs =>
      rw [hw] at hmap_full
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap_full
      exact ⟨wvs, rfl, hmap_full.symm⟩
  obtain ⟨wvs, hw_map, rfl⟩ := hw_split
  simp only [certOk, Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨o1, hb1, -⟩ := params_ok (ic.calm (h' := h)) (List.all_eq_true.mpr hC.1.1.2) hbind
  rw [bind_append hb1] at hbind_full
  obtain ⟨kvs, ko1, hk_map, hk_bind, hE1⟩ :=
    kept_bind_ok L.dropped (fun _ _ => rfl) ha_o hb1
  obtain ⟨o_kept, hw_kept, hE2⟩ := OmniEvalUnused.envEqExcept_bindParamList hE1 hbind_full
  refine ⟨_, kvs ++ wvs, o_kept, o_full, rfl, ?_, (bind_append hk_bind).trans hw_kept,
    OmniEvalUnused.envEqExcept_mono (fun _ hx => (List.mem_filter.mp hx).1) hE2, hinv⟩
  unfold keptArgs
  rw [List.mapM_append, hk_map, hw_map]; rfl

end LeanNative.Proofs.Passes.RangeSpecRules
