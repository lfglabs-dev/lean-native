import LeanNative.Dataflow.Schedule
import LeanNative.Proofs.Dataflow.ProgressiveSoundness
import LeanNative.Semantics.DataflowEval

namespace LeanNative.Dataflow

theorem MapReduceFusionLaw (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) :
    ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat)).foldl op.eval z = fusedMapReduce n z f op :=
  List.foldl_map

theorem indexSafe (n : UInt64) (w : Nat) (hw : 1 ≤ w) (i : Nat)
    (hi : i ∈ (chunkBounds n.toNat w).flatMap rangeChunk) : i < UInt64.size := by
  rw [chunkCoverage _ _ hw, List.mem_range] at hi
  exact Nat.lt_trans hi n.toNat_lt_size

def chunked (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (e : UInt64) (w : Nat) :=
  let chunks := (chunkBounds n.toNat w).map fun b => (rangeChunk b).map (f.eval ∘ UInt64.ofNat)
  op.eval z ((chunks.map fun xs => xs.foldl op.eval e).foldl op.eval e)

theorem chunkedSound (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (e : UInt64)
    (law : MonoidLaw op.eval e) (w : Nat) (hw : 1 ≤ w) :
    Result.scalar (chunked n z f op e w) = evalPlan (.fusedMapReduce n z f op) := by
  unfold chunked
  dsimp only
  rw [chunkFold law, ← foldSeed law, evalPlan, ← MapReduceFusionLaw, ← chunkCoverage n.toNat w hw]
  simp [List.flatMap_def, List.map_flatten, Function.comp_def]

/-- Arithmetic within one job. There is no worker budget or fork here.
Keep the canonical parentheses even for a nonassociative operation. -/
def canonicalInline {α : Type} (op : α → α → α) (e : α) : Nat → List α → α
  | 0, xs => xs.foldl op e
  | d+1, xs =>
    if xs.length ≤ 1 then xs.foldl op e else
    let k := canonicalSplit xs.length
    op (canonicalInline op e d (xs.take k)) (canonicalInline op e d (xs.drop k))

/-- A UInt64 range takes at most 64 splits along any branch. The worker
budget only determines which subtrees can run concurrently. -/
def canonicalFold {α : Type} (op : α → α → α) (e : α) : Nat → Nat → List α → α
  | 0, _, xs => xs.foldl op e
  | d+1, w, xs =>
    if w = 1 then canonicalInline op e (d+1) xs else
    if xs.length ≤ 1 then xs.foldl op e else
    let k := canonicalSplit xs.length
    let left := canonicalFold op e d (max 1 (w / 2)) (xs.take k)
    let right := canonicalFold op e d (max 1 (w - w / 2)) (xs.drop k)
    op left right

theorem canonicalFoldInline {α : Type} (op : α → α → α) (e : α) (d w : Nat) (xs : List α) :
    canonicalFold op e d w xs = canonicalInline op e d xs := by
  induction d generalizing w xs with
  | zero => rfl
  | succ d ih =>
    rw [canonicalFold]
    split
    · rfl
    · rw [canonicalInline]
      split
      · rfl
      · dsimp only
        rw [ih, ih]

theorem canonicalSound {α : Type} {op : α → α → α} {e : α}
    (law : MonoidLaw op e) (d w : Nat) (xs : List α) :
    canonicalFold op e d w xs = xs.foldl op e := by
  rw [canonicalFoldInline]
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [canonicalInline]
    split
    · rfl
    · dsimp only
      rw [ih, ih, ← foldHom law]
      simp

private def runTree (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (w : Nat) : Result :=
  match facts.lookup op with
  | none => .scalar (fusedMapReduce n z f op)
  | some e => .scalar (op.eval z (canonicalFold op.eval e.val 64 w
      ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat))))

private theorem runTreeSound (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (w : Nat) :
    runTree facts n z f op w = .scalar (fusedMapReduce n z f op) := by
  unfold runTree
  split
  · rfl
  · rename_i e _
    rw [canonicalSound e.property, ← foldSeed e.property, MapReduceFusionLaw]

/-! ## `K`-Way Strided Accumulator Splitting (`stridedLane_eq_laneFold` & `kWayLanes_sound`) -/

private def laneFold {α : Type} (op : α → α → α) (e : α) (K r : Nat) (f : Nat → α) : Nat → α
  | 0 => e
  | n + 1 =>
    if n % K = r then op (laneFold op e K r f n) (f n)
    else laneFold op e K r f n

private theorem laneTrips_step_hit {K r n : Nat} (hK : 0 < K) (_hr : r < K) (hmod : n % K = r) :
    laneTrips (n + 1) K r = laneTrips n K r + 1 ∧ (laneTrips n K r) * K + r = n := by
  have hn_eq : K * (n / K) + r = n := by
    rw [← hmod]; exact Nat.div_add_mod n K
  have hnot_succ : ¬ (n + 1 ≤ r) := by omega
  have hsucc : laneTrips (n + 1) K r = n / K + 1 := by
    unfold laneTrips
    rw [ite_eq_right hnot_succ]
    have hsub : n + 1 - 1 - r = (n / K) * K := by
      rw [Nat.mul_comm]; omega
    rw [hsub, Nat.mul_div_cancel _ hK]
  rcases hq : n / K with _ | m
  · rw [hq, Nat.mul_zero, Nat.zero_add] at hn_eq
    rw [hq] at hsucc
    subst hn_eq
    have h0 : laneTrips r K r = 0 := by unfold laneTrips; simp
    simp [h0, hsucc]
  · rw [hq] at hn_eq hsucc
    have hKm : K * (m + 1) = K * m + K := Nat.mul_succ K m
    have hgt : ¬ (n ≤ r) := by omega
    have hcur : laneTrips n K r = m + 1 := by
      unfold laneTrips
      rw [ite_eq_right hgt]
      have hsub : n - 1 - r = (K - 1) + K * m := by omega
      rw [hsub, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact ⟨by omega, by rw [hcur, Nat.mul_comm (m + 1) K]; omega⟩

private theorem laneTrips_step_miss {K r n : Nat} (hK : 0 < K) (hr : r < K) (hmod : n % K ≠ r) :
    laneTrips (n + 1) K r = laneTrips n K r := by
  by_cases hlt : n < r
  · unfold laneTrips
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · have hne : n ≠ r := fun h => by subst h; exact hmod (Nat.mod_eq_of_lt hr)
    have hgt : r < n := by omega
    unfold laneTrips
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    let d := n - 1 - r
    have hn1 : n + 1 - 1 - r = d + 1 := by omega
    have hnd : n = d + 1 + r := by omega
    rw [hn1]
    have hrem_ne : d % K + 1 ≠ K := by
      intro heq
      have hd1 : d + 1 = K * (d / K + 1) := by
        have := Nat.div_add_mod d K
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hnm : n % K = r := by
        rw [hnd, hd1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      exact hmod hnm
    have hd_mod_lt : d % K < K := Nat.mod_lt d hK
    have hd1_eq : d + 1 = (d % K + 1) + K * (d / K) := by
      have := Nat.div_add_mod d K; omega
    have hdiv : (d + 1) / K = d / K := by
      rw [hd1_eq, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact congrArg (· + 1) hdiv

theorem stridedLane_eq_laneFold {α : Type} (op : α → α → α) (e : α) {K r : Nat}
    (hK : 0 < K) (hr : r < K) (f : Nat → α) :
    ∀ n : Nat, stridedLane op e K r f (laneTrips n K r) = laneFold op e K r f n
  | 0 => by simp [laneTrips, stridedLane, laneFold]
  | n + 1 => by
    by_cases hmod : n % K = r
    · obtain ⟨htrip, hidx⟩ := laneTrips_step_hit hK hr hmod
      rw [htrip, stridedLane, stridedLane_eq_laneFold op e hK hr f n, laneFold,
        ite_eq_left hmod, hidx]
    · rw [laneTrips_step_miss hK hr hmod, stridedLane_eq_laneFold op e hK hr f n,
        laneFold, ite_eq_right hmod]

private def foldRange {α : Type} (op : α → α → α) (e : α) (g : Nat → α) (m : Nat) : α :=
  ((List.range m).map g).foldl op e

private theorem foldRange_succ {α : Type} (op : α → α → α) (e : α) (g : Nat → α) (m : Nat) :
    foldRange op e g (m + 1) = op (foldRange op e g m) (g m) := by
  simp [foldRange, List.range_succ, List.map_append, List.foldl_append]

private theorem foldRange_congr {α : Type} (op : α → α → α) (e : α) {g₁ g₂ : Nat → α} {m : Nat}
    (h : ∀ r, r < m → g₁ r = g₂ r) : foldRange op e g₁ m = foldRange op e g₂ m := by
  unfold foldRange
  congr 1
  exact List.map_congr_left fun r hr => h r (List.mem_range.mp hr)

private theorem foldRange_update_comm {α : Type} {op : α → α → α} {e : α} (law : CommMonoidLaw op e)
    (g : Nat → α) (y : α) :
    ∀ (m : Nat) {r₀ : Nat}, r₀ < m →
      foldRange op e (fun r => if r = r₀ then op (g r) y else g r) m =
        op (foldRange op e g m) y
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r₀, hr => by
    rw [foldRange_succ, foldRange_succ]
    by_cases hmr : m = r₀
    · subst hmr
      simp only [↓reduceIte]
      have hpre : foldRange op e (fun r => if r = m then op (g r) y else g r) m =
          foldRange op e g m :=
        foldRange_congr op e fun r hlt => ite_eq_right (Nat.ne_of_lt hlt)
      rw [hpre, law.assoc]
    · simp only [hmr, ↓reduceIte]
      have hlt : r₀ < m := by omega
      rw [foldRange_update_comm law g y m hlt, law.assoc, law.comm y (g m), ← law.assoc]

theorem foldl_seed_comm {α : Type} {op : α → α → α} {e : α} (law : MonoidLaw op e)
    (xs : List α) (z : α) :
    xs.foldl op z = op z (xs.foldl op e) := by
  induction xs generalizing z with
  | nil => exact (law.identity.2 z).symm
  | cons a xs ih =>
    simp only [List.foldl_cons, law.identity.1 a]
    rw [ih (op z a), law.assoc, ← ih a]

/-- **Superscalar `K`-Way Interleaved Accumulator Theorem**:
    For every commutative monoid `(op, e)` and `K ≥ 1`, executing `K` independent strided
    accumulators (`stridedLane`) and combining them into `init` computes the exact sequential
    left-fold `((List.range n).map f).foldl op init`. -/
theorem kWayLanes_sound {α : Type} {op : α → α → α} {e : α} (law : CommMonoidLaw op e)
    {K : Nat} (hK : 0 < K) (n : Nat) (init : α) (f : Nat → α) :
    kWayLanes op e K n init f = ((List.range n).map f).foldl op init := by
  unfold kWayLanes
  have hlanes :
      ((List.range K).map fun r => stridedLane op e K r f (laneTrips n K r)) =
      ((List.range K).map fun r => laneFold op e K r f n) :=
    List.map_congr_left fun r hr => stridedLane_eq_laneFold op e hK (List.mem_range.mp hr) f n
  rw [hlanes, foldl_seed_comm law.toMonoidLaw ((List.range n).map f) init]
  clear hlanes
  congr 1
  change foldRange op e (fun r => laneFold op e K r f n) K = ((List.range n).map f).foldl op e
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    have hconst : foldRange op e (fun r => laneFold op e K r f 0) K =
        foldRange op e (fun _ => e) K := rfl
    rw [hconst]
    clear hconst hK
    induction K with
    | zero => rfl
    | succ m ih => rw [foldRange_succ, ih, law.identity.1]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hstep :
        foldRange op e (fun r => laneFold op e K r f (n + 1)) K =
        foldRange op e (fun r => if r = n % K then op (laneFold op e K r f n) (f n)
                                 else laneFold op e K r f n) K := by
      refine foldRange_congr op e fun r _ => ?_
      simp only [laneFold]
      by_cases h1 : n % K = r
      · subst h1; simp
      · have h2 : r ≠ n % K := fun h => h1 h.symm
        simp [h1, h2]
    rw [hstep, foldRange_update_comm law _ (f n) K (Nat.mod_lt n hK), ih]

private def runKWay (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (k : Nat) : Result :=
  if k ≤ 1 then .scalar (fusedMapReduce n z f op)
  else match facts.lookupComm op with
    | some e => .scalar (kWayLanes op.eval e.val k n.toNat z (f.eval ∘ UInt64.ofNat))
    | none => .scalar (fusedMapReduce n z f op)

private theorem runKWaySound (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (k : Nat) :
    runKWay facts n z f op k = .scalar (fusedMapReduce n z f op) := by
  unfold runKWay
  split
  · rfl
  · rename_i hgt1
    have hpos : 0 < k := by omega
    split
    · rename_i e _
      rw [kWayLanes_sound e.property hpos, MapReduceFusionLaw]
    · rfl

def execute (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Result :=
  match p, s with
  | .rangeReduce n z op, .kWay k => runKWay facts n z .index op k
  | .fusedMapReduce n z f op, .kWay k => runKWay facts n z f op k
  | .fusedMapReduce n z f op, .parChunked w =>
    match facts.lookup op with
    | some e => .scalar (chunked n z f op e.val w)
    | none => evalPlan p
  | .rangeReduce n z op, .treeReduce w => runTree facts n z .index op w
  | .fusedMapReduce n z f op, .treeReduce w => runTree facts n z f op w
  | .rangeMap n f, .simd k | .rangeMap n f, .gpuGrid k =>
    -- Coalesce logical lanes/blocks into contiguous simulator batches.
    -- chunkBounds recurses once per batch, so bound its depth independently of n.
    .vector (mappedChunks n.toNat (max 1 (min maxWorkers ((n.toNat + k - 1) / k)))
      (f.eval ∘ UInt64.ofNat)).flatten
  | .prefixScan n z op, .parChunked w =>
    match facts.lookup op with
    | some e => .vector (twoPhaseScan ⟨⟨op.eval⟩, e.val, e.property⟩
        (mappedChunks n.toNat w UInt64.ofNat) z)
    | none => evalPlan p
  | .taskPair l r, .parTasks a b => .pair (execute l facts a) (execute r facts b)
  | _, _ => evalPlan p

theorem legalSound (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule)
    (h : checkScheduleLegal p facts s = true) : execute p facts s = evalPlan p := by
  induction p generalizing s <;> cases s <;> try rfl
  all_goals try exact runTreeSound ..
  all_goals try exact runKWaySound ..
  all_goals try (rw [execute, mappedCoverage _ _ _ (Nat.le_max_left ..), evalPlan])
  all_goals simp only [checkScheduleLegal, Bool.and_eq_true, decide_eq_true_eq] at h
  · simp only [execute]
    split
    · exact chunkedSound _ _ _ _ _ (Subtype.property _) _ h.1.1
    · rfl
  · simp only [execute]
    split
    · rw [twoPhaseSound, mappedCoverage _ _ _ h.1.1, evalPlan]
    · rfl
  · rename_i l r ihl ihr a b
    rw [execute, ihl a h.1, ihr b h.2, evalPlan]

theorem checkedSound (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) :
    execute p facts (checked p facts s) = evalPlan p := by
  change execute p facts ((if checkScheduleLegal p facts s then some s else none).getD .seq) = _
  by_cases h : checkScheduleLegal p facts s = true
  · rw [ite_eq_left h]
    exact legalSound p facts s h
  · rw [ite_eq_right h]
    cases p <;> rfl

/-- Ordinary source definition used verbatim by the native demonstrator. -/
def sumOfSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i => acc + UInt64.ofNat i * UInt64.ofNat i) 0

theorem sumOfSquaresSound (n : UInt64) (h : HardwareProfile) :
    let p := DataflowPlan.fusedMapReduce n 0 .square .u64Add
    execute p {} (synthesize p h) = .scalar (sumOfSquares n) := by
  intro p
  rw [synthesize, checkedSound]
  rfl

end LeanNative.Dataflow
