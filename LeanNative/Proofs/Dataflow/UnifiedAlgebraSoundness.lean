import LeanNative.Dataflow.Recurrence
import LeanNative.Dataflow.Progressive
import LeanNative.Dataflow.Schedule
import LeanNative.Proofs.Dataflow.RecurrenceProofs
import LeanNative.Roadmap.Loop.Lang

/-!
# Unified Monoid / Semiring Algebra, Superscalar `K`-Way Splitting & `Loop.K` Strip-Mining
(`LeanNative.Proofs.Dataflow.UnifiedAlgebraSoundness`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`) soundness and two-sided refutation suite
for Wave 2:
1. **Superscalar `K`-Way Strided Accumulator Splitting (`kWayLanes_sound`, `checkedKWay_sound`)**:
   For every `CommMonoidLaw op e` and `K ≥ 1`, running `K` independent strided hardware accumulators
   (`stridedLane` with trip counts `laneTrips n K r`) and folding them into `init` equals the
   sequential left-to-right reduction `((List.range n).map f).foldl op init`.
2. **`O(log n)` Monoid Binary Powering & Non-Commutative Affine Loop Collapsing**:
   `monoidBinPow_eq_powSeq` for any `MonoidLaw op e`, and `affineLoop_eq_binPow` collapsing `n`
   iterations of `v ↦ a * v + b` over `UInt64` into `O(log n)` `AffineU64.comp` squarings.
3. **`Loop.K` Consumer #2 (`loop_add`, `loop_stripMine`, `loop_kWayBitVec_sound`)**:
   Proves `Loop.loop` concatenation, `K`-way unrolled strip-mining (`N / K` super-steps + `N % K`
   tail), and `K`-way strided `Loop.loop` register accumulation over `Loop.BinOp` (`BitVec w.bits`).
4. **Tropical (`TropMin`, `TropMax`) & `GF(2)` Semiring Matrix-Power Recurrences**:
   Instantiates `checkedRec_sound` across shortest-path (`min-plus`), critical-path (`max-plus`),
   and `GF(2)` LFSR recurrences.
5. **Two-Sided `FALSE_GOAL` Refutation Mutants**:
   - `false_goal_wrapping_u8_minPlus_not_distrib`: wrapping `BitVec 8` `min-plus` fails distributivity.
   - `false_goal_maxPlus_zero_identity_refuted`: `Nat` `max-plus` with `0` as additive zero fails annihilation.
   - `false_goal_nonComm_kWayLanes_refuted`: `K = 2` strided `kWayLanes` fails on non-commutative `AffineU64.comp`.
-/

namespace LeanNative.Dataflow

open Lean.Grind
open LeanNative.Backend.TargetIR

variable {α : Type}

/-! ## 1. `K`-Way Strided Accumulator Splitting (`kWayLanes_sound` & `checkedKWay_sound`) -/

private def laneFold (op : α → α → α) (e : α) (K r : Nat) (f : Nat → α) : Nat → α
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

theorem stridedLane_eq_laneFold (op : α → α → α) (e : α) {K r : Nat}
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

private def foldRange (op : α → α → α) (e : α) (g : Nat → α) (m : Nat) : α :=
  ((List.range m).map g).foldl op e

private theorem foldRange_succ (op : α → α → α) (e : α) (g : Nat → α) (m : Nat) :
    foldRange op e g (m + 1) = op (foldRange op e g m) (g m) := by
  simp [foldRange, List.range_succ, List.map_append, List.foldl_append]

private theorem foldRange_congr (op : α → α → α) (e : α) {g₁ g₂ : Nat → α} {m : Nat}
    (h : ∀ r, r < m → g₁ r = g₂ r) : foldRange op e g₁ m = foldRange op e g₂ m := by
  unfold foldRange
  congr 1
  exact List.map_congr_left fun r hr => h r (List.mem_range.mp hr)

private theorem foldRange_update_comm {op : α → α → α} {e : α} (law : CommMonoidLaw op e)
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

private theorem foldl_seed_comm {op : α → α → α} {e : α} (law : MonoidLaw op e)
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
theorem kWayLanes_sound {op : α → α → α} {e : α} (law : CommMonoidLaw op e)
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

/-- **Consumer #1 (`Dataflow.Schedule.checkedKWay`) Soundness**:
    Regardless of untrusted candidate `candK`, `execKWay` on `checkedKWay` agrees with the
    sequential reduction. -/
theorem checkedKWay_sound (op : ReduceOp) (facts : CommAlgebraicFacts)
    (candK n : Nat) (init : UInt64) (f : Nat → UInt64) :
    execKWay op facts (checkedKWay n op facts candK) n init f =
      ((List.range n).map f).foldl op.eval init := by
  unfold execKWay
  split
  · rfl
  · rename_i hgt1
    have hKpos : 0 < checkedKWay n op facts candK := by omega
    split
    · rename_i e hlaw _
      exact kWayLanes_sound hlaw hKpos n init f
    · rfl

/-- `checkedKWay` accepts valid superscalar widths `2 ≤ K ≤ min maxWorkers n` for commutative ops. -/
theorem checkedKWay_accepts {n K : Nat} {op : ReduceOp} {facts : CommAlgebraicFacts}
    (hlo : 1 ≤ K) (hhi : K ≤ maxWorkers) (hn : K ≤ n) (hev : (facts.lookupComm op).isSome = true) :
    checkedKWay n op facts K = K := by
  unfold checkedKWay
  refine gate_withFallback_accept _ _ (Nat.le_refl _) ?_
  simp [kWayGate, checkKWayLegal, hlo, hhi, hn, hev]

/-! ## 2. `O(log n)` Monoid Binary Powering & Non-Commutative Affine Loop Closed Form -/

/-- Sequential `n`-fold monoid power `x ⋆ (x ⋆ ⋯ ⋆ e)`. -/
def monoidPowSeq (op : α → α → α) (e x : α) : Nat → α
  | 0 => e
  | n + 1 => op x (monoidPowSeq op e x n)

theorem monoidPowSeq_add {op : α → α → α} {e : α} (law : MonoidLaw op e) (x : α) :
    ∀ m n : Nat, op (monoidPowSeq op e x m) (monoidPowSeq op e x n) = monoidPowSeq op e x (m + n)
  | 0, n => by simp [monoidPowSeq, law.identity.1]
  | m + 1, n => by
    simp only [monoidPowSeq, Nat.succ_add]
    rw [law.assoc, monoidPowSeq_add law x m n]

/-- `O(log n)` `monoidBinPow` equals `n` sequential applications in any associative monoid. -/
theorem monoidBinPow_eq_powSeq {op : α → α → α} {e : α} (law : MonoidLaw op e) (x : α) :
    ∀ k : Nat, monoidBinPow op e x k = monoidPowSeq op e x k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [monoidBinPow, monoidPowSeq]
    | 1 => simp [monoidBinPow, monoidPowSeq, law.identity.2]
    | k + 2 =>
      have hh := ih ((k + 2) / 2) (by omega)
      rw [monoidBinPow]
      dsimp only
      rw [hh, monoidPowSeq_add law x]
      split
      · rename_i heven
        congr 1; omega
      · rename_i hodd
        change monoidPowSeq op e x (((k + 2) / 2 + (k + 2) / 2) + 1) = monoidPowSeq op e x (k + 2)
        congr 1; omega

/-- Evaluate an affine map `v ↦ u.a * v + u.b` over `UInt64`. -/
def evalAffine (u : AffineU64) (v : UInt64) : UInt64 :=
  u.a * v + u.b

theorem evalAffine_id (v : UInt64) : evalAffine ⟨1, 0⟩ v = v := by
  simp [evalAffine]

theorem evalAffine_comp (u w : AffineU64) (v : UInt64) :
    evalAffine (AffineU64.comp u w) v = evalAffine u (evalAffine w v) := by
  simp [evalAffine, AffineU64.comp, UInt64.mul_add, UInt64.mul_assoc, UInt64.add_assoc]

/-- **Closed-Form Affine Loop Collapsing**:
    Iterating `v ↦ step.a * v + step.b` `n` times equals a single evaluation of
    `monoidBinPow AffineU64.comp ⟨1, 0⟩ step n` (`O(log n)` multiplications). -/
theorem affineLoop_eq_binPow (step : AffineU64) (n : Nat) (v0 : UInt64) :
    Nat.repeat (evalAffine step) n v0 =
      evalAffine (monoidBinPow AffineU64.comp ⟨1, 0⟩ step n) v0 := by
  rw [monoidBinPow_eq_powSeq affineMonoidLaw step n]
  induction n with
  | zero => simp [Nat.repeat, monoidPowSeq, evalAffine_id]
  | succ n ih =>
    simp only [Nat.repeat, monoidPowSeq, ih, evalAffine_comp]

/-! ## 3. Consumer #2: `Loop.K` Concatenation, Strip-Mining & `K`-Way Register Reduction -/

/-- `Loop.loop` splits additively across trip counts `m + n`. -/
theorem loop_add (f : Nat → Loop.St → Loop.St) (step : Nat) :
    ∀ (m n i : Nat) (s : Loop.St),
      Loop.loop f step (m + n) i s =
        Loop.loop f step n (i + m * step) (Loop.loop f step m i s)
  | 0, n, i, s => by simp [Loop.loop]
  | m + 1, n, i, s => by
    rw [Nat.succ_add, Loop.loop, Loop.loop, loop_add f step m n (i + step) (f i s)]
    congr 1
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm i (m * step) step]

/-- **`Loop.K` `K`-Way Strip-Mining / Unrolling Theorem**:
    Every `N`-trip `Loop.loop` decomposes into `N / K` super-iterations of `K` steps (stride `K * step`)
    followed by `N % K` remainder steps. -/
theorem loop_stripMine (f : Nat → Loop.St → Loop.St) (step K : Nat) :
    ∀ (N i : Nat) (s : Loop.St),
      Loop.loop f step N i s =
        Loop.loop f step (N % K) (i + (N / K) * (K * step))
          (Loop.loop (fun j t => Loop.loop f step K j t) (K * step) (N / K) i s) := by
  intro N i s
  have hdecomp : (N / K) * K + N % K = N := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod N K
  conv => lhs; rw [← hdecomp]
  rw [loop_add f step ((N / K) * K) (N % K) i s, Nat.mul_assoc (N / K) K step]
  congr 1
  generalize N / K = M
  clear hdecomp N
  induction M generalizing i s with
  | zero => simp [Loop.loop]
  | succ M ih =>
    rw [Nat.succ_mul, Nat.add_comm (M * K) K, loop_add f step K (M * K) i s,
      ih (i + K * step) (Loop.loop f step K i s)]
    rfl

/-- `BitVec w.bits` commutative monoid laws for `Loop.BinOp` reductions across all `IntWidth`s. -/
theorem loopBinOp_add_commLaw (w : IntWidth) :
    CommMonoidLaw (Loop.BinOp.eval (n := w.bits) .add) (0#w.bits) where
  assoc := BitVec.add_assoc
  identity := ⟨BitVec.zero_add, BitVec.add_zero⟩
  comm := BitVec.add_comm

theorem loopBinOp_xor_commLaw (w : IntWidth) :
    CommMonoidLaw (Loop.BinOp.eval (n := w.bits) .xor) (0#w.bits) where
  assoc := BitVec.xor_assoc
  identity := ⟨fun _ => BitVec.zero_xor, fun _ => BitVec.xor_zero⟩
  comm := BitVec.xor_comm

theorem loopBinOp_or_commLaw (w : IntWidth) :
    CommMonoidLaw (Loop.BinOp.eval (n := w.bits) .or_) (0#w.bits) where
  assoc := BitVec.or_assoc
  identity := ⟨fun _ => BitVec.zero_or, fun _ => BitVec.or_zero⟩
  comm := BitVec.or_comm

theorem loopBinOp_and_commLaw (w : IntWidth) :
    CommMonoidLaw (Loop.BinOp.eval (n := w.bits) .and_) (BitVec.allOnes w.bits) where
  assoc := BitVec.and_assoc
  identity := ⟨fun _ => BitVec.allOnes_and, fun _ => BitVec.and_allOnes⟩
  comm := BitVec.and_comm

/-- One pure scalar-accumulator step in `Loop.St` updating register `(.int w, regId)`. -/
def loopAccStep (w : IntWidth) (regId : Nat) (op : Loop.BinOp)
    (term : Nat → BitVec w.bits) (idx : Nat) (s : Loop.St) : Loop.St :=
  s.setVar (.int w, regId) (op.eval (s.vars.get (.int w, regId)) (term idx))

theorem loopAcc_strided_get {w : IntWidth} {regId : Nat} {op : Loop.BinOp}
    {e : BitVec w.bits} (law : MonoidLaw (op.eval (n := w.bits)) e)
    (term : Nat → BitVec w.bits) (K r : Nat) :
    ∀ (m : Nat) (s : Loop.St),
      (Loop.loop (loopAccStep w regId op term) K m r s).vars.get (.int w, regId) =
        op.eval (s.vars.get (.int w, regId)) (stridedLane op.eval e K r term m)
  | 0, s => by simp [Loop.loop, stridedLane, law.identity.2]
  | m + 1, s => by
    rw [loop_add (loopAccStep w regId op term) K m 1 r s]
    simp only [Loop.loop, Nat.add_comm r (m * K), loopAccStep, Loop.St.setVar,
      Loop.Env.get_set_same]
    rw [loopAcc_strided_get law term K r m s, stridedLane, law.assoc]

/-- **`Loop.K` `K`-Way Superscalar Register Reduction Soundness**:
    Executing `K` strided `Loop.loop` accumulator streams (`r = 0..K-1`, stride `K`,
    trip counts `laneTrips N K r`, initialized to `e`) and combining their final registers into
    `s.vars.get (.int w, regId)` computes the exact same register value as the single-accumulator
    `Loop.loop` (`stride = 1`, trip count `N`). -/
theorem loop_kWayBitVec_sound {w : IntWidth} {regId : Nat} {op : Loop.BinOp}
    {e : BitVec w.bits} (law : CommMonoidLaw (op.eval (n := w.bits)) e)
    {K : Nat} (hK : 0 < K) (N : Nat) (term : Nat → BitVec w.bits) (s : Loop.St) :
    let laneFinal (r : Nat) : BitVec w.bits :=
      (Loop.loop (loopAccStep w regId op term) K (laneTrips N K r) r
        (s.setVar (.int w, regId) e)).vars.get (.int w, regId)
    op.eval (s.vars.get (.int w, regId)) (((List.range K).map laneFinal).foldl op.eval e) =
      (Loop.loop (loopAccStep w regId op term) 1 N 0 s).vars.get (.int w, regId) := by
  dsimp only
  have hlane : ∀ r, (Loop.loop (loopAccStep w regId op term) K (laneTrips N K r) r
      (s.setVar (.int w, regId) e)).vars.get (.int w, regId) =
      stridedLane op.eval e K r term (laneTrips N K r) := by
    intro r
    rw [loopAcc_strided_get law.toMonoidLaw term K r (laneTrips N K r) (s.setVar (.int w, regId) e),
      Loop.St.setVar, Loop.Env.get_set_same, law.identity.1]
  have hmap :
      ((List.range K).map fun r =>
        (Loop.loop (loopAccStep w regId op term) K (laneTrips N K r) r
          (s.setVar (.int w, regId) e)).vars.get (.int w, regId)) =
      ((List.range K).map fun r => stridedLane op.eval e K r term (laneTrips N K r)) :=
    List.map_congr_left fun r _ => hlane r
  rw [hmap]
  change kWayLanes op.eval e K N (s.vars.get (.int w, regId)) term = _
  rw [kWayLanes_sound law hK N _ term,
    loopAcc_strided_get law.toMonoidLaw term 1 0 N s,
    foldl_seed_comm law.toMonoidLaw ((List.range N).map term)]
  congr 1
  clear hmap hlane hK K s
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp [stridedLane, ih]

/-! ## 4. Tropical (`TropMin`, `TropMax`) & `GF(2)` Certified Recurrence Soundness -/

/-- Order-3 `GF(2)` LFSR recurrence: `a(n+3) = a(n+2) ⊕ a(n)` (`x³ + x² + 1`, period 7). -/
def lfsrRec : LinRec GF2 := ⟨[⟨true⟩, ⟨false⟩, ⟨true⟩], [⟨true⟩, ⟨false⟩, ⟨false⟩]⟩

theorem lfsrRec_checked_sound (cand : Option (RecProposal GF2)) (n : Nat) :
    execRec lfsrRec (checkedRec lfsrRec cand) n = lfsrRec.seqTerm n :=
  checkedRec_sound lfsrRec cand n

/-- Order-2 tropical `min-plus` shortest-path recurrence:
    `d(n+2) = min (1 + d(n+1)) (3 + d(n))`. -/
def tropMinPathRec : LinRec TropMin := ⟨[⟨some 1⟩, ⟨some 3⟩], [⟨some 0⟩, ⟨some 2⟩]⟩

theorem tropMinPathRec_checked_sound (cand : Option (RecProposal TropMin)) (n : Nat) :
    execRec tropMinPathRec (checkedRec tropMinPathRec cand) n = tropMinPathRec.seqTerm n :=
  checkedRec_sound tropMinPathRec cand n

/-- Order-2 tropical `max-plus` critical-path schedule recurrence:
    `c(n+2) = max (2 + c(n+1)) (5 + c(n))`. -/
def tropMaxCritRec : LinRec TropMax := ⟨[⟨some 2⟩, ⟨some 5⟩], [⟨some 0⟩, ⟨some 3⟩]⟩

theorem tropMaxCritRec_checked_sound (cand : Option (RecProposal TropMax)) (n : Nat) :
    execRec tropMaxCritRec (checkedRec tropMaxCritRec cand) n = tropMaxCritRec.seqTerm n :=
  checkedRec_sound tropMaxCritRec cand n

/-! ## 5. Two-Sided `FALSE_GOAL` Refutation Mutants -/

/-- **`FALSE_GOAL` Refutation #1**: Wrapping modular unsigned arithmetic (`BitVec 8`) fails
    `min-plus` distributivity `a + min b c = min (a + b) (a + c)` due to wrap-around overflow
    (`a = 1, b = 255, c = 0`: `1 + min 255 0 = 1 ≠ min (1 + 255) (1 + 0) = min 0 1 = 0`). -/
theorem false_goal_wrapping_u8_minPlus_not_distrib :
    let minBV (x y : BitVec 8) : BitVec 8 := if x.ule y then x else y
    let a : BitVec 8 := 1#8
    let b : BitVec 8 := 255#8
    let c : BitVec 8 := 0#8
    a + minBV b c ≠ minBV (a + b) (a + c) := by
  decide

/-- **`FALSE_GOAL` Refutation #2**: Using `0 : Nat` instead of `-∞` (`TropMax.zero = ⟨none⟩`) as
    additive identity for `max-plus` (`⊕ = max`, `⊗ = +`) violates semiring zero-annihilation
    `0_S ⊗ a = 0_S` (`0 + 1 = 1 ≠ 0`). -/
theorem false_goal_maxPlus_zero_identity_refuted :
    let zeroMut : Nat := 0
    let mulMaxPlus (x y : Nat) : Nat := x + y
    (∀ a : Nat, max zeroMut a = a) ∧ ¬ (∀ a : Nat, mulMaxPlus zeroMut a = zeroMut) := by
  refine ⟨Nat.zero_max, fun h => ?_⟩
  have h1 := h 1
  simp at h1

/-- **`FALSE_GOAL` Refutation #3**: Applying `K = 2` strided `kWayLanes` to the non-commutative
    monoid `AffineU64.comp` (`MonoidLaw` without `CommMonoidLaw`) produces a wrong result at `n = 3`
    (lane 0 folds `[f 0, f 2]`, lane 1 folds `[f 1]`, yielding `(f 0 ∘ f 2) ∘ f 1 ≠ (f 0 ∘ f 1) ∘ f 2`). -/
theorem false_goal_nonComm_kWayLanes_refuted :
    kWayLanes AffineU64.comp ⟨1, 0⟩ 2 3 ⟨1, 0⟩ affineInput ≠
      ((List.range 3).map affineInput).foldl AffineU64.comp ⟨1, 0⟩ := by
  decide

end LeanNative.Dataflow
