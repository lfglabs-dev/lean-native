import LeanNative.Dataflow.Recurrence
import LeanNative.Dataflow.Progressive
import LeanNative.Dataflow.Schedule
import LeanNative.Proofs.Dataflow.ScheduleSoundness
import LeanNative.Proofs.Dataflow.RecurrenceProofs
import LeanNative.Roadmap.Loop.Lang
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Roadmap.Loop.Main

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

/-! ## 1. `K`-Way Strided Accumulator Splitting (`checkedKWay_sound` & `checkedKWay_raw_sound`) -/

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

/-- Load-bearing gate theorem: `execKWayRaw` does NOT re-check `lookupComm`, so soundness of
    `execKWayRaw op e (checkedKWay n op facts candK)` relies directly on `checkedKWay` rejecting
    `K = 0` and non-commutative operators back to `K = 1`. -/
theorem checkedKWay_raw_sound (op : ReduceOp) (facts : CommAlgebraicFacts) (e : UInt64)
    (he : ∀ p, facts.lookupComm op = some p → p.val = e)
    (candK n : Nat) (init : UInt64) (f : Nat → UInt64) :
    execKWayRaw op e (checkedKWay n op facts candK) n init f =
      ((List.range n).map f).foldl op.eval init := by
  unfold execKWayRaw
  split
  · rfl
  · rename_i hgt1
    have hne1 : checkedKWay n op facts candK ≠ 1 := by omega
    have hleg : checkKWayLegal n op facts (checkedKWay n op facts candK) = true := by
      unfold checkedKWay Transform.CertifiedGate.withFallback Transform.CertifiedGate.evalGate at hne1 ⊢
      dsimp only [kWayGate] at hne1 ⊢
      by_cases hc : checkKWayLegal n op facts candK = true
      · simp [hc]
      · simp [hc] at hne1
    have hKpos : 0 < checkedKWay n op facts candK := by omega
    simp only [checkKWayLegal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hne1,
      false_or] at hleg
    cases hcomm : facts.lookupComm op with
    | none => simp [hcomm] at hleg
    | some p =>
      rw [← he p hcomm]
      exact kWayLanes_sound p.property hKpos n init f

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

/-! ### `Loop.Stmt.stripMine` & `Loop.K.stripMine` Live Lowering Pass Soundness (Consumer #2B) -/

/-- Observational equivalence of `Loop.St` (`Env.get` extensionality plus identical buffers, `ok`, and `used`). -/
def StEquiv (s₁ s₂ : Loop.St) : Prop :=
  (∀ v, s₁.vars.get v = s₂.vars.get v) ∧ s₁.bufs = s₂.bufs ∧ s₁.ok = s₂.ok ∧ s₁.used = s₂.used

private def StEquivExcept (u : Loop.Var) (s₁ s₂ : Loop.St) : Prop :=
  (∀ v, v ≠ u → s₁.vars.get v = s₂.vars.get v) ∧ s₁.bufs = s₂.bufs ∧ s₁.ok = s₂.ok ∧ s₁.used = s₂.used

private theorem StEquiv.symm {a b : Loop.St} (h : StEquiv a b) : StEquiv b a :=
  ⟨fun v => (h.1 v).symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem StEquiv.trans {a b c : Loop.St} (h₁ : StEquiv a b) (h₂ : StEquiv b c) : StEquiv a c :=
  ⟨fun v => (h₁.1 v).trans (h₂.1 v), h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

private theorem StEquiv.toExcept (u : Loop.Var) {a b : Loop.St} (h : StEquiv a b) : StEquivExcept u a b :=
  ⟨fun v _ => h.1 v, h.2⟩

private theorem StEquivExcept.trans {u : Loop.Var} {a b c : Loop.St}
    (h₁ : StEquivExcept u a b) (h₂ : StEquivExcept u b c) : StEquivExcept u a c :=
  ⟨fun v hv => (h₁.1 v hv).trans (h₂.1 v hv), h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.trans h₂.2.2.2⟩

private theorem StEquivExcept.setVar_same {u : Loop.Var} {a b : Loop.St}
    (h : StEquivExcept u a b) (val : u.1.Val) : StEquiv (a.setVar u val) (b.setVar u val) := by
  refine ⟨fun v => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  by_cases hv : v = u
  · subst hv; simp [Loop.St.setVar, Loop.Env.get_set_same]
  · simp [Loop.St.setVar, Loop.Env.get_set_ne _ _ hv, h.1 v hv]

private theorem StEquiv.setVar {a b : Loop.St} (h : StEquiv a b) (u : Loop.Var) (val : u.1.Val) :
    StEquiv (a.setVar u val) (b.setVar u val) :=
  (h.toExcept u).setVar_same val

private theorem StEquiv.need {a b : Loop.St} (h : StEquiv a b) (p : Bool) :
    StEquiv (a.need p) (b.need p) :=
  ⟨h.1, h.2.1, by simp [Loop.St.need, h.2.2.1], h.2.2.2⟩

private theorem st_need_true (s : Loop.St) {p : Bool} (hp : p = true) : s.need p = s := by
  cases s; simp [Loop.St.need, hp]

private theorem exp_eval_congr {e₁ e₂ : Loop.Env} (h : ∀ v, e₁.get v = e₂.get v) :
    ∀ {w : IntWidth} (e : Loop.Exp w), e.eval e₁ = e.eval e₂
  | _, .lit _ => rfl
  | w, .var i => h (.int w, i)
  | _, .bin _ a b => by simp only [Loop.Exp.eval, exp_eval_congr h a, exp_eval_congr h b]
  | _, .cmp _ a b => by simp only [Loop.Exp.eval, exp_eval_congr h a, exp_eval_congr h b]; rfl
  | _, .sel c a b => by simp only [Loop.Exp.eval, exp_eval_congr h c, exp_eval_congr h a, exp_eval_congr h b]
  | _, .conv _ _ a => by simp only [Loop.Exp.eval, exp_eval_congr h a]
  | _, .popcount a => by simp only [Loop.Exp.eval, exp_eval_congr h a]; rfl

private theorem vexp_eval_congr {e₁ e₂ : Loop.Env} (h : ∀ v, e₁.get v = e₂.get v) :
    ∀ {n : Nat} {w : IntWidth} (e : Loop.VExp n w), e.eval e₁ = e.eval e₂
  | _, _, .splat a => by simp [Loop.VExp.eval, exp_eval_congr h a]
  | _, _, .compress m a => by simp [Loop.VExp.eval, vexp_eval_congr h m, vexp_eval_congr h a]
  | n, w, .var i => h (.vec n w, i)
  | _, _, .bin _ a b => by simp [Loop.VExp.eval, vexp_eval_congr h a, vexp_eval_congr h b]
  | _, _, .sel _ a b t e => by
    simp [Loop.VExp.eval, vexp_eval_congr h a, vexp_eval_congr h b,
      vexp_eval_congr h t, vexp_eval_congr h e]
  | _, _, .shuffle _ a b => by simp [Loop.VExp.eval, vexp_eval_congr h a, vexp_eval_congr h b]

private theorem whileLoop_congr {c₁ c₂ : Loop.St → Bool} {f₁ f₂ : Loop.St → Loop.St}
    (hc : ∀ {a b}, StEquiv a b → c₁ a = c₂ b)
    (hf : ∀ {a b}, StEquiv a b → StEquiv (f₁ a) (f₂ b)) :
    ∀ (n : Nat) {a b : Loop.St}, StEquiv a b →
      StEquiv (Loop.whileLoop c₁ f₁ n a) (Loop.whileLoop c₂ f₂ n b)
  | 0, _, _, hab => by
    simp only [Loop.whileLoop, hc hab]
    exact hab.need _
  | n + 1, _, _, hab => by
    simp only [Loop.whileLoop, hc hab]
    split
    · exact whileLoop_congr hc hf n (hf hab)
    · exact hab

private theorem loop_congr {b₁ b₂ : Nat → Loop.St → Loop.St}
    (hb : ∀ (i : Nat) {a c : Loop.St}, StEquiv a c → StEquiv (b₁ i a) (b₂ i c)) :
    ∀ (m d i : Nat) {a c : Loop.St}, StEquiv a c →
      StEquiv (Loop.loop b₁ d m i a) (Loop.loop b₂ d m i c)
  | 0, _, _, _, _, hac => hac
  | m + 1, d, i, _, _, hac => loop_congr hb m d (i + d) (hb i hac)

private theorem loop_congr_except {x : Nat} {b₁ b₂ : Nat → Loop.St → Loop.St}
    (hb : ∀ (i : Nat) {a c : Loop.St}, StEquivExcept (.i64, x) a c → StEquiv (b₁ i a) (b₂ i c)) :
    ∀ (m d i : Nat) {a c : Loop.St}, StEquivExcept (.i64, x) a c →
      StEquivExcept (.i64, x) (Loop.loop b₁ d m i a) (Loop.loop b₂ d m i c)
  | 0, _, _, _, _, hac => hac
  | m + 1, d, i, _, _, hac =>
    loop_congr_except hb m d (i + d) ((hb i hac).toExcept (.i64, x))

private theorem stmt_exec_congr (inp : Nat → ByteArray) :
    ∀ (stmt : Loop.Stmt) {a b : Loop.St}, StEquiv a b → StEquiv (stmt.exec inp a) (stmt.exec inp b)
  | .skip, _, _, h => h
  | .seq s₁ s₂, _, _, h => stmt_exec_congr inp s₂ (stmt_exec_congr inp s₁ h)
  | .set w x e, _, _, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 e]
    exact h.setVar _ _
  | .load w x src off, a, b, h => by
    have hsrc : src.get inp a = src.get inp b := by cases src <;> simp [Loop.Src.get, h.2.1]
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 off, hsrc]
    exact (h.need _).setVar _ _
  | .store w buf off e, a, b, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 off, exp_eval_congr h.1 e, h.2.1]
    split
    · exact ⟨h.1, rfl, h.2.2.1, h.2.2.2⟩
    · exact h.need false
  | .ite c s₁ s₂, _, _, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 c]
    split
    · exact stmt_exec_congr inp s₁ h
    · exact stmt_exec_congr inp s₂ h
  | .for_ x lo hi step body, a, b, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 lo, exp_eval_congr h.1 hi, exp_eval_congr h.1 step]
    let p := decide ((step.eval b.vars).toNat ≠ 0 ∧ (hi.eval b.vars).toNat + (step.eval b.vars).toNat ≤ 2 ^ 64)
    have hloop := loop_congr_except (x := x)
      (fun i {_ _} hac => stmt_exec_congr inp body (hac.setVar_same (BitVec.ofNat 64 i)))
      (Loop.trip (lo.eval b.vars).toNat (hi.eval b.vars).toNat (step.eval b.vars).toNat)
      (step.eval b.vars).toNat (lo.eval b.vars).toNat ((h.need p).toExcept (.i64, x))
    rw [h.1 (.i64, x)]
    exact hloop.setVar_same (b.vars.get (.i64, x))
  | .alloc buf sz body, a, b, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 sz]
    have hpush : StEquiv (a.push buf (sz.eval b.vars).toNat) (b.push buf (sz.eval b.vars).toNat) :=
      ⟨h.1, by simp [Loop.St.push, h.2.1], by simp [Loop.St.push, h.2.2.1],
       by simp [Loop.St.push, h.2.2.2]⟩
    have hb' := stmt_exec_congr inp body hpush
    exact ⟨hb'.1, by simp [hb'.2.1, h.2.1], hb'.2.2.1, hb'.2.2.2⟩
  | .while_ fuel c body, a, b, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 fuel]
    exact whileLoop_congr (fun hab => by simp [exp_eval_congr hab.1 c])
      (fun hab => stmt_exec_congr inp body hab) _ h
  | .vset n w x e, _, _, h => by
    simp only [Loop.Stmt.exec, vexp_eval_congr h.1 e]
    exact h.setVar _ _
  | .vload n w x src off, a, b, h => by
    have hsrc : src.get inp a = src.get inp b := by cases src <;> simp [Loop.Src.get, h.2.1]
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 off, hsrc]
    exact (h.need _).setVar _ _
  | .vstore n w buf off e, a, b, h => by
    simp only [Loop.Stmt.exec, exp_eval_congr h.1 off, vexp_eval_congr h.1 e, h.2.1]
    split
    · exact ⟨h.1, rfl, h.2.2.1, h.2.2.2⟩
    · exact h.need false
  | .lane n w x e idx, _, _, h => by
    simp only [Loop.Stmt.exec, vexp_eval_congr h.1 e]
    exact h.setVar _ _
  | .count _ x m, _, _, h => by
    simp only [Loop.Stmt.exec, vexp_eval_congr h.1 m]
    exact h.setVar _ _

private theorem exp_eval_fresh {v : Nat} :
    ∀ {w : IntWidth} (e : Loop.Exp w), e.maxVar < v → ∀ (env : Loop.Env) (val : BitVec 64),
      e.eval (env.set (.i64, v) val) = e.eval env
  | _, .lit _, _, _, _ => rfl
  | w, .var i, hv, env, val => by
    simp only [Loop.Exp.maxVar] at hv
    have hne : (Loop.Ty.int w, i) ≠ (.i64, v) := by
      intro heq; injection heq with _ hi; omega
    exact Loop.Env.get_set_ne env val hne
  | _, .bin _ a b, hv, env, val => by
    simp only [Loop.Exp.maxVar, Nat.max_lt] at hv
    simp only [Loop.Exp.eval, exp_eval_fresh a hv.1, exp_eval_fresh b hv.2]
  | _, .cmp _ a b, hv, env, val => by
    simp only [Loop.Exp.maxVar, Nat.max_lt] at hv
    simp only [Loop.Exp.eval, exp_eval_fresh a hv.1, exp_eval_fresh b hv.2]; rfl
  | _, .sel c a b, hv, env, val => by
    simp only [Loop.Exp.maxVar, Nat.max_lt] at hv
    simp only [Loop.Exp.eval, exp_eval_fresh c hv.1, exp_eval_fresh a hv.2.1, exp_eval_fresh b hv.2.2]
  | _, .conv _ _ a, hv, env, val => by
    simp only [Loop.Exp.maxVar] at hv
    simp only [Loop.Exp.eval, exp_eval_fresh a hv]
  | _, .popcount a, hv, env, val => by
    simp only [Loop.Exp.maxVar] at hv
    simp only [Loop.Exp.eval, exp_eval_fresh a hv]; rfl

private theorem vexp_eval_fresh {v : Nat} :
    ∀ {n : Nat} {w : IntWidth} (e : Loop.VExp n w), e.maxVar < v → ∀ (env : Loop.Env) (val : BitVec 64),
      e.eval (env.set (.i64, v) val) = e.eval env
  | _, _, .splat a, hv, env, val => by
    simp only [Loop.VExp.maxVar] at hv
    simp only [Loop.VExp.eval, exp_eval_fresh a hv]
  | _, _, .compress m a, hv, env, val => by
    simp only [Loop.VExp.maxVar, Nat.max_lt] at hv
    simp only [Loop.VExp.eval, vexp_eval_fresh m hv.1, vexp_eval_fresh a hv.2]
  | n, w, .var i, _, env, val =>
    Loop.Env.get_set_ne env (v := (.i64, v)) val (by intro h; cases h)
  | _, _, .bin _ a b, hv, env, val => by
    simp only [Loop.VExp.maxVar, Nat.max_lt] at hv
    simp [Loop.VExp.eval, vexp_eval_fresh a hv.1, vexp_eval_fresh b hv.2]
  | _, _, .sel _ a b t e, hv, env, val => by
    simp only [Loop.VExp.maxVar, Nat.max_lt] at hv
    simp [Loop.VExp.eval, vexp_eval_fresh a hv.1.1, vexp_eval_fresh b hv.1.2,
      vexp_eval_fresh t hv.2.1, vexp_eval_fresh e hv.2.2]
  | _, _, .shuffle _ a b, hv, env, val => by
    simp only [Loop.VExp.maxVar, Nat.max_lt] at hv
    simp [Loop.VExp.eval, vexp_eval_fresh a hv.1, vexp_eval_fresh b hv.2]

private theorem setVar_comm_equiv (s : Loop.St) {u₁ u₂ : Loop.Var} (hne : u₁ ≠ u₂)
    (v₁ : u₁.1.Val) (v₂ : u₂.1.Val) :
    StEquiv ((s.setVar u₁ v₁).setVar u₂ v₂) ((s.setVar u₂ v₂).setVar u₁ v₁) := by
  refine ⟨fun q => ?_, rfl, rfl, rfl⟩
  by_cases h1 : q = u₁
  · subst h1
    simp [Loop.St.setVar, Loop.Env.get_set_ne _ _ hne, Loop.Env.get_set_same]
  · by_cases h2 : q = u₂
    · subst h2
      simp [Loop.St.setVar, Loop.Env.get_set_same, Loop.Env.get_set_ne _ _ (Ne.symm hne)]
    · simp [Loop.St.setVar, Loop.Env.get_set_ne _ _ h1, Loop.Env.get_set_ne _ _ h2]

private theorem stmt_exec_fresh (inp : Nat → ByteArray) {v : Nat} :
    ∀ (stmt : Loop.Stmt), stmt.maxVar < v → ∀ (s : Loop.St) (val : BitVec 64),
      StEquiv (stmt.exec inp (s.setVar (.i64, v) val)) ((stmt.exec inp s).setVar (.i64, v) val)
  | .skip, _, s, val => ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | .seq a b, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    simp only [Loop.Stmt.exec]
    exact (stmt_exec_congr inp b (stmt_exec_fresh inp a hv.1 s val)).trans
      (stmt_exec_fresh inp b hv.2 (a.exec inp s) val)
  | .set w x e, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.int w, x) ≠ (.i64, v) := by
      intro heq; injection heq with _ hx; omega
    simp only [Loop.Stmt.exec, Loop.St.setVar, exp_eval_fresh e hv.2]
    exact setVar_comm_equiv s (Ne.symm hne) val _
  | .load w x src off, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.int w, x) ≠ (.i64, v) := by
      intro heq; injection heq with _ hx; omega
    have hsrc : src.get inp (s.setVar (.i64, v) val) = src.get inp s := by
      cases src <;> rfl
    simp only [Loop.Stmt.exec, hsrc]
    have hoff : off.eval (s.setVar (.i64, v) val).vars = off.eval s.vars :=
      exp_eval_fresh off hv.2 s.vars val
    rw [hoff]
    have hneed : (s.setVar (.i64, v) val).need
        (decide ((off.eval s.vars).toNat + w.byteSize ≤ (src.get inp s).size)) =
        (s.need (decide ((off.eval s.vars).toNat + w.byteSize ≤ (src.get inp s).size))).setVar
          (.i64, v) val := rfl
    rw [hneed]
    exact setVar_comm_equiv _ (Ne.symm hne) val _
  | .store w buf off e, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hoff : off.eval (s.setVar (.i64, v) val).vars = off.eval s.vars :=
      exp_eval_fresh off hv.1 s.vars val
    have he : e.eval (s.setVar (.i64, v) val).vars = e.eval s.vars :=
      exp_eval_fresh e hv.2 s.vars val
    simp only [Loop.Stmt.exec]
    rw [hoff, he]
    change StEquiv
      (if (off.eval s.vars).toNat + w.byteSize ≤ (s.bufs.get buf).size then _ else _) _
    split <;> exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | .ite c a b, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hc : c.eval (s.setVar (.i64, v) val).vars = c.eval s.vars :=
      exp_eval_fresh c hv.1 s.vars val
    simp only [Loop.Stmt.exec, hc]
    split
    · exact stmt_exec_fresh inp a hv.2.1 s val
    · exact stmt_exec_fresh inp b hv.2.2 s val
  | .for_ x lo hi step body, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    obtain ⟨hx, ⟨hlo, hhi⟩, hstep, hbody⟩ := hv
    have hne : (Loop.Ty.i64, x) ≠ (.i64, v) := by
      intro heq; injection heq with _ h; omega
    have hloE : lo.eval (s.setVar (.i64, v) val).vars = lo.eval s.vars :=
      exp_eval_fresh lo hlo s.vars val
    have hhiE : hi.eval (s.setVar (.i64, v) val).vars = hi.eval s.vars :=
      exp_eval_fresh hi hhi s.vars val
    have hstE : step.eval (s.setVar (.i64, v) val).vars = step.eval s.vars :=
      exp_eval_fresh step hstep s.vars val
    simp only [Loop.Stmt.exec]
    rw [hloE, hhiE, hstE, show (s.setVar (.i64, v) val).vars.get (.i64, x) = s.vars.get (.i64, x) from
      Loop.Env.get_set_ne s.vars (v := (.i64, v)) val hne]
    let d := (step.eval s.vars).toNat
    let l := (lo.eval s.vars).toNat
    let h := (hi.eval s.vars).toNat
    have hloop : ∀ (m idx : Nat) (t : Loop.St),
        StEquiv
          (Loop.loop (fun i u => body.exec inp (u.setVar (.i64, x) (BitVec.ofNat 64 i))) d m idx
            (t.setVar (.i64, v) val))
          ((Loop.loop (fun i u => body.exec inp (u.setVar (.i64, x) (BitVec.ofNat 64 i))) d m idx t).setVar
            (.i64, v) val) := by
      intro m
      induction m with
      | zero => intros; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
      | succ m ih =>
        intro idx t
        simp only [Loop.loop]
        have hstepEq :
            StEquiv
              (body.exec inp ((t.setVar (.i64, v) val).setVar (.i64, x) (BitVec.ofNat 64 idx)))
              ((body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 idx))).setVar (.i64, v) val) :=
          (stmt_exec_congr inp body (setVar_comm_equiv t (Ne.symm hne) val _)).trans
            (stmt_exec_fresh inp body hbody _ val)
        exact (loop_congr
          (fun i {_ _} hac => stmt_exec_congr inp body (StEquiv.setVar hac (.i64, x) (BitVec.ofNat 64 i)))
          m d (idx + d) hstepEq).trans (ih (idx + d) _)
    have hneed : (s.setVar (.i64, v) val).need (decide (d ≠ 0 ∧ h + d ≤ 2 ^ 64)) =
        (s.need (decide (d ≠ 0 ∧ h + d ≤ 2 ^ 64))).setVar (.i64, v) val := rfl
    change StEquiv
      ((Loop.loop _ d (Loop.trip l h d) l ((s.setVar (.i64, v) val).need _)).setVar (.i64, x) _)
      (((Loop.loop _ d (Loop.trip l h d) l (s.need _)).setVar (.i64, x) _).setVar (.i64, v) val)
    rw [hneed]
    exact ((hloop (Loop.trip l h d) l _).setVar (.i64, x) _).trans
      (setVar_comm_equiv _ (Ne.symm hne) val _)
  | .alloc buf sz body, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hsz : sz.eval (s.setVar (.i64, v) val).vars = sz.eval s.vars :=
      exp_eval_fresh sz hv.1 s.vars val
    simp only [Loop.Stmt.exec]
    rw [hsz]
    have hpush : (s.setVar (.i64, v) val).push buf (sz.eval s.vars).toNat =
        (s.push buf (sz.eval s.vars).toNat).setVar (.i64, v) val := rfl
    rw [hpush]
    have hb := stmt_exec_fresh inp body hv.2 (s.push buf (sz.eval s.vars).toNat) val
    exact ⟨hb.1, by dsimp [Loop.St.setVar] at hb ⊢; rw [hb.2.1], hb.2.2.1, hb.2.2.2⟩
  | .while_ fuel c body, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    obtain ⟨hf, hc, hb⟩ := hv
    have hfE : fuel.eval (s.setVar (.i64, v) val).vars = fuel.eval s.vars :=
      exp_eval_fresh fuel hf s.vars val
    simp only [Loop.Stmt.exec]
    rw [hfE]
    have hwl : ∀ (n : Nat) (t : Loop.St),
        StEquiv
          (Loop.whileLoop (fun u => Loop.truth (c.eval u.vars)) (body.exec inp) n (t.setVar (.i64, v) val))
          ((Loop.whileLoop (fun u => Loop.truth (c.eval u.vars)) (body.exec inp) n t).setVar (.i64, v) val) := by
      intro n
      induction n with
      | zero =>
        intro t
        simp only [Loop.whileLoop, Loop.St.setVar, exp_eval_fresh c hc t.vars val]
        exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
      | succ n ih =>
        intro t
        have hcE : c.eval (t.setVar (.i64, v) val).vars = c.eval t.vars :=
          exp_eval_fresh c hc t.vars val
        simp only [Loop.whileLoop, hcE]
        split
        · exact (whileLoop_congr (fun hab => by simp [exp_eval_congr hab.1 c])
            (fun hab => stmt_exec_congr inp body hab) n (stmt_exec_fresh inp body hb t val)).trans
            (ih (body.exec inp t))
        · exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
    exact hwl (fuel.eval s.vars).toNat s
  | .vset n w x e, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.vec n w, x) ≠ (.i64, v) := by intro h; cases h
    simp only [Loop.Stmt.exec, Loop.St.setVar, vexp_eval_fresh e hv.2]
    exact setVar_comm_equiv s (Ne.symm hne) val _
  | .vload n w x src off, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.vec n w, x) ≠ (.i64, v) := by intro h; cases h
    have hsrc : src.get inp (s.setVar (.i64, v) val) = src.get inp s := by cases src <;> rfl
    have hoff : off.eval (s.setVar (.i64, v) val).vars = off.eval s.vars :=
      exp_eval_fresh off hv.2 s.vars val
    simp only [Loop.Stmt.exec, hsrc]
    rw [hoff]
    have hneed : (s.setVar (.i64, v) val).need
        (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ (src.get inp s).size) && Loop.laneOk n w) =
        (s.need (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ (src.get inp s).size) && Loop.laneOk n w)).setVar
          (.i64, v) val := rfl
    rw [hneed]
    exact setVar_comm_equiv _ (Ne.symm hne) val _
  | .vstore n w buf off e, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hoff : off.eval (s.setVar (.i64, v) val).vars = off.eval s.vars :=
      exp_eval_fresh off hv.1 s.vars val
    have he : e.eval (s.setVar (.i64, v) val).vars = e.eval s.vars :=
      vexp_eval_fresh e hv.2 s.vars val
    simp only [Loop.Stmt.exec]
    rw [hoff, he]
    change StEquiv
      (if (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ (s.bufs.get buf).size) && Loop.laneOk n w) = true
       then _ else _) _
    split <;> exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | .lane n w x e idx, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.int w, x) ≠ (.i64, v) := by
      intro heq; injection heq with _ hx; omega
    simp only [Loop.Stmt.exec, Loop.St.setVar, vexp_eval_fresh e hv.2]
    exact setVar_comm_equiv s (Ne.symm hne) val _
  | .count _ x m, hv, s, val => by
    simp only [Loop.Stmt.maxVar, Nat.max_lt] at hv
    have hne : (Loop.Ty.i64, x) ≠ (.i64, v) := by
      intro heq; injection heq with _ hx; omega
    simp only [Loop.Stmt.exec, Loop.St.setVar, vexp_eval_fresh m hv.2]
    exact setVar_comm_equiv s (Ne.symm hne) val _

private theorem trip_mul_self (M K : Nat) (hK : 0 < K) :
    Loop.trip 0 (M * K) K = M := by
  unfold Loop.trip
  rw [ite_eq_right (by omega), Nat.sub_zero]
  rcases M with _ | m
  · simp [Nat.div_eq_of_lt (show K - 1 < K by omega)]
  · have h1 : (m + 1) * K + K - 1 = (K - 1) + K * (m + 1) := by
      rw [Nat.mul_comm (m + 1) K]; omega
    rw [h1, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem trip_unit_diff {lo hi : Nat} (_hle : lo ≤ hi) :
    Loop.trip lo hi 1 = hi - lo := by
  unfold Loop.trip
  simp

/-- **Consumer #2B (`Loop.Stmt.stripMine` Live Pass Soundness)**:
    For every strip-mining factor `K : Nat` and every `Loop.Stmt`, `(stmt.stripMine K).exec` is
    observationally equivalent (`StEquiv`) to `stmt.exec` (proved directly via `loop_stripMine`). -/
theorem stmt_stripMine_equiv (K : Nat) (inp : Nat → ByteArray) :
    ∀ (stmt : Loop.Stmt) (s : Loop.St),
      StEquiv ((stmt.stripMine K).exec inp s) (stmt.exec inp s)
  | .skip, s | .set .., s | .load .., s | .store .., s
  | .vset .., s | .vload .., s | .vstore .., s | .lane .., s | .count .., s => ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | .seq a b, s => by
    simp only [Loop.Stmt.stripMine, Loop.Stmt.exec]
    exact (stmt_exec_congr inp (b.stripMine K) (stmt_stripMine_equiv K inp a s)).trans
      (stmt_stripMine_equiv K inp b (a.exec inp s))
  | .ite c a b, s => by
    simp only [Loop.Stmt.stripMine, Loop.Stmt.exec]
    split
    · exact stmt_stripMine_equiv K inp a s
    · exact stmt_stripMine_equiv K inp b s
  | .alloc buf sz body, s => by
    simp only [Loop.Stmt.stripMine, Loop.Stmt.exec]
    have hb := stmt_stripMine_equiv K inp body (s.push buf (sz.eval s.vars).toNat)
    exact ⟨hb.1, by simp [hb.2.1], hb.2.2.1, hb.2.2.2⟩
  | .while_ fuel c body, s => by
    simp only [Loop.Stmt.stripMine, Loop.Stmt.exec]
    exact whileLoop_congr (fun hab => by simp [exp_eval_congr hab.1 c])
      (fun hab => (stmt_stripMine_equiv K inp body _).trans (stmt_exec_congr inp body hab))
      (fuel.eval s.vars).toNat (⟨fun _ => rfl, rfl, rfl, rfl⟩ : StEquiv s s)
  | .for_ x lo hi step body, s => by
    have ihBody : ∀ t, StEquiv ((body.stripMine K).exec inp t) (body.exec inp t) :=
      stmt_stripMine_equiv K inp body
    let body' := body.stripMine K
    have hforBody : StEquiv ((Loop.Stmt.for_ x lo hi step body').exec inp s)
        ((Loop.Stmt.for_ x lo hi step body).exec inp s) := by
      simp only [Loop.Stmt.exec]
      let p := decide ((step.eval s.vars).toNat ≠ 0 ∧ (hi.eval s.vars).toNat + (step.eval s.vars).toNat ≤ 2 ^ 64)
      have hloop := loop_congr_except (x := x)
        (fun i {_ _} hac => (ihBody _).trans (stmt_exec_congr inp body (hac.setVar_same (BitVec.ofNat 64 i))))
        (Loop.trip (lo.eval s.vars).toNat (hi.eval s.vars).toNat (step.eval s.vars).toNat)
        (step.eval s.vars).toNat (lo.eval s.vars).toNat
        (⟨fun _ _ => rfl, rfl, rfl, rfl⟩ : StEquivExcept (.i64, x) (s.need p) (s.need p))
      exact hloop.setVar_same (s.vars.get (.i64, x))
    unfold Loop.Stmt.stripMine
    refine (?_ : StEquiv _ ((Loop.Stmt.for_ x lo hi step body').exec inp s)).trans hforBody
    cases lo <;> try exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
    cases hi <;> try exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
    cases step <;> try exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
    rename_i loBV hiBV stepBV
    dsimp only
    by_cases h01 : (loBV == 0#64 && stepBV == 1#64) = true
    · simp only [h01, ↓reduceIte]
      have h01Bool : (loBV == 0#64) = true ∧ (stepBV == 1#64) = true :=
        Bool.and_eq_true _ _ |>.mp h01
      have hloEq : loBV = 0#64 := eq_of_beq h01Bool.1
      have hstEq : stepBV = 1#64 := eq_of_beq h01Bool.2
      subst hloEq; subst hstEq
      by_cases hcond :
          (2 ≤ K && K ≤ hiBV.toNat && hiBV.toNat + K ≤ 2 ^ 64 &&
            (hiBV.toNat % K == 0 || !body.hasFor)) = true
      case pos =>
          simp only [hcond, ↓reduceIte]
          have hcondP : 2 ≤ K ∧ K ≤ hiBV.toNat ∧ hiBV.toNat + K ≤ 2 ^ 64 := by
            have hall : (2 ≤ K && K ≤ hiBV.toNat && hiBV.toNat + K ≤ 2 ^ 64) = true ∧
                (hiBV.toNat % K == 0 || !body.hasFor) = true :=
              Bool.and_eq_true _ _ |>.mp hcond
            simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hall.1
          obtain ⟨hK2, hKN, hNK64⟩ := hcondP
          let N := hiBV.toNat
          let M := N / K
          let mainN := M * K
          let tileVar := max x body'.maxVar + 1
          have hxt : x < tileVar := by dsimp [tileVar]; omega
          have hbt : body'.maxVar < tileVar := by dsimp [tileVar]; omega
          have hne_xt : (Loop.Ty.i64, x) ≠ (Loop.Ty.i64, tileVar) := by
            intro h; injection h with _ hh; omega
          have hmainLe : mainN ≤ N := by
            dsimp [mainN, M]; rw [Nat.mul_comm]; exact Nat.mul_div_le N K
          have hNLt : N < 2 ^ 64 := hiBV.isLt
          have hKLt : K < 2 ^ 64 := by omega
          have hmainLt : mainN < 2 ^ 64 := by omega
          have hmainToNat : (BitVec.ofNat 64 mainN).toNat = mainN := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmainLt]
          have hKToNat : (BitVec.ofNat 64 K).toNat = K := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKLt]
          let step1 (i : Nat) (t : Loop.St) : Loop.St :=
            body'.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))
          have hneedOrig : s.need (decide ((1#64 : BitVec 64).toNat ≠ 0 ∧ N + (1#64 : BitVec 64).toNat ≤ 2 ^ 64)) = s :=
            st_need_true s (decide_eq_true ⟨by decide, by show N + 1 ≤ 2 ^ 64; omega⟩)
          have hneedOuter : s.need (decide (K ≠ 0 ∧ mainN + K ≤ 2 ^ 64)) = s :=
            st_need_true s (decide_eq_true ⟨by omega, by omega⟩)
          let inner := Loop.Stmt.for_ x (.var tileVar) (.bin .add (.var tileVar) (.lit (BitVec.ofNat 64 K)))
            (.lit 1#64) body'
          let outerStep (j : Nat) (t : Loop.St) : Loop.St :=
            inner.exec inp (t.setVar (.i64, tileVar) (BitVec.ofNat 64 j))
          have hstep1_fresh : ∀ (i : Nat) (u : Loop.St) (val : BitVec 64),
              StEquiv (step1 i (u.setVar (.i64, tileVar) val)) ((step1 i u).setVar (.i64, tileVar) val) := by
            intro i u val
            dsimp [step1]
            exact (stmt_exec_congr inp body' (setVar_comm_equiv u hne_xt.symm val _)).trans
              (stmt_exec_fresh inp body' hbt _ val)
          have hloopK_fresh : ∀ (k idx : Nat) (u : Loop.St) (val : BitVec 64),
              StEquiv (Loop.loop step1 1 k idx (u.setVar (.i64, tileVar) val))
                ((Loop.loop step1 1 k idx u).setVar (.i64, tileVar) val) := by
            intro k
            induction k with
            | zero => intros; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
            | succ k ih =>
              intro idx u val
              simp only [Loop.loop]
              exact (loop_congr
                (fun i {_ _} hac => stmt_exec_congr inp body' (StEquiv.setVar hac (.i64, x) (BitVec.ofNat 64 i)))
                k 1 (idx + 1) (hstep1_fresh idx u val)).trans (ih (idx + 1) _ val)
          let Eq2 (a b : Loop.St) : Prop :=
            (∀ q, q ≠ (.i64, x) → q ≠ (.i64, tileVar) → a.vars.get q = b.vars.get q) ∧
              a.bufs = b.bufs ∧ a.ok = b.ok ∧ a.used = b.used
          have hstep1_pres_tile : ∀ (i : Nat) (u : Loop.St),
              (step1 i u).vars.get (.i64, tileVar) = u.vars.get (.i64, tileVar) := by
            intro i u
            let val := u.vars.get (.i64, tileVar)
            have selfSet : StEquiv u (u.setVar (.i64, tileVar) val) := by
              refine ⟨fun q => ?_, rfl, rfl, rfl⟩
              by_cases hq : q = (.i64, tileVar)
              · subst hq; simp [Loop.St.setVar, Loop.Env.get_set_same, val]
              · simp [Loop.St.setVar, Loop.Env.get_set_ne _ _ hq]
            have heq := (stmt_exec_congr inp body' (StEquiv.setVar selfSet (.i64, x) (BitVec.ofNat 64 i))).trans
              (hstep1_fresh i u val)
            simpa [step1, Loop.St.setVar, Loop.Env.get_set_same, val] using heq.1 (.i64, tileVar)
          have hloop1_pres_tile : ∀ (k idx : Nat) (u : Loop.St),
              (Loop.loop step1 1 k idx u).vars.get (.i64, tileVar) = u.vars.get (.i64, tileVar) := by
            intro k
            induction k with
            | zero => intros; rfl
            | succ k ih =>
              intro idx u
              simp only [Loop.loop]
              rw [ih (idx + 1) (step1 idx u), hstep1_pres_tile idx u]
          have hinnerStep : ∀ (j : Nat), j + K ≤ mainN → ∀ {t₁ t₂ : Loop.St},
              Eq2 t₁ t₂ →
              t₁.vars.get (.i64, x) = s.vars.get (.i64, x) →
              Eq2 (outerStep j t₁) (Loop.loop step1 1 K j t₂) ∧
                (outerStep j t₁).vars.get (.i64, x) = s.vars.get (.i64, x) := by
            intro j hjLe t₁ t₂ hEq2 hxGet
            have hjLt : j < 2 ^ 64 := by omega
            have hjK : j + K < 2 ^ 64 := by omega
            have hjToNat : (BitVec.ofNat 64 j).toNat = j := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjLt]
            have haddToNat : (BitVec.ofNat 64 j + BitVec.ofNat 64 K).toNat = j + K := by
              rw [BitVec.toNat_add, hjToNat, hKToNat, Nat.mod_eq_of_lt hjK]
            let t₁' := t₁.setVar (.i64, tileVar) (BitVec.ofNat 64 j)
            have ht₁'Tile : t₁'.vars.get (.i64, tileVar) = BitVec.ofNat 64 j := by
              dsimp [t₁', Loop.St.setVar]
              exact Loop.Env.get_set_same t₁.vars (.i64, tileVar) (BitVec.ofNat 64 j)
            have hgetX : t₁'.vars.get (.i64, x) = s.vars.get (.i64, x) := by
              dsimp [t₁', Loop.St.setVar]
              rw [Loop.Env.get_set_ne t₁.vars (v := (.i64, tileVar)) (BitVec.ofNat 64 j) hne_xt, hxGet]
            have h1ToNat : (1#64 : BitVec 64).toNat = 1 := by decide
            have h0ToNat : (0#64 : BitVec 64).toNat = 0 := by decide
            have hokEq : t₁'.need (decide (1 ≠ 0 ∧ (j + K) + 1 ≤ 2 ^ 64)) = t₁' :=
              st_need_true t₁' (decide_eq_true ⟨by decide, by omega⟩)
            have htripK : Loop.trip j (j + K) 1 = K := by
              rw [trip_unit_diff (by omega)]; omega
            have houterEval : outerStep j t₁ = (Loop.loop step1 1 K j t₁').setVar (.i64, x) (s.vars.get (.i64, x)) := by
              change inner.exec inp t₁' = _
              dsimp only [inner]
              simp only [Loop.Stmt.exec, Loop.Exp.eval, Loop.BinOp.eval, IntWidth.bits,
                show t₁'.vars.get (Loop.Ty.i64, tileVar) = BitVec.ofNat 64 j from ht₁'Tile,
                hjToNat, h1ToNat]
              change ((Loop.loop step1 1 (Loop.trip j (BitVec.ofNat 64 j + BitVec.ofNat 64 K).toNat 1) j
                (t₁'.need (decide (1 ≠ 0 ∧ (BitVec.ofNat 64 j + BitVec.ofNat 64 K).toNat + 1 ≤ 2 ^ 64)))).setVar
                (.i64, x) (t₁'.vars.get (.i64, x))) = _
              simp only [haddToNat, hokEq, hgetX, htripK]
            rw [houterEval]
            refine ⟨?_, Loop.Env.get_set_same _ (.i64, x) _⟩
            have hex12 : StEquivExcept (.i64, x) t₁' (t₂.setVar (.i64, tileVar) (BitVec.ofNat 64 j)) := by
              refine ⟨fun q hqx => ?_, hEq2.2.1, hEq2.2.2.1, hEq2.2.2.2⟩
              by_cases hqt : q = (.i64, tileVar)
              · subst hqt
                exact (Loop.Env.get_set_same t₁.vars (.i64, tileVar) (BitVec.ofNat 64 j)).trans
                  (Loop.Env.get_set_same t₂.vars (.i64, tileVar) (BitVec.ofNat 64 j)).symm
              · exact (Loop.Env.get_set_ne t₁.vars (v := (.i64, tileVar)) (BitVec.ofNat 64 j) hqt).trans
                  ((hEq2.1 q hqx hqt).trans
                    (Loop.Env.get_set_ne t₂.vars (v := (.i64, tileVar)) (BitVec.ofNat 64 j) hqt).symm)
            have hcg := loop_congr_except (x := x)
              (fun i {_ _} hac => stmt_exec_congr inp body' (hac.setVar_same (BitVec.ofNat 64 i)))
              K 1 j hex12
            have hfr := hloopK_fresh K j t₂ (BitVec.ofNat 64 j)
            refine ⟨fun q hqx hqt => ?_, hcg.2.1.trans hfr.2.1,
              hcg.2.2.1.trans hfr.2.2.1, hcg.2.2.2.trans hfr.2.2.2⟩
            have h1q : ((Loop.loop step1 1 K j t₁').setVar (.i64, x) (s.vars.get (.i64, x))).vars.get q =
                (Loop.loop step1 1 K j t₁').vars.get q :=
              Loop.Env.get_set_ne _ (v := (.i64, x)) _ hqx
            have h2q : ((Loop.loop step1 1 K j t₂).setVar (.i64, tileVar) (BitVec.ofNat 64 j)).vars.get q =
                (Loop.loop step1 1 K j t₂).vars.get q :=
              Loop.Env.get_set_ne _ (v := (.i64, tileVar)) _ hqt
            rw [h1q, hcg.1 q hqx, hfr.1 q, h2q]
          have houterLoop : ∀ (m idx : Nat) {t₁ t₂ : Loop.St},
              idx + m * K ≤ mainN →
              Eq2 t₁ t₂ →
              t₁.vars.get (.i64, x) = s.vars.get (.i64, x) →
              Eq2 (Loop.loop outerStep K m idx t₁)
                (Loop.loop (fun j t => Loop.loop step1 1 K j t) K m idx t₂) ∧
                (Loop.loop outerStep K m idx t₁).vars.get (.i64, x) = s.vars.get (.i64, x) := by
            intro m
            induction m with
            | zero => intros _ _ _ _ heq hx; exact ⟨heq, hx⟩
            | succ m ih =>
              intro idx t₁ t₂ hbound heq hx
              simp only [Loop.loop]
              have h1 := hinnerStep idx (by rw [Nat.succ_mul] at hbound; omega) heq hx
              exact ih (idx + K) (by rw [Nat.succ_mul] at hbound; omega) h1.1 h1.2
          let outer := Loop.Stmt.for_ tileVar (.lit 0#64) (.lit (BitVec.ofNat 64 mainN))
            (.lit (BitVec.ofNat 64 K)) inner
          let rem := Loop.Stmt.for_ x (.lit (BitVec.ofNat 64 mainN)) (.lit hiBV) (.lit 1#64) body'
          let superLoop := Loop.loop (fun j t => Loop.loop step1 1 K j t) K M 0 s
          have hsuperTile : superLoop.vars.get (.i64, tileVar) = s.vars.get (.i64, tileVar) := by
            dsimp [superLoop]
            have haux : ∀ (m idx : Nat) (u : Loop.St),
                (Loop.loop (fun j t => Loop.loop step1 1 K j t) K m idx u).vars.get (.i64, tileVar) =
                  u.vars.get (.i64, tileVar) := by
              intro m
              induction m with
              | zero => intros; rfl
              | succ m ih =>
                intro idx u
                simp only [Loop.loop]
                rw [ih (idx + K), hloop1_pres_tile K idx u]
            exact haux M 0 s
          have h0ToNat : (0#64 : BitVec 64).toNat = 0 := by decide
          have h1ToNat : (1#64 : BitVec 64).toNat = 1 := by decide
          have htripOuter : Loop.trip 0 mainN K = M := trip_mul_self M K (by omega)
          have houterExec : StEquivExcept (.i64, x) (outer.exec inp s) superLoop ∧
              (outer.exec inp s).vars.get (.i64, x) = s.vars.get (.i64, x) := by
            dsimp only [outer]
            simp only [Loop.Stmt.exec, Loop.Exp.eval, IntWidth.bits, h0ToNat, hmainToNat, hKToNat]
            rw [hneedOuter, htripOuter]
            obtain ⟨heq2, hxOut⟩ := houterLoop M 0 (t₁ := s) (t₂ := s)
              (show 0 + M * K ≤ mainN by rw [Nat.zero_add]; exact Nat.le_refl _) ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩ rfl
            refine ⟨⟨fun q hqx => ?_, heq2.2.1, heq2.2.2.1, heq2.2.2.2⟩, ?_⟩
            · by_cases hqt : q = (.i64, tileVar)
              · subst hqt
                exact (Loop.Env.get_set_same _ (.i64, tileVar) _).trans hsuperTile.symm
              · exact (Loop.Env.get_set_ne _ (v := (.i64, tileVar)) _ hqt).trans (heq2.1 q hqx hqt)
            · exact (Loop.Env.get_set_ne _ (v := (.i64, tileVar)) _ hne_xt).trans hxOut
          obtain ⟨hOutEx, hOutX⟩ := houterExec
          have hneedRem : (outer.exec inp s).need (decide (1 ≠ 0 ∧ N + 1 ≤ 2 ^ 64)) = outer.exec inp s :=
            st_need_true (outer.exec inp s) (decide_eq_true ⟨by decide, by omega⟩)
          have hneedOrig1 : s.need (decide (1 ≠ 0 ∧ N + 1 ≤ 2 ^ 64)) = s :=
            st_need_true s (decide_eq_true ⟨by decide, by omega⟩)
          have htripRem : Loop.trip mainN N 1 = N % K := by
            rw [trip_unit_diff hmainLe]
            have := Nat.div_add_mod N K
            dsimp [mainN, M]
            rw [Nat.mul_comm]
            omega
          have htripOrig : Loop.trip 0 N 1 = N := by
            rw [trip_unit_diff (Nat.zero_le N), Nat.sub_zero]
          have hhiEqN : (@BitVec.toNat 64 hiBV) = N := rfl
          have hseq : StEquiv (rem.exec inp (outer.exec inp s))
              ((Loop.Stmt.for_ x (.lit 0#64) (.lit hiBV) (.lit 1#64) body').exec inp s) := by
            dsimp only [rem]
            simp only [Loop.Stmt.exec, Loop.Exp.eval, IntWidth.bits, hmainToNat,
              h0ToNat, h1ToNat, hOutX]
            rw [hhiEqN, hneedRem, hneedOrig1, htripRem, htripOrig]
            change StEquiv
              ((Loop.loop step1 1 (N % K) mainN (outer.exec inp s)).setVar (.i64, x) (s.vars.get (.i64, x)))
              ((Loop.loop step1 1 N 0 s).setVar (.i64, x) (s.vars.get (.i64, x)))
            have hsm := loop_stripMine step1 1 K N 0 s
            simp only [Nat.mul_one, Nat.zero_add] at hsm
            rw [hsm]
            exact (loop_congr_except (x := x)
              (fun i {_ _} hac => stmt_exec_congr inp body' (hac.setVar_same (BitVec.ofNat 64 i)))
              (N % K) 1 mainN hOutEx).setVar_same (s.vars.get (.i64, x))
          by_cases hmod0 : (N % K == 0) = true
          · simp only [show (hiBV.toNat % K == 0) = true from hmod0, ↓reduceIte]
            have hmodEq0 : N % K = 0 := eq_of_beq hmod0
            have hremId : StEquiv (outer.exec inp s) (rem.exec inp (outer.exec inp s)) := by
              dsimp only [rem]
              simp only [Loop.Stmt.exec, Loop.Exp.eval, IntWidth.bits, hmainToNat,
                h1ToNat, hOutX]
              rw [hhiEqN, hneedRem, htripRem, hmodEq0]
              simp only [Loop.loop]
              refine ⟨fun q => ?_, rfl, rfl, rfl⟩
              by_cases hq : q = (.i64, x)
              · subst hq; simp [Loop.St.setVar, Loop.Env.get_set_same, hOutX]
              · simp [Loop.St.setVar, Loop.Env.get_set_ne _ _ hq]
            exact hremId.trans hseq
          · simp only [show (hiBV.toNat % K == 0) = false from Bool.eq_false_iff.mpr hmod0,
              Bool.false_eq_true, ↓reduceIte, Loop.Stmt.exec]
            exact hseq
      case neg => simp [hcond]; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
    · simp [h01]; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩

/-- **End-to-End `Loop.K.stripMine` Preservation Theorem**:
    Strip-mining any `Loop.K` kernel by factor `K` preserves its total observable denotation
    (`denote`), bounds validity (`inBounds`), and allocation footprint (`used`). -/
theorem k_stripMine_denote_eq (K : Nat) (k : Loop.K) (xs : List Loop.Arg) :
    (k.stripMine K).denote xs = k.denote xs ∧
      (k.stripMine K).inBounds xs = k.inBounds xs ∧
      (k.stripMine K).used xs = k.used xs := by
  have hstart : (k.stripMine K).start xs = k.start xs := rfl
  have hrun : StEquiv ((k.stripMine K).run xs) (k.run xs) := by
    unfold Loop.K.run Loop.K.stripMine
    dsimp only
    exact stmt_stripMine_equiv K (Loop.inputBuf xs) k.body (k.start xs)
  refine ⟨?_, hrun.2.2.1, hrun.2.2.2⟩
  unfold Loop.K.denote
  have hout : (k.stripMine K).out = k.out := rfl
  rw [hout]
  cases k.out with
  | word w e => simp [exp_eval_congr hrun.1 e]
  | buf _ | into _ => simp [hrun.2.1]

theorem stmt_stripMine_check (K : Nat) :
    ∀ (s : Loop.Stmt), s.check = true → (s.stripMine K).check = true
  | .seq a b, h => by
    simp only [Loop.Stmt.check, Bool.and_eq_true] at h
    simp [Loop.Stmt.stripMine, Loop.Stmt.check,
      stmt_stripMine_check K a h.1, stmt_stripMine_check K b h.2]
  | .ite c a b, h => by
    simp only [Loop.Stmt.check, Bool.and_eq_true] at h
    simp [Loop.Stmt.stripMine, Loop.Stmt.check,
      stmt_stripMine_check K a h.1, stmt_stripMine_check K b h.2]
  | .alloc buf sz body, h => by
    simp only [Loop.Stmt.check] at h
    simpa [Loop.Stmt.stripMine, Loop.Stmt.check] using stmt_stripMine_check K body h
  | .while_ fuel c body, h => by
    simp only [Loop.Stmt.check] at h
    simpa [Loop.Stmt.stripMine, Loop.Stmt.check] using stmt_stripMine_check K body h
  | .for_ x lo hi step body, h => by
    simp only [Loop.Stmt.check] at h
    have hb := stmt_stripMine_check K body h
    cases lo <;> cases hi <;> cases step <;>
      try (simpa [Loop.Stmt.stripMine, Loop.Stmt.check] using hb)
    simp only [Loop.Stmt.stripMine]
    split
    · split
      · split <;> simp [Loop.Stmt.check, hb]
      · simpa [Loop.Stmt.check] using hb
    · simpa [Loop.Stmt.check] using hb
  | .skip, h | .set .., h | .load .., h | .store .., h | .vset .., h
  | .vload .., h | .vstore .., h | .lane .., h | .count .., h => h

theorem stmt_stripMine_sources (K : Nat) (ps : List Loop.PTy) :
    ∀ (s : Loop.Stmt), s.sources ps = true → (s.stripMine K).sources ps = true
  | .seq a b, h => by
    simp only [Loop.Stmt.sources, Bool.and_eq_true] at h
    simp [Loop.Stmt.stripMine, Loop.Stmt.sources,
      stmt_stripMine_sources K ps a h.1, stmt_stripMine_sources K ps b h.2]
  | .ite c a b, h => by
    simp only [Loop.Stmt.sources, Bool.and_eq_true] at h
    simp [Loop.Stmt.stripMine, Loop.Stmt.sources,
      stmt_stripMine_sources K ps a h.1, stmt_stripMine_sources K ps b h.2]
  | .alloc buf sz body, h => by
    simp only [Loop.Stmt.sources] at h
    simpa [Loop.Stmt.stripMine, Loop.Stmt.sources] using stmt_stripMine_sources K ps body h
  | .while_ fuel c body, h => by
    simp only [Loop.Stmt.sources] at h
    simpa [Loop.Stmt.stripMine, Loop.Stmt.sources] using stmt_stripMine_sources K ps body h
  | .for_ x lo hi step body, h => by
    simp only [Loop.Stmt.sources] at h
    have hb := stmt_stripMine_sources K ps body h
    cases lo <;> cases hi <;> cases step <;>
      try (simpa [Loop.Stmt.stripMine, Loop.Stmt.sources] using hb)
    simp only [Loop.Stmt.stripMine]
    split
    · split
      · split <;> simp [Loop.Stmt.sources, hb]
      · simpa [Loop.Stmt.sources] using hb
    · simpa [Loop.Stmt.sources] using hb
  | .skip, h | .set .., h | .load .., h | .store .., h | .vset .., h
  | .vload .., h | .vstore .., h | .lane .., h | .count .., h => h

/-- `K.stripMine` preserves static `Loop.K.check` well-formedness. -/
theorem k_stripMine_check (K : Nat) (k : Loop.K) (hc : k.check = true) :
    (k.stripMine K).check = true := by
  simp only [Loop.K.check, Loop.K.stripMine, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨stmt_stripMine_check K k.body hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩,
    hc.2.1, stmt_stripMine_sources K k.params k.body hc.2.2⟩

/-- End-to-end `LLVMAst.execFn` lowering correctness for `Loop.lowerStripMined`: executing the
    lowered strip-mined `LLVMFn` returns `k.denote xs`. -/
theorem lowerStripMined_exec (A : Loop.Allocator) (K : Nat) (k : Loop.K)
    (hc : k.check = true) {xs : List Loop.Arg} {vals : List Backend.LLVMAst.LLVMVal}
    (ha : Loop.ArgsRep {} k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) {}) (ho : k.out.isInto = false := by rfl) :
    ∃ F v m', Loop.Returns A {} (k.denote xs) v m' ∧ ∀ f, F ≤ f →
      Backend.LLVMAst.execFn (Loop.lowerModule (k.stripMine K)) (Loop.lowerStripMined K k) vals f A.oracle =
        .returned (some v) := by
  have heq := k_stripMine_denote_eq K k xs
  have hb' : (k.stripMine K).inBounds xs = true := heq.2.1.trans hb
  have hr' : A.Room ((k.stripMine K).used xs) {} := by rwa [heq.2.2]
  obtain ⟨F, v, m', hret, hexec⟩ := Loop.lower_exec A (k.stripMine K) (k_stripMine_check K k hc) ha hb' hr' ho
  rw [heq.1] at hret
  exact ⟨F, v, m', hret, hexec⟩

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

/-- **`FALSE_GOAL` Refutation #4**: Running `execKWayRaw` at `K = 2` on a non-commutative custom
    operator (`acc ↦ acc * 3 + x`) WITHOUT `checkedKWay` diverges from the sequential fold (`10 ≠ 32`),
    whereas `checkedKWay` rejects it back to `K = 1` (`32 = 32`). -/
theorem false_goal_unchecked_kWayRaw_refuted :
    let nonCommOp := ReduceOp.custom ⟨fun acc x => acc * 3 + x⟩
    execKWayRaw nonCommOp 0 2 3 1 UInt64.ofNat ≠
      ((List.range 3).map UInt64.ofNat).foldl nonCommOp.eval 1 ∧
    execKWayRaw nonCommOp 0 (checkedKWay 3 nonCommOp {} 2) 3 1 UInt64.ofNat =
      ((List.range 3).map UInt64.ofNat).foldl nonCommOp.eval 1 :=
  ⟨by decide, by decide⟩

end LeanNative.Dataflow
