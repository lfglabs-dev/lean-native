import LeanNative.Dataflow.AffineNest
import LeanNative.Proofs.Dataflow.TiledMatmulSoundness

/-!
# Soundness of N-Dimensional Affine Bounds Hoisting, Strip-Mining, Interchange & Tiling
(`LeanNative.Proofs.Dataflow.AffineNestSoundness`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) certifying:
1. **Sharpness & Soundness of N-D Affine Bounds Hoisting (`checkBounds_iff`, `check2D_iff`)** and
   **Wraparound-Free `UInt64` Room Checking (`checkBoundsU64_eq`, `checkBoundsU64_noWrap`,
   `check2DU64_noWrap`)**.
2. **Exact Fixed-Width Strip-Mining (`stripCoverage`, `stripMine_sound`)** without algebraic laws,
   **2D Loop Interchange (`interchange2D_sound`)**, and **N-D Permutation Tiling
   (`tiledCart_perm`, `planFold_sound`, `evalGatedTilePlan_eq_boxOrder`, `tile2D_sound`)** under
   `RightComm` / `CommMonoidLaw`.
3. **End-to-End Consumer & `CertifiedGate` Soundness**:
   - `evalTiledBuffer2D_eq_ref` & `evalGatedBuffer2D_eq_ref` (exact `Option UInt64` agreement with
     per-iteration bounds-checked `refBuffer2D?`, including out-of-bounds `none` equivalence!),
   - `gemmMatrixGated_eq_ref` & `evalFlatGemmU64_eq_ref` (exact agreement with `TiledMatmul.matmulRef`
     for **every** untrusted `candK : TilePlan`).
4. **Two-Sided `FALSE_GOAL` Regressions & Hypothesis Counterexamples**:
   - `false_goal_wrappingU64Guard_unsound` (modular `2^64` multiplication wraparound),
   - `false_goal_stripRemainderDrop_unsound` (non-divisible tail drop rejected by `planOk`/`tileGate`),
   - `false_goal_nonCommInterchange_refuted` & `false_goal_nonCommTile2D_refuted` (`AffineU64.comp`
     satisfies `MonoidLaw` yet refutes loop interchange and 2D tiling without commutativity).
-/

namespace LeanNative.Dataflow

/-! ## 1. Sharp N-Dimensional & Wraparound-Free `UInt64` Affine Bounds Hoisting -/

private theorem inBox_of_nonempty :
    ∀ (ds : Dims), ds.any (·.2 == 0) = false →
      InBox ds (ds.map fun p => p.2 - 1)
  | [], _ => trivial
  | (_, n) :: ds, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hn : n - 1 < n := by omega
    exact ⟨hn, inBox_of_nonempty ds h.2⟩

private theorem dot_corner_eq_reach :
    ∀ (ds : Dims), dot ds (ds.map fun p => p.2 - 1) = reach ds
  | [] => rfl
  | (s, n) :: ds => by
    simp only [List.map_cons, dot, reach, dot_corner_eq_reach ds]

private theorem no_inBox_of_any_zero :
    ∀ (ds : Dims) (is : List Nat), ds.any (·.2 == 0) = true → ¬ InBox ds is
  | [], _, h => by simp at h
  | (_, _) :: _, [], _ => fun h => h
  | (_, _) :: ds, i :: is, h => by
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rintro ⟨hi, hrest⟩
    rcases h with rfl | hds
    · exact Nat.not_lt_zero i hi
    · exact no_inBox_of_any_zero ds is hds hrest

private theorem dot_le_reach :
    ∀ (ds : Dims) (is : List Nat), InBox ds is → dot ds is ≤ reach ds
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | (s, n) :: ds, i :: is, ⟨hi, hrest⟩ => by
    simp only [dot, reach]
    have h1 : s * i ≤ s * (n - 1) := Nat.mul_le_mul_left s (by omega)
    have h2 := dot_le_reach ds is hrest
    omega

/-- **Sharp N-D Affine Bounds Theorem**: `checkBounds base ds len = true` holds **if and only if**
every point `is` inside `∏ₖ [0, nₖ)` satisfies `base + dot ds is < len`. -/
theorem checkBounds_iff (base : Nat) (ds : Dims) (len : Nat) :
    checkBounds base ds len = true ↔ ∀ is, InBox ds is → base + dot ds is < len := by
  unfold checkBounds
  cases hZero : ds.any (·.2 == 0)
  · simp only [Bool.false_or, decide_eq_true_eq]
    constructor
    · intro hlt is hin
      have hle := dot_le_reach ds is hin
      omega
    · intro hall
      have hin := inBox_of_nonempty ds hZero
      have hlt := hall _ hin
      rwa [dot_corner_eq_reach] at hlt
  · simp only [Bool.true_or, true_iff]
    intro is hin
    exact False.elim (no_inBox_of_any_zero ds is hZero hin)

/-- **Sharp 2D Affine Bounds Corollary**: `x.checkNat M N len = true` iff every `(i, j) ∈ [0, M) × [0, N)`
satisfies `x.idxNat i j < len`. -/
theorem check2D_iff (x : AffineIdx2D) (M N len : Nat) :
    x.checkNat M N len = true ↔ ∀ i < M, ∀ j < N, x.idxNat i j < len := by
  unfold AffineIdx2D.checkNat
  rw [checkBounds_iff]
  constructor
  · intro h i hi j hj
    have hpt := h [i, j] ⟨hi, hj, trivial⟩
    simpa [AffineIdx2D.idxNat, dot, Nat.add_assoc] using hpt
  · intro h is hin
    rcases is with _ | ⟨i, _ | ⟨j, _ | _⟩⟩
    · exact False.elim hin
    · exact False.elim hin.2
    · obtain ⟨hi, hj, _⟩ := hin
      have hpt := h i hi j hj
      simpa [AffineIdx2D.idxNat, dot, Nat.add_assoc] using hpt
    · exact False.elim hin.2.2

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem u64_mul_noWrap {a b : UInt64} (h : a.toNat * b.toNat < UInt64.size) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

private theorem u64_add_noWrap {a b : UInt64} (h : a.toNat + b.toNat < UInt64.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem dimsOfU64_cons (s n : UInt64) (ds : DimsU64) :
    dimsOfU64 ((s, n) :: ds) = (s.toNat, n.toNat) :: dimsOfU64 ds := rfl

private theorem fitsU64_iff_reach_le :
    ∀ (ds : DimsU64), ds.any (·.2 == 0) = false →
      ∀ (room : UInt64), fitsU64 ds room = true ↔ reach (dimsOfU64 ds) ≤ room.toNat
  | [], _, _ => by simp [fitsU64, dimsOfU64, reach]
  | (s, n) :: ds, hne, room => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne
    obtain ⟨hn0, hds⟩ := hne
    have hnPos : 1 ≤ n.toNat := by
      cases h : n.toNat with
      | zero => exact absurd (u64_eq_of_toNat_eq h) hn0
      | succ _ => omega
    have hOneNat : (1 : UInt64).toNat = 1 := rfl
    have hnm1 : (n - (1 : UInt64)).toNat = n.toNat - 1 := by
      rw [u64_sub_toNat (by rw [hOneNat]; exact hnPos), hOneNat]
    rw [dimsOfU64_cons]
    simp only [fitsU64, reach]
    by_cases hs : s == 0
    · have hsEq : s = 0 := beq_iff_eq.mp hs
      subst hsEq
      simp only [beq_self_eq_true, ↓reduceIte, UInt64.zero_mul, UInt64.sub_zero, Bool.true_and,
        UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
      exact fitsU64_iff_reach_le ds hds room
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hsPos : 0 < s.toNat := by
        cases h : s.toNat with
        | zero => exact absurd (beq_iff_eq.mpr (u64_eq_of_toNat_eq h)) hs
        | succ _ => omega
      have hDivIff : (n - (1 : UInt64) ≤ room / s) ↔ s.toNat * (n.toNat - 1) ≤ room.toNat := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, hnm1, Nat.le_div_iff_mul_le hsPos, Nat.mul_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hmulLe : s.toNat * (n.toNat - 1) ≤ room.toNat := hDivIff.mp h1
        have hmulLt : s.toNat * (n.toNat - 1) < UInt64.size :=
          Nat.lt_of_le_of_lt hmulLe room.toNat_lt_size
        have hmulNat : (s * (n - (1 : UInt64))).toNat = s.toNat * (n.toNat - 1) := by
          rw [u64_mul_noWrap (by rwa [hnm1]), hnm1]
        have hremNat : (room - s * (n - (1 : UInt64))).toNat = room.toNat - s.toNat * (n.toNat - 1) := by
          rw [u64_sub_toNat (by omega), hmulNat]
        have hrest := (fitsU64_iff_reach_le ds hds _).mp h2
        rw [hremNat] at hrest
        omega
      · intro hle
        have hmulLe : s.toNat * (n.toNat - 1) ≤ room.toNat := by omega
        have h1 : n - (1 : UInt64) ≤ room / s := hDivIff.mpr hmulLe
        have hmulLt : s.toNat * (n.toNat - 1) < UInt64.size :=
          Nat.lt_of_le_of_lt hmulLe room.toNat_lt_size
        have hmulNat : (s * (n - (1 : UInt64))).toNat = s.toNat * (n.toNat - 1) := by
          rw [u64_mul_noWrap (by rwa [hnm1]), hnm1]
        have hremNat : (room - s * (n - (1 : UInt64))).toNat = room.toNat - s.toNat * (n.toNat - 1) := by
          rw [u64_sub_toNat (by omega), hmulNat]
        refine ⟨h1, (fitsU64_iff_reach_le ds hds _).mpr ?_⟩
        rw [hremNat]; omega

private theorem any_zero_dimsOfU64 :
    ∀ (ds : DimsU64), (dimsOfU64 ds).any (·.2 == 0) = ds.any (·.2 == 0)
  | [] => rfl
  | (s, n) :: rest => by
    rw [dimsOfU64_cons]
    simp only [List.any_cons, any_zero_dimsOfU64 rest]
    have hEq : (n.toNat == 0) = (n == 0) := by
      cases hn : (n == 0)
      · apply beq_eq_false_iff_ne.mpr
        intro h0
        exact (beq_eq_false_iff_ne.mp hn) (u64_eq_of_toNat_eq h0)
      · rw [beq_iff_eq.mp hn]; rfl
    rw [hEq]

/-- **`UInt64` ↔ `Nat` Exact Bounds Equivalence**: `checkBoundsU64` agrees identically with the
mathematical `Nat` guard `checkBounds` across **all** `UInt64` strides, extents, bases, and lengths. -/
theorem checkBoundsU64_eq (base : UInt64) (ds : DimsU64) (len : UInt64) :
    checkBoundsU64 base ds len = checkBounds base.toNat (dimsOfU64 ds) len.toNat := by
  unfold checkBoundsU64 checkBounds
  rw [any_zero_dimsOfU64]
  cases hZero : ds.any (·.2 == 0)
  · simp only [Bool.false_or]
    by_cases hbl : base < len
    · have hblNat : base.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hbl
      have hOneNat : (1 : UInt64).toNat = 1 := rfl
      have hroom : (len - (1 : UInt64) - base).toNat = len.toNat - 1 - base.toNat := by
        have h1 : (len - (1 : UInt64)).toNat = len.toNat - 1 := by
          rw [u64_sub_toNat (by rw [hOneNat]; omega), hOneNat]
        rw [u64_sub_toNat (by omega), h1]
      simp only [hbl, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [fitsU64_iff_reach_le ds hZero, hroom, decide_eq_true_eq]
      omega
    · have hblNat : ¬ (base.toNat < len.toNat) := fun h => hbl (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [hbl, decide_false, Bool.false_and, Bool.false_eq, decide_eq_false_iff_not]
      omega
  · rfl

private theorem dotU64_noWrap :
    ∀ (ds : DimsU64) (is : List UInt64),
      InBox (dimsOfU64 ds) (is.map UInt64.toNat) →
      reach (dimsOfU64 ds) < UInt64.size →
      (dotU64 ds is).toNat = dot (dimsOfU64 ds) (is.map UInt64.toNat)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | (s, n) :: ds, i :: is, hin, hreach => by
    rw [dimsOfU64_cons] at hin hreach ⊢
    obtain ⟨hi, hrest⟩ := hin
    simp only [reach] at hreach
    simp only [dotU64, List.map_cons, dot]
    have hsiLe : s.toNat * i.toNat ≤ s.toNat * (n.toNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have hdotLe : dot (dimsOfU64 ds) (is.map UInt64.toNat) ≤ reach (dimsOfU64 ds) :=
      dot_le_reach _ _ hrest
    have hih := dotU64_noWrap ds is hrest (by omega)
    have hmul : (s * i).toNat = s.toNat * i.toNat := u64_mul_noWrap (by omega)
    rw [u64_add_noWrap (by rw [hmul, hih]; omega), hmul, hih]

/-- **Wraparound-Free `UInt64` Address Theorem**: whenever `checkBoundsU64 base ds len = true` and
`is` lies in `ds`, `base + dotU64 ds is` evaluates with **zero `2^64` wraparound** and stays `< len`. -/
theorem checkBoundsU64_noWrap {base len : UInt64} {ds : DimsU64} {is : List UInt64}
    (hok : checkBoundsU64 base ds len = true)
    (hin : InBox (dimsOfU64 ds) (is.map UInt64.toNat)) :
    (base + dotU64 ds is).toNat = base.toNat + dot (dimsOfU64 ds) (is.map UInt64.toNat) ∧
    base + dotU64 ds is < len := by
  rw [checkBoundsU64_eq] at hok
  have hlt : base.toNat + dot (dimsOfU64 ds) (is.map UInt64.toNat) < len.toNat :=
    (checkBounds_iff _ _ _).mp hok _ hin
  have hZeroFalse : (dimsOfU64 ds).any (·.2 == 0) = false := by
    cases hz : (dimsOfU64 ds).any (·.2 == 0)
    · rfl
    · exact False.elim (no_inBox_of_any_zero _ _ hz hin)
  have hreachLt : base.toNat + reach (dimsOfU64 ds) < len.toNat := by
    unfold checkBounds at hok
    simpa [hZeroFalse] using hok
  have hlenSz : len.toNat < UInt64.size := len.toNat_lt_size
  have hdot := dotU64_noWrap ds is hin (by omega)
  have hadd : (base + dotU64 ds is).toNat = base.toNat + dot (dimsOfU64 ds) (is.map UInt64.toNat) := by
    rw [u64_add_noWrap (by rw [hdot]; omega), hdot]
  exact ⟨hadd, UInt64.lt_iff_toNat_lt.mpr (by rw [hadd]; exact hlt)⟩

/-- **2D Wraparound-Free `UInt64` Corollary**: `x.checkU64 M N len = true` guarantees wraparound-free
`x.idxU64 i j` evaluation and `x.idxU64 i j < len` for all `i < M, j < N`. -/
theorem check2DU64_noWrap {x : AffineIdx2D} {M N len i j : UInt64}
    (hok : x.checkU64 M N len = true) (hi : i < M) (hj : j < N) :
    (x.idxU64 i j).toNat = x.idxNat i.toNat j.toNat ∧ x.idxU64 i j < len := by
  have hin : InBox (dimsOfU64 (x.dimsU64 M N)) ([i, j].map UInt64.toNat) :=
    ⟨UInt64.lt_iff_toNat_lt.mp hi, UInt64.lt_iff_toNat_lt.mp hj, trivial⟩
  obtain ⟨hNat, hLt⟩ := checkBoundsU64_noWrap hok hin
  have hEqU64 : x.base + dotU64 (x.dimsU64 M N) [i, j] = x.idxU64 i j := by
    simp [AffineIdx2D.dimsU64, dotU64, AffineIdx2D.idxU64]
  rw [hEqU64] at hNat hLt
  refine ⟨?_, hLt⟩
  simpa [AffineIdx2D.dimsU64, dimsOfU64, dot, AffineIdx2D.idxNat] using hNat

/-! ## 2. Fixed-Width Strip-Mining, 2D Interchange & N-D Permutation Tiling -/

private theorem range'_append_contiguous (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have h := List.range'_append (s := a) (step := 1) (m := b - a) (n := c - b)
  simp only [Nat.one_mul, show a + (b - a) = b by omega,
    show b - a + (c - b) = c - a by omega] at h
  exact h

private theorem stripBounds_prefix (B N : Nat) (hB : 1 ≤ B) :
    ∀ (t : Nat),
      ((List.range t).map fun k => (k * B, min N ((k + 1) * B))).flatMap rangeChunk =
        List.range (min N (t * B))
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.map_append, List.flatMap_append, stripBounds_prefix B N hB t]
    simp only [List.map_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      rangeChunk, List.range_eq_range']
    by_cases hle : N ≤ t * B
    · have hmin1 : min N (t * B) = N := Nat.min_eq_left hle
      have hmin2 : min N ((t + 1) * B) = N := Nat.min_eq_left (by rw [Nat.succ_mul]; omega)
      have hsub : N - t * B = 0 := by omega
      simp [hmin1, hmin2, hsub]
    · have hmin1 : min N (t * B) = t * B := Nat.min_eq_right (by omega)
      have hle2 : t * B ≤ min N ((t + 1) * B) := by
        apply Nat.le_min.mpr
        exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
      have hjoin := range'_append_contiguous 0 (t * B) (min N ((t + 1) * B)) (Nat.zero_le _) hle2
      simp only [Nat.sub_zero] at hjoin
      rw [hmin1, hjoin]

/-- **Fixed-Width Strip Coverage**: for every tile width `B ≥ 1` and trip count `N` (including
non-divisible `N % B ≠ 0` and `N = 0`), `stripBounds B N` partitions `[0, N)` exactly. -/
theorem stripCoverage (B N : Nat) (hB : 1 ≤ B) :
    (stripBounds B N).flatMap rangeChunk = List.range N := by
  unfold stripBounds
  rw [stripBounds_prefix B N hB ((N + B - 1) / B)]
  have hge : N ≤ ((N + B - 1) / B) * B := by
    have hdiv := Nat.div_add_mod (N + B - 1) B
    have hmod := Nat.mod_lt (N + B - 1) hB
    rw [Nat.mul_comm]
    omega
  rw [Nat.min_eq_left hge]

/-- **Order-Preserving 1D Strip-Mining Soundness** (requires **no algebraic law** on `step`):
`stripMineFold B N step init = (List.range N).foldl step init` for every `B ≥ 1`. -/
theorem stripMine_sound {β : Type} (B N : Nat) (hB : 1 ≤ B) (step : β → Nat → β) (init : β) :
    stripMineFold B N step init = (List.range N).foldl step init := by
  unfold stripMineFold
  rw [← List.foldl_flatMap, stripCoverage B N hB]

/-- Right-commutativity of a fold step `step (step z a) b = step (step z b) a` (weaker than a full
`CommMonoidLaw`, covering in-place commuting updates on arbitrary state `β`). -/
def RightComm {β ι : Type} (step : β → ι → β) : Prop :=
  ∀ z a b, step (step z a) b = step (step z b) a

theorem commMonoid_rightComm {α : Type} {op : α → α → α} {e : α} {ι : Type}
    (law : CommMonoidLaw op e) (f : ι → α) :
    RightComm (fun acc x => op acc (f x)) := by
  intro z a b
  dsimp only
  rw [law.assoc, law.comm (f a) (f b), ← law.assoc]

private theorem foldl_perm_of_rightComm {β ι : Type} {step : β → ι → β}
    (hc : RightComm step) :
    ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ → ∀ (z : β), l₁.foldl step z = l₂.foldl step z := by
  intro l₁ l₂ hp
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih => intro z; exact ih (step z x)
  | swap x y _ => intro z; simp only [List.foldl_cons, hc z y x]
  | trans _ _ ih₁ ih₂ => intro z; exact (ih₁ z).trans (ih₂ z)

private theorem flatMap_singleton_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.flatMap (fun x => [f x]) = xs.map f
  | [] => rfl
  | x :: xs => congrArg (f x :: ·) (flatMap_singleton_map f xs)

private theorem flatten_map_eq_flatMap {α β : Type} (f : α → List β) :
    ∀ (xs : List α), (xs.map f).flatten = xs.flatMap f
  | [] => rfl
  | x :: xs => congrArg (f x ++ ·) (flatten_map_eq_flatMap f xs)

private theorem flatMap_map_eq {α β γ : Type} (f : α → β) (g : β → List γ) :
    ∀ (xs : List α), (xs.map f).flatMap g = xs.flatMap (fun x => g (f x))
  | [] => rfl
  | x :: xs => congrArg (g (f x) ++ ·) (flatMap_map_eq f g xs)

private theorem flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) :
    ∀ (xs : List α), (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g)
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.flatMap_append, flatMap_flatMap_eq f g xs]

private theorem flatMap_flatten_eq {α β : Type} (g : α → List β) :
    ∀ (xss : List (List α)), xss.flatten.flatMap g = xss.flatMap (fun xs => xs.flatMap g)
  | [] => rfl
  | xs :: xss => by
    simp only [List.flatten_cons, List.flatMap_cons, List.flatMap_append, flatMap_flatten_eq g xss]

private theorem perm_middle_four {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have h1 : ((a ++ b) ++ (c ++ d)).Perm (a ++ (b ++ (c ++ d))) := by simp [List.append_assoc]
  have h2 : (b ++ (c ++ d)).Perm (c ++ (b ++ d)) := by
    rw [show b ++ (c ++ d) = (b ++ c) ++ d from (List.append_assoc b c d).symm,
        show c ++ (b ++ d) = (c ++ b) ++ d from (List.append_assoc c b d).symm]
    exact List.perm_append_comm.append_right d
  have h3 : (a ++ (c ++ (b ++ d))).Perm ((a ++ c) ++ (b ++ d)) := by simp [List.append_assoc]
  exact h1.trans ((h2.append_left a).trans h3)

private theorem flatMap_append_perm {α γ : Type} (g h : α → List γ) :
    ∀ (xs : List α),
      (xs.flatMap fun x => g x ++ h x).Perm (xs.flatMap g ++ xs.flatMap h)
  | [] => List.Perm.refl []
  | x :: xs =>
    ((flatMap_append_perm g h xs).append_left (g x ++ h x)).trans
      (perm_middle_four (g x) (h x) (xs.flatMap g) (xs.flatMap h))

private theorem flatMap_empty_nil {α γ : Type} :
    ∀ (ys : List α), (ys.flatMap fun _ => ([] : List γ)) = []
  | [] => rfl
  | _ :: tl => flatMap_empty_nil tl

private theorem flatMap_swap_perm {α β γ : Type} (f : α → β → List γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.flatMap fun x => ys.flatMap (f x)).Perm
        (ys.flatMap fun y => xs.flatMap fun x => f x y)
  | [], ys => by
    simp only [List.flatMap_nil, flatMap_empty_nil]
    exact List.Perm.refl []
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    exact ((flatMap_swap_perm f xs ys).append_left (ys.flatMap (f x))).trans
      (flatMap_append_perm (f x) (fun y => xs.flatMap fun x' => f x' y) ys).symm

private theorem perm_flatMap_left {α β : Type} (g : α → List β) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
  intro l₁ l₂ hp
  induction hp with
  | nil => exact List.Perm.refl []
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (g x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right (l.flatMap g)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_flatMap_right {α β : Type} {f g : α → List β}
    (hfg : ∀ x, (f x).Perm (g x)) :
    ∀ (l : List α), (l.flatMap f).Perm (l.flatMap g)
  | [] => List.Perm.refl []
  | x :: xs => by
    simp only [List.flatMap_cons]
    exact (hfg x).append (perm_flatMap_right hfg xs)

private theorem perm_flatMap_congr {α β : Type} {f g : α → List β}
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (hfg : ∀ x, (f x).Perm (g x)) :
    (l₁.flatMap f).Perm (l₂.flatMap g) :=
  (perm_flatMap_right hfg l₁).trans (perm_flatMap_left g hp)

/-- **N-Dimensional Tiling Permutation Theorem**: for every dimension count and every per-axis
strip list `css`, `tiledCart css` is a permutation of the untiled lexicographic `cart (css.map List.flatten)`. -/
theorem tiledCart_perm {α : Type} :
    ∀ (css : List (List (List α))),
      (tiledCart css).Perm (cart (css.map List.flatten))
  | [] => List.Perm.refl [[]]
  | strips :: rest => by
    show ((cart (strips :: rest)).flatMap cart).Perm (cart ((strips :: rest).map List.flatten))
    simp only [cart, List.map_cons]
    rw [flatMap_flatMap_eq]
    have hInnerEq :
        (strips.flatMap fun s => ((cart rest).map (s :: ·)).flatMap cart) =
          strips.flatMap fun s => (cart rest).flatMap fun ts => cart (s :: ts) := by
      congr 1; funext s
      exact flatMap_map_eq (s :: ·) cart (cart rest)
    rw [hInnerEq]
    have hStep1 :
        (strips.flatMap fun s => (cart rest).flatMap fun ts => cart (s :: ts)).Perm
          (strips.flatMap fun s => s.flatMap fun x => (tiledCart rest).map (x :: ·)) := by
      refine perm_flatMap_congr (List.Perm.refl strips) fun s => ?_
      simp only [cart]
      have hSwap := flatMap_swap_perm (fun ts x => (cart ts).map (x :: ·)) (cart rest) s
      refine hSwap.trans (perm_flatMap_congr (List.Perm.refl s) fun x => ?_)
      unfold tiledCart
      rw [List.map_flatMap]
    rw [← flatMap_flatten_eq (fun x => (tiledCart rest).map (x :: ·)) strips] at hStep1
    refine hStep1.trans (perm_flatMap_congr (List.Perm.refl strips.flatten) fun x => ?_)
    exact (tiledCart_perm rest).map (x :: ·)

private theorem planOk_flatten :
    ∀ {ns : List Nat} {p : TilePlan}, planOk ns p = true →
      p.map List.flatten = ns.map List.range
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [planOk] at h
  | _ :: _, [], h => by simp [planOk] at h
  | n :: ns, strips :: rest, h => by
    simp only [planOk, coversAxis, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, h.1, planOk_flatten h.2]

private theorem planOk_untiled : ∀ (ns : List Nat), planOk ns (untiledPlan ns) = true
  | [] => rfl
  | n :: tl => by
    change (coversAxis n [List.range n] && planOk tl (untiledPlan tl)) = true
    simp [coversAxis, planOk_untiled tl]

/-- **Certified N-D `TilePlan` Soundness**: whenever `planOk ns p = true` and `step` is
right-commutative (`RightComm step`), executing `evalTilePlan p step init` equals the canonical
lexicographic `boxOrder ns` fold. -/
theorem planFold_sound {β : Type} {step : β → List Nat → β} (hc : RightComm step)
    {ns : List Nat} {p : TilePlan} (hok : planOk ns p = true) (init : β) :
    evalTilePlan p step init = (boxOrder ns).foldl step init := by
  unfold evalTilePlan boxOrder
  rw [← planOk_flatten hok]
  exact foldl_perm_of_rightComm hc (tiledCart_perm p) init

/-- **Witness-Bounded `CertifiedGate` Soundness for `tileGate`**: for **every** untrusted proposal
`cand : TilePlan` (whether valid, malformed, or exceeding `budget`), `evalGatedTilePlan` evaluates
to `(boxOrder ns).foldl step init` under `RightComm step`. -/
theorem evalGatedTilePlan_eq_boxOrder {β : Type} {step : β → List Nat → β} (hc : RightComm step)
    (ns : List Nat) (budget : Nat) (cand : TilePlan) (init : β) :
    evalGatedTilePlan ns budget cand step init = (boxOrder ns).foldl step init := by
  unfold evalGatedTilePlan Transform.CertifiedGate.withFallback Transform.CertifiedGate.evalGate
  dsimp only [tileGate]
  by_cases hb : tilePlanSize cand > budget
  · simp only [hb, ↓reduceIte, Option.getD_none]
    exact planFold_sound hc (planOk_untiled ns) init
  · simp only [hb, ↓reduceIte]
    by_cases hchk : (cand == cand && planOk ns cand) = true
    · simp only [hchk, ↓reduceIte, Option.getD_some]
      simp only [Bool.and_eq_true] at hchk
      exact planFold_sound hc hchk.2 init
    · have hFalse : (cand == cand && planOk ns cand) = false := Bool.eq_false_iff.mpr hchk
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      exact planFold_sound hc (planOk_untiled ns) init

/-- **Canonical Fixed-Width `TilePlan` Validity**: `canonicalTilePlan bs ns` passes `planOk ns`
whenever `bs.length = ns.length`. -/
theorem canonicalTilePlan_ok :
    ∀ {bs ns : List Nat}, bs.length = ns.length →
      planOk ns (canonicalTilePlan bs ns) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: bs, n :: ns, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    let w := if b == 0 then 1 else b
    have hw : 1 ≤ w := by
      dsimp only [w]
      by_cases hb0 : b == 0
      · simp [hb0]
      · have hne : b ≠ 0 := fun hEq => hb0 (beq_iff_eq.mpr hEq)
        simp [hb0]; omega
    change (coversAxis n ((stripBounds w n).map rangeChunk) &&
      planOk ns (canonicalTilePlan bs ns)) = true
    rw [Bool.and_eq_true]
    refine ⟨?_, canonicalTilePlan_ok h⟩
    unfold coversAxis
    rw [beq_iff_eq, flatten_map_eq_flatMap, stripCoverage w n hw]

/-- **2D Loop Interchange Soundness**: under `CommMonoidLaw op e`, interchanging row and column
loops `interchange2DFold M N op init f = rowMajorFold M N op init f`. -/
theorem interchange2D_sound {α : Type} {op : α → α → α} {e : α}
    (law : CommMonoidLaw op e) (M N : Nat) (init : α) (f : Nat → Nat → α) :
    interchange2DFold M N op init f = rowMajorFold M N op init f := by
  let step : α → Nat × Nat → α := fun acc p => op acc (f p.1 p.2)
  have hc : RightComm step := commMonoid_rightComm law (fun p : Nat × Nat => f p.1 p.2)
  have hRow : rowMajorFold M N op init f =
      ((List.range M).flatMap fun i => (List.range N).map fun j => (i, j)).foldl step init := by
    unfold rowMajorFold
    rw [List.foldl_flatMap]
    congr 1; funext acc i
    rw [List.foldl_map]
  have hCol : interchange2DFold M N op init f =
      ((List.range N).flatMap fun j => (List.range M).map fun i => (i, j)).foldl step init := by
    unfold interchange2DFold
    rw [List.foldl_flatMap]
    congr 1; funext acc j
    rw [List.foldl_map]
  rw [hCol, hRow]
  have hPerm := flatMap_swap_perm (fun j i => [(i, j)]) (List.range N) (List.range M)
  have hL : ((List.range N).flatMap fun j => (List.range M).flatMap fun i => [(i, j)]) =
      ((List.range N).flatMap fun j => (List.range M).map fun i => (i, j)) := by
    congr 1; funext j; exact flatMap_singleton_map (fun i => (i, j)) (List.range M)
  have hR : ((List.range M).flatMap fun i => (List.range N).flatMap fun j => [(i, j)]) =
      ((List.range M).flatMap fun i => (List.range N).map fun j => (i, j)) := by
    congr 1; funext i; exact flatMap_singleton_map (fun j => (i, j)) (List.range N)
  rw [hL, hR] at hPerm
  exact foldl_perm_of_rightComm hc hPerm init

private theorem boxOrder2_foldl_eq {α : Type} (M N : Nat) (op : α → α → α) (init : α)
    (f : Nat → Nat → α) :
    let step : α → List Nat → α := fun acc coords =>
      match coords with
      | [i, j] => op acc (f i j)
      | _ => acc
    (boxOrder [M, N]).foldl step init = rowMajorFold M N op init f := by
  intro step
  unfold boxOrder rowMajorFold
  simp only [List.map_cons, List.map_nil, cart, List.foldl_flatMap]
  congr 1; funext acc i
  rw [flatMap_singleton_map (fun j => [j]) (List.range N), List.map_map, List.foldl_map]
  rfl

/-- **2D Rectangular Cache/Register Tiling Soundness**: for all tile sizes `BM ≥ 1, BN ≥ 1` and
extents `M, N` (including non-multiples), `tile2DFold BM BN M N op init f = rowMajorFold M N op init f`
under `CommMonoidLaw op e`. -/
theorem tile2D_sound {α : Type} {op : α → α → α} {e : α}
    (law : CommMonoidLaw op e) {BM BN : Nat} (hM : 1 ≤ BM) (hN : 1 ≤ BN)
    (M N : Nat) (init : α) (f : Nat → Nat → α) :
    tile2DFold BM BN M N op init f = rowMajorFold M N op init f := by
  let p : TilePlan := [(stripBounds BM M).map rangeChunk, (stripBounds BN N).map rangeChunk]
  have hok : planOk [M, N] p = true := by
    simp only [p, planOk, coversAxis, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_, trivial⟩
    · rw [flatten_map_eq_flatMap, stripCoverage BM M hM]
    · rw [flatten_map_eq_flatMap, stripCoverage BN N hN]
  let step : α → List Nat → α := fun acc coords =>
    match coords with
    | [i, j] => op acc (f i j)
    | _ => acc
  have hc : RightComm step := by
    intro z a b
    rcases a with _ | ⟨ia, _ | ⟨ja, _ | _⟩⟩ <;>
      rcases b with _ | ⟨ib, _ | ⟨jb, _ | _⟩⟩ <;>
      simp only [step]
    rw [law.assoc, law.comm (f ia ja) (f ib jb), ← law.assoc]
  have hTileEq : tile2DFold BM BN M N op init f = evalTilePlan p step init := by
    unfold tile2DFold evalTilePlan tiledCart
    simp only [p, cart, List.foldl_flatMap, List.foldl_map, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hTileEq, planFold_sound hc hok init, boxOrder2_foldl_eq]

/-! ## 3. Consumer 1 & Consumer 2 End-to-End Soundness -/

private theorem foldlM_list_some_of_all_lt {buf : Array UInt64} {idx : Nat → Nat}
    (op : UInt64 → UInt64 → UInt64) :
    ∀ (ks : List Nat), (∀ k ∈ ks, idx k < buf.size) →
      ∀ (init : UInt64),
        ks.foldlM (fun acc k => do let v ← buf[idx k]?; pure (op acc v)) init =
        some (ks.foldl (fun acc k => op acc (buf.getD (idx k) 0)) init)
  | [], _, _ => rfl
  | k :: ks, hmem, init => by
    have hk : idx k < buf.size := hmem k (List.mem_cons_self ..)
    have hget : buf[idx k]? = some (buf.getD (idx k) 0) := by
      simp [Array.getD, hk]
    simp only [List.foldlM_cons, List.foldl_cons, hget, bind, Option.bind]
    exact foldlM_list_some_of_all_lt op ks (fun m hm => hmem m (List.mem_cons_of_mem _ hm)) _

private theorem foldlM_range_some_of_all_lt {buf : Array UInt64} {idx : Nat → Nat}
    (op : UInt64 → UInt64 → UInt64) {K : Nat}
    (hlt : ∀ k < K, idx k < buf.size) (init : UInt64) :
    (List.range K).foldlM (fun acc k => do
      let v ← buf[idx k]?
      pure (op acc v)) init =
    some ((List.range K).foldl (fun acc k => op acc (buf.getD (idx k) 0)) init) :=
  foldlM_list_some_of_all_lt op (List.range K) (fun k hk => hlt k (List.mem_range.mp hk)) init

private theorem refBuffer2D_outer_some {buf : Array UInt64} {x : AffineIdx2D} {M N : Nat}
    (op : UInt64 → UInt64 → UInt64)
    (hall : ∀ i < M, ∀ j < N, x.idxNat i j < buf.size) :
    ∀ (is : List Nat), (∀ i ∈ is, i < M) →
      ∀ (acc : UInt64),
        is.foldlM (fun a i =>
          (List.range N).foldlM (fun aj j => do
            let v ← buf[x.idxNat i j]?
            pure (op aj v)) a) acc =
        some (is.foldl (fun a i =>
          (List.range N).foldl (fun aj j => op aj (buf.getD (x.idxNat i j) 0)) a) acc)
  | [], _, _ => rfl
  | i :: is, hmem, acc => by
    have hi : i < M := hmem i (List.mem_cons_self ..)
    have hInner := foldlM_range_some_of_all_lt (buf := buf) (idx := x.idxNat i) op
      (fun j hj => hall i hi j hj) acc
    rw [List.foldlM_cons, List.foldl_cons, hInner]
    exact refBuffer2D_outer_some op hall is (fun k hk => hmem k (List.mem_cons_of_mem _ hk)) _

private theorem foldlM_eq_none_of_mem_ge {α β : Type} {f : β → α → Option β} :
    ∀ (xs : List α) {bad : α}, bad ∈ xs → (∀ acc, f acc bad = none) →
      ∀ (init : Option β),
        (init >>= fun a => xs.foldlM f a) = none
  | [], _, hmem, _, _ => nomatch hmem
  | x :: xs, bad, hmem, hbad, init => by
    rcases init with _ | a
    · rfl
    · change (x :: xs).foldlM f a = none
      simp only [List.foldlM_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hbad a, bind, Option.bind]
      · exact foldlM_eq_none_of_mem_ge xs htl hbad (f a x)

private theorem refBuffer2D_eq_of_checkNat (buf : Array UInt64) (x : AffineIdx2D)
    (M N : UInt64) (op : UInt64 → UInt64 → UInt64) (init : UInt64) :
    refBuffer2D? buf x M N op init =
      if x.checkNat M.toNat N.toNat buf.size then
        some (rowMajorFold M.toNat N.toNat op init fun i j => buf.getD (x.idxNat i j) 0)
      else none := by
  by_cases hChk : x.checkNat M.toNat N.toNat buf.size = true
  · simp only [hChk, ↓reduceIte]
    have hall := (check2D_iff x M.toNat N.toNat buf.size).mp hChk
    unfold refBuffer2D? rowMajorFold
    exact refBuffer2D_outer_some op hall (List.range M.toNat)
      (fun i hi => List.mem_range.mp hi) init
  · have hFalse : x.checkNat M.toNat N.toNat buf.size = false :=
      Bool.eq_false_iff.mpr hChk
    simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
    have hNotAll : ¬ (∀ i < M.toNat, ∀ j < N.toNat, x.idxNat i j < buf.size) :=
      fun hall => hChk ((check2D_iff x M.toNat N.toNat buf.size).mpr hall)
    have hex : ∃ i < M.toNat, ∃ j < N.toNat, buf.size ≤ x.idxNat i j := by
      by_cases hM0 : M.toNat = 0
      · exfalso; apply hNotAll; intro i hi; omega
      · by_cases hN0 : N.toNat = 0
        · exfalso; apply hNotAll; intro _ _ j hj; omega
        · refine ⟨M.toNat - 1, by omega, N.toNat - 1, by omega, ?_⟩
          exact Classical.byContradiction fun hlt => hNotAll fun i hi j hj => by
            have hleI : x.strideI.toNat * i ≤ x.strideI.toNat * (M.toNat - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have hleJ : x.strideJ.toNat * j ≤ x.strideJ.toNat * (N.toNat - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            unfold AffineIdx2D.idxNat at hlt ⊢
            omega
    obtain ⟨i0, hi0, j0, hj0, hge⟩ := hex
    have hgetNone : buf[x.idxNat i0 j0]? = none := Array.getElem?_eq_none hge
    unfold refBuffer2D?
    have hBadRow : ∀ acc : UInt64,
        (List.range N.toNat).foldlM (fun accJ j => do
          let v ← buf[x.idxNat i0 j]?
          pure (op accJ v)) acc = none := fun acc =>
      foldlM_eq_none_of_mem_ge (List.range N.toNat) (List.mem_range.mpr hj0)
        (fun a => by simp [hgetNone]) (some acc)
    exact foldlM_eq_none_of_mem_ge (List.range M.toNat) (List.mem_range.mpr hi0)
      hBadRow (some init)

private theorem checkU64_eq_checkNat_of_lt {x : AffineIdx2D} {M N : UInt64} {sz : Nat}
    (hSz : sz < UInt64.size) :
    x.checkU64 M N (UInt64.ofNat sz) = x.checkNat M.toNat N.toNat sz := by
  unfold AffineIdx2D.checkU64 AffineIdx2D.checkNat
  have hSzNat : (UInt64.ofNat sz).toNat = sz := UInt64.toNat_ofNat_of_lt hSz
  rw [checkBoundsU64_eq, hSzNat]
  rfl

/-- **Consumer 1a Soundness (`evalTiledBuffer2D?`)**: hoisted `UInt64` bounds checking + 2D
rectangular `(BM × BN)` tiling (with zero tile widths normalized to `1`) agrees **identically**
with per-element checked `refBuffer2D?` for every `BM, BN : Nat` (both `some sum` when in-bounds
and `none` when any iteration would read out-of-bounds). -/
theorem evalTiledBuffer2D_eq_ref {op : UInt64 → UInt64 → UInt64} {e : UInt64}
    (law : CommMonoidLaw op e) (BM BN : Nat)
    (buf : Array UInt64) (x : AffineIdx2D) (M N : UInt64) (init : UInt64) :
    evalTiledBuffer2D? BM BN buf x M N op init = refBuffer2D? buf x M N op init := by
  have hwM : 1 ≤ (if BM == 0 then 1 else BM) := by cases BM <;> simp
  have hwN : 1 ≤ (if BN == 0 then 1 else BN) := by cases BN <;> simp
  rw [refBuffer2D_eq_of_checkNat]
  unfold evalTiledBuffer2D?
  dsimp only
  by_cases hSz : buf.size < UInt64.size
  · simp only [hSz, ↓reduceIte, checkU64_eq_checkNat_of_lt hSz, tile2D_sound law hwM hwN]
  · simp only [hSz, ↓reduceIte, tile2D_sound law hwM hwN]

/-- **Consumer 1b Soundness (`evalGatedBuffer2D?`)**: hoisted `UInt64` bounds checking +
`tileGate`-checked untrusted `cand : TilePlan` agrees identically with `refBuffer2D?` for **every**
proposal `cand` and budget `budget`. -/
theorem evalGatedBuffer2D_eq_ref {op : UInt64 → UInt64 → UInt64} {e : UInt64}
    (law : CommMonoidLaw op e) (budget : Nat) (cand : TilePlan)
    (buf : Array UInt64) (x : AffineIdx2D) (M N : UInt64) (init : UInt64) :
    evalGatedBuffer2D? budget cand buf x M N op init = refBuffer2D? buf x M N op init := by
  rw [refBuffer2D_eq_of_checkNat]
  unfold evalGatedBuffer2D?
  have hOkEq :
      (if buf.size < UInt64.size then x.checkU64 M N (UInt64.ofNat buf.size)
       else x.checkNat M.toNat N.toNat buf.size) =
      x.checkNat M.toNat N.toNat buf.size := by
    by_cases hSz : buf.size < UInt64.size
    · simp only [hSz, ↓reduceIte, checkU64_eq_checkNat_of_lt hSz]
    · simp only [hSz, ↓reduceIte]
  rw [hOkEq]
  cases x.checkNat M.toNat N.toNat buf.size
  · rfl
  · simp only [↓reduceIte, Option.some.injEq]
    let step : UInt64 → List Nat → UInt64 := fun acc coords =>
      match coords with
      | [i, j] => op acc (buf.getD (x.idxNat i j) 0)
      | _ => acc
    have hc : RightComm step := by
      intro z a b
      rcases a with _ | ⟨ia, _ | ⟨ja, _ | _⟩⟩ <;>
        rcases b with _ | ⟨ib, _ | ⟨jb, _ | _⟩⟩ <;>
        simp only [step]
      rw [law.assoc, law.comm (buf.getD (x.idxNat ia ja) 0) (buf.getD (x.idxNat ib jb) 0),
        ← law.assoc]
    change evalGatedTilePlan [M.toNat, N.toNat] budget cand step init = _
    rw [evalGatedTilePlan_eq_boxOrder hc, boxOrder2_foldl_eq]

/-- **Consumer 2a Soundness (`gemmMatrixGated`)**: `tileGate`-checked K-axis tiling equals
`TiledMatmul.matmulRef` for **every** untrusted `candK : TilePlan` and `budget`. -/
theorem gemmMatrixGated_eq_ref (budget M N K : Nat) (candK : TilePlan) (A B : Matrix) :
    gemmMatrixGated budget M N K candK A B = matmulRef M N K A B := by
  unfold gemmMatrixGated matmulRef
  congr 1; funext i
  congr 1; funext j
  unfold gemmCellGated matmulAt
  let step : UInt64 → List Nat → UInt64 := fun acc coords =>
    match coords with
    | [k] => acc + A i k * B k j
    | _ => acc
  have hc : RightComm step := by
    intro z a b
    rcases a with _ | ⟨ka, _ | _⟩ <;>
      rcases b with _ | ⟨kb, _ | _⟩ <;>
      simp only [step]
    rw [UInt64.add_assoc, UInt64.add_comm (A i ka * B ka j) (A i kb * B kb j), ← UInt64.add_assoc]
  change evalGatedTilePlan [K] budget candK step 0 = _
  rw [evalGatedTilePlan_eq_boxOrder hc]
  unfold boxOrder
  simp only [List.map_cons, List.map_nil, cart]
  rw [flatMap_singleton_map (fun k => [k]) (List.range K), List.foldl_map, List.foldl_map]

/-- **Consumer 2b Soundness (`evalFlatGemmU64?`)**: whenever `evalFlatGemmU64?` accepts flat
buffers `bufA, bufB`, every matrix read `i * K + k < bufA.size` and `k * N + j < bufB.size` is
in-bounds (zero `2^64` wraparound) and the output equals `matmulRef`. -/
theorem evalFlatGemmU64_eq_ref {budget : Nat} {candK : TilePlan} {bufA bufB : Array UInt64}
    {M N K : UInt64} {out : List (List UInt64)}
    (h : evalFlatGemmU64? budget candK bufA bufB M N K = some out) :
    (∀ i < M.toNat, ∀ k < K.toNat, K.toNat * i + k < bufA.size) ∧
    (∀ k < K.toNat, ∀ j < N.toNat, N.toNat * k + j < bufB.size) ∧
    out = matmulRef M.toNat N.toNat K.toNat
      (fun i k => bufA.getD (K.toNat * i + k) 0)
      (fun k j => bufB.getD (N.toNat * k + j) 0) := by
  unfold evalFlatGemmU64? at h
  cases hSz : (decide (bufA.size < UInt64.size) && decide (bufB.size < UInt64.size))
  · rw [hSz] at h; cases h
  · rw [hSz] at h
    dsimp only [↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSz
    obtain ⟨hSzA, hSzB⟩ := hSz
    let idxA : AffineIdx2D := { base := 0, strideI := K, strideJ := 1 }
    let idxB : AffineIdx2D := { base := 0, strideI := N, strideJ := 1 }
    cases hOks :
        ((K == 0 || idxA.checkU64 M K (UInt64.ofNat bufA.size)) &&
         (K == 0 || idxB.checkU64 K N (UInt64.ofNat bufB.size)))
    · change (if ((K == 0 || idxA.checkU64 M K (UInt64.ofNat bufA.size)) &&
          (K == 0 || idxB.checkU64 K N (UInt64.ofNat bufB.size))) = true
        then _ else none) = some out at h
      rw [hOks] at h; cases h
    · change (if ((K == 0 || idxA.checkU64 M K (UInt64.ofNat bufA.size)) &&
          (K == 0 || idxB.checkU64 K N (UInt64.ofNat bufB.size))) = true
        then _ else none) = some out at h
      rw [hOks] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      rename_i _
      have hOut := h
      simp only [Bool.and_eq_true] at hOks
      obtain ⟨hOkA, hOkB⟩ := hOks
      have hBndA : ∀ i < M.toNat, ∀ k < K.toNat, K.toNat * i + k < bufA.size := by
        intro i hi k hk
        simp only [Bool.or_eq_true] at hOkA
        rcases hOkA with hK0 | hChkA
        · rw [beq_iff_eq.mp hK0] at hk; exact absurd hk (Nat.not_lt_zero _)
        · rw [checkU64_eq_checkNat_of_lt hSzA] at hChkA
          have hpt := (check2D_iff idxA M.toNat K.toNat bufA.size).mp hChkA i hi k hk
          simpa [idxA, AffineIdx2D.idxNat] using hpt
      have hBndB : ∀ k < K.toNat, ∀ j < N.toNat, N.toNat * k + j < bufB.size := by
        intro k hk j hj
        simp only [Bool.or_eq_true] at hOkB
        rcases hOkB with hK0 | hChkB
        · rw [beq_iff_eq.mp hK0] at hk; exact absurd hk (Nat.not_lt_zero _)
        · rw [checkU64_eq_checkNat_of_lt hSzB] at hChkB
          have hpt := (check2D_iff idxB K.toNat N.toNat bufB.size).mp hChkB k hk j hj
          simpa [idxB, AffineIdx2D.idxNat] using hpt
      refine ⟨hBndA, hBndB, ?_⟩
      rw [← hOut, gemmMatrixGated_eq_ref]
      congr 2 <;> (funext a b; simp [AffineIdx2D.idxNat])

/-! ## 4. Two-Sided `FALSE_GOAL` Regressions & Non-Commutative Counterexamples -/

/-- **Two-Sided `FALSE_GOAL` 1 (Modular `2^64` Multiplication Wraparound)**:
for `stride = 2^63`, `extent = 3`, `base = 0`, `len = 1`, naive `buggyWrappingBoundsU64` wraps
`2^63 * 2 ≡ 0 (mod 2^64) < 1` and erroneously returns `true` even though iteration `i = 1` accesses
offset `2^63 ≥ 1`, whereas `checkBoundsU64` rejects with `false`. -/
theorem false_goal_wrappingU64Guard_unsound :
    let s : UInt64 := 0x8000000000000000
    buggyWrappingBoundsU64 0 s 3 1 = true ∧
    checkBoundsU64 0 [(s, 3)] 1 = false ∧
    ¬ (0 + s.toNat * 1 < 1) := by
  decide

/-- **Two-Sided `FALSE_GOAL` 2 (Dropped Non-Divisible Strip-Mining Remainder)**:
for `B = 4, N = 10 = 2 * 4 + 2`, `buggyDropTailStripFold` drops elements `8, 9`, `planOk [10]`
rejects the truncated plan, `evalGatedTilePlan` recovers the exact sum `45`, and `stripMineFold 4 10`
equals `(List.range 10).foldl (· + ·) 0 = 45`. -/
theorem false_goal_stripRemainderDrop_unsound :
    let droppedPlan : TilePlan := [[List.range' 0 4, List.range' 4 4]]
    let step : Nat → List Nat → Nat := fun acc cs => cs.foldl (· + ·) acc
    buggyDropTailStripFold 4 10 (· + ·) 0 ≠ (List.range 10).foldl (· + ·) 0 ∧
    planOk [10] droppedPlan = false ∧
    evalGatedTilePlan [10] 64 droppedPlan step 0 = (List.range 10).foldl (· + ·) 0 ∧
    stripMineFold 4 10 (· + ·) 0 = (List.range 10).foldl (· + ·) 0 := by
  refine ⟨by decide, by decide, ?_, stripMine_sound 4 10 (by decide) (· + ·) 0⟩
  decide

/-- **Algebraic Hypothesis Counterexample 1 (`MonoidLaw` Without Commutativity Refutes 2D Interchange)**:
`AffineU64.comp` satisfies `MonoidLaw AffineU64.comp ⟨1, 0⟩` (`affineMonoidLaw`), yet on a `2 × 2`
nest `f i j = affineInput (2 * i + j)` row-major and column-major folds diverge. -/
theorem false_goal_nonCommInterchange_refuted :
    MonoidLaw AffineU64.comp ⟨1, 0⟩ ∧
    interchange2DFold 2 2 AffineU64.comp ⟨1, 0⟩ (fun i j => affineInput (2 * i + j)) ≠
      rowMajorFold 2 2 AffineU64.comp ⟨1, 0⟩ (fun i j => affineInput (2 * i + j)) :=
  ⟨affineMonoidLaw, by decide⟩

/-- **Algebraic Hypothesis Counterexample 2 (`MonoidLaw` Without Commutativity Refutes 2D Tiling)**:
`2 × 1` tiling on a `2 × 2` `AffineU64.comp` nest permutes `(0, 1)` and `(1, 0)` across tiles and
diverges from `rowMajorFold`, proving `CommMonoidLaw` / `RightComm` is load-bearing in `tile2D_sound`. -/
theorem false_goal_nonCommTile2D_refuted :
    MonoidLaw AffineU64.comp ⟨1, 0⟩ ∧
    tile2DFold 2 1 2 2 AffineU64.comp ⟨1, 0⟩ (fun i j => affineInput (2 * i + j)) ≠
      rowMajorFold 2 2 AffineU64.comp ⟨1, 0⟩ (fun i j => affineInput (2 * i + j)) :=
  ⟨affineMonoidLaw, by decide⟩

end LeanNative.Dataflow
