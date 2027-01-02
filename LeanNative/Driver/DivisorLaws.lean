/-! # The theorems behind `Driver.DivisorFold`

They need nothing but Lean's `Init`, so that `Driver.Carried` can take them into the environment of any program. Every runtime
definition is written with `Nat.fold` (never recursion), so `Carried` compiles it directly as a plain loop. -/

universe u v
namespace LeanNative.Driver.DivisorLaws

/-- Fold `f (lo + 1), f (lo + 2), ..., f (lo + len)` over `b`. -/
def ivFold {β : Type u} (lo len : Nat) (f : Nat → β → β) (b : β) : β :=
  len.fold (fun i _ acc => f (lo + 1 + i) acc) b

theorem ivFold_zero {β : Type u} (lo : Nat) (f : Nat → β → β) (b : β) :
    ivFold lo 0 f b = b := rfl

theorem ivFold_one {β : Type u} (lo : Nat) (f : Nat → β → β) (b : β) :
    ivFold lo 1 f b = f (lo + 1) b := rfl

theorem ivFold_succ {β : Type u} (lo len : Nat) (f : Nat → β → β) (b : β) :
    ivFold lo (len + 1) f b = f (lo + 1 + len) (ivFold lo len f b) := by
  unfold ivFold
  rw [Nat.fold_succ]

theorem ivFold_add {β : Type u} (lo a c : Nat) (f : Nat → β → β) (b : β) :
    ivFold lo (a + c) f b = ivFold (lo + a) c f (ivFold lo a f b) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 : a + (c + 1) = (a + c) + 1 := by omega
    rw [h1, ivFold_succ, ih, ivFold_succ]
    have hidx : lo + 1 + (a + c) = lo + a + 1 + c := by omega
    rw [hidx]

theorem ivFold_comm_op {β : Type u} (lo len : Nat) (p : Nat → Bool) (op : β → Nat → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x) (b : β) (y : Nat) :
    ivFold lo len (fun d acc => if p d then op acc d else acc) (op b y) =
      op (ivFold lo len (fun d acc => if p d then op acc d else acc) b) y := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [ivFold_succ, ivFold_succ]
    cases p (lo + 1 + len) with
    | false => exact ih
    | true => simp only [↓reduceIte]; rw [ih, hcomm]

theorem ivFold_false {β : Type u} (lo len : Nat) (p : Nat → Bool) (op : β → Nat → β) (b : β)
    (hf : ∀ d, lo < d → d ≤ lo + len → p d = false) :
    ivFold lo len (fun d acc => if p d then op acc d else acc) b = b := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [ivFold_succ, ih (fun d h1 h2 => hf d h1 (by omega)), hf (lo + 1 + len) (by omega) (by omega)]
    rfl

def isqrtStepU64 (n : UInt64) (p : UInt64 × UInt64) : UInt64 × UInt64 :=
  let mid := (p.1 + p.2) >>> 1
  if mid * mid ≤ n then (mid, p.2) else (p.1, mid)

/-- `Nat`-shift-free 32-step `UInt64` binary-search integer square root (`Silent`-clean: fixed-width `UInt64` `>>> 1`, zero `Nat.shiftLeft`). -/
def isqrtU64 (n : UInt64) : Nat :=
  (Nat.fold 32 (fun _ _ p => isqrtStepU64 n p) (0, 4294967296)).1.toNat

def isqrtStepNat (n : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.2 - p.1 ≤ 1 then p
  else if (p.1 + p.2) / 2 * ((p.1 + p.2) / 2) ≤ n then ((p.1 + p.2) / 2, p.2)
  else (p.1, (p.1 + p.2) / 2)

/-- `Nat`-shift-free `O(log n)` `Nat` integer square root (`Silent`-clean: uses `isqrtU64` under `2^64`, `Nat.log2` binary search above). -/
def isqrtNat (n : Nat) : Nat :=
  if n < 18446744073709551616 then isqrtU64 n.toUInt64
  else
    (((n + 1).log2 + 1).fold (fun _ _ p => isqrtStepNat n p) (0, n + 1)).1

theorem nat_sqrt_unique {n s : Nat} (hle : s * s ≤ n) (hlt : n < (s + 1) * (s + 1)) :
    s = Nat.sqrt n := by
  have h1 : ¬ Nat.sqrt n < s := by
    intro hc
    have hge : Nat.sqrt n + 1 ≤ s := hc
    have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ s * s := Nat.mul_le_mul hge hge
    have hlt' : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    omega
  have h2 : ¬ s < Nat.sqrt n := by
    intro hc
    have hge : s + 1 ≤ Nat.sqrt n := hc
    have hmul : (s + 1) * (s + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
    have hle' : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    omega
  omega

theorem isqrtStepU64_inv (n : UInt64) (p : UInt64 × UInt64) (half : Nat) (hhalf : 0 < half)
    (hhi_le : p.2.toNat ≤ 4294967296) (hdiff : p.2.toNat - p.1.toNat = 2 * half)
    (hle : p.1.toNat ≤ p.2.toNat) (hlo_sq : p.1.toNat * p.1.toNat ≤ n.toNat)
    (hhi_sq : n.toNat < p.2.toNat * p.2.toNat) :
    let q := isqrtStepU64 n p
    q.2.toNat ≤ 4294967296 ∧ q.2.toNat - q.1.toNat = half ∧ q.1.toNat ≤ q.2.toNat ∧
    q.1.toNat * q.1.toNat ≤ n.toNat ∧ n.toNat < q.2.toNat * q.2.toNat := by
  unfold isqrtStepU64
  dsimp only
  have hadd_to : (p.1 + p.2).toNat = p.1.toNat + p.2.toNat := by
    rw [UInt64.toNat_add]
    have hsize : UInt64.size = 18446744073709551616 := rfl
    omega
  have hmid_to : ((p.1 + p.2) >>> 1).toNat = p.1.toNat + half := by
    rw [UInt64.toNat_shiftRight, hadd_to]
    have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [h1, Nat.shiftRight_eq_div_pow]
    omega
  have hmid_lt : ((p.1 + p.2) >>> 1).toNat < 4294967296 := by omega
  have hmul_to : (((p.1 + p.2) >>> 1) * ((p.1 + p.2) >>> 1)).toNat =
      ((p.1 + p.2) >>> 1).toNat * ((p.1 + p.2) >>> 1).toNat := by
    rw [UInt64.toNat_mul]
    have h1 : ((p.1 + p.2) >>> 1).toNat ≤ 4294967295 := by omega
    have h2 : ((p.1 + p.2) >>> 1).toNat * ((p.1 + p.2) >>> 1).toNat ≤ 4294967295 * 4294967295 :=
      Nat.mul_le_mul h1 h1
    have hsize : UInt64.size = 18446744073709551616 := rfl
    omega
  have hcmp : (((p.1 + p.2) >>> 1) * ((p.1 + p.2) >>> 1) ≤ n) ↔
      (((p.1 + p.2) >>> 1).toNat * ((p.1 + p.2) >>> 1).toNat ≤ n.toNat) := by
    rw [UInt64.le_iff_toNat_le, hmul_to]
  by_cases hc : ((p.1 + p.2) >>> 1) * ((p.1 + p.2) >>> 1) ≤ n
  · simp only [hc, ↓reduceIte]
    have hsq := hcmp.mp hc
    exact ⟨hhi_le, by omega, by omega, hsq, hhi_sq⟩
  · simp only [hc, ↓reduceIte]
    have hnsq : n.toNat < ((p.1 + p.2) >>> 1).toNat * ((p.1 + p.2) >>> 1).toNat := by
      have : ¬ ((p.1 + p.2) >>> 1).toNat * ((p.1 + p.2) >>> 1).toNat ≤ n.toNat := fun h => hc (hcmp.mpr h)
      omega
    exact ⟨by omega, by omega, by omega, hlo_sq, hnsq⟩

theorem isqrtU64_eq_sqrt (n : UInt64) : isqrtU64 n = Nat.sqrt n.toNat := by
  unfold isqrtU64
  have hinv : ∀ (k : Nat), k ≤ 32 →
      let p := k.fold (fun _ _ acc => isqrtStepU64 n acc) (0, 4294967296)
      p.2.toNat ≤ 4294967296 ∧
      p.2.toNat - p.1.toNat = 2 ^ (32 - k) ∧
      p.1.toNat ≤ p.2.toNat ∧
      p.1.toNat * p.1.toNat ≤ n.toNat ∧
      n.toNat < p.2.toNat * p.2.toNat := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [Nat.fold_zero]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hhi : (4294967296 : UInt64).toNat = 4294967296 := rfl
      have hn : n.toNat < 18446744073709551616 := n.toBitVec.isLt
      rw [h0, hhi]
      exact ⟨by omega, rfl, by omega, by omega, by omega⟩
    | succ k ih =>
      have ⟨hhi_le, hdiff, hle, hlo_sq, hhi_sq⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at hhi_le hdiff hle hlo_sq hhi_sq ⊢
      rw [Nat.fold_succ]
      have hpow : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
        have hsub : 32 - k = (32 - (k + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      rw [hpow] at hdiff
      exact isqrtStepU64_inv n _ (2 ^ (32 - (k + 1))) (Nat.two_pow_pos _) hhi_le hdiff hle hlo_sq hhi_sq
  have ⟨_, hdiff, _, hlo_sq, hhi_sq⟩ := hinv 32 (Nat.le_refl 32)
  have hpow0 : 2 ^ (32 - 32) = 1 := rfl
  rw [hpow0] at hdiff
  have hhi_eq : (Nat.fold 32 (fun _ _ acc => isqrtStepU64 n acc) (0, 4294967296)).2.toNat =
      (Nat.fold 32 (fun _ _ acc => isqrtStepU64 n acc) (0, 4294967296)).1.toNat + 1 := by omega
  rw [hhi_eq] at hhi_sq
  exact nat_sqrt_unique hlo_sq hhi_sq

theorem isqrtStepNat_inv (n : Nat) (p : Nat × Nat) (half : Nat) (hhalf : 1 ≤ half)
    (hlt_p : p.1 < p.2) (hdiff : p.2 - p.1 ≤ 2 * half)
    (hlo_sq : p.1 * p.1 ≤ n) (hhi_sq : n < p.2 * p.2) :
    let q := isqrtStepNat n p
    q.1 < q.2 ∧ q.2 - q.1 ≤ half ∧ q.1 * q.1 ≤ n ∧ n < q.2 * q.2 := by
  unfold isqrtStepNat
  dsimp only
  by_cases h1 : p.2 - p.1 ≤ 1
  · simp only [h1, ↓reduceIte]
    exact ⟨hlt_p, by omega, hlo_sq, hhi_sq⟩
  · simp only [h1, ↓reduceIte]
    by_cases hsq : (p.1 + p.2) / 2 * ((p.1 + p.2) / 2) ≤ n
    · simp only [hsq, ↓reduceIte]
      exact ⟨by omega, by omega, trivial, hhi_sq⟩
    · simp only [hsq, ↓reduceIte]
      exact ⟨by omega, by omega, hlo_sq, Nat.lt_of_not_le hsq⟩

theorem isqrtNat_eq_sqrt (n : Nat) : isqrtNat n = Nat.sqrt n := by
  unfold isqrtNat
  by_cases hlt : n < 18446744073709551616
  · simp only [hlt, ↓reduceIte]
    rw [isqrtU64_eq_sqrt]
    have hto : n.toUInt64.toNat = n := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']
      have hsize : UInt64.size = 18446744073709551616 := rfl
      omega
    rw [hto]
  · simp only [hlt, ↓reduceIte]
    let M := (n + 1).log2 + 1
    have hinv : ∀ (k : Nat), k ≤ M →
        let p := k.fold (fun _ _ acc => isqrtStepNat n acc) (0, n + 1)
        p.1 < p.2 ∧ p.2 - p.1 ≤ 2 ^ (M - k) ∧ p.1 * p.1 ≤ n ∧ n < p.2 * p.2 := by
      intro k hk
      induction k with
      | zero =>
        dsimp only
        rw [Nat.fold_zero, Nat.sub_zero]
        have hlog : n + 1 < 2 ^ M := Nat.lt_log2_self
        have hsq : n < (n + 1) * (n + 1) := by
          have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          omega
        exact ⟨by omega, Nat.le_of_lt hlog, by omega, hsq⟩
      | succ k ih =>
        have ⟨hlt_p, hdiff, hlo_sq, hhi_sq⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only at hlt_p hdiff hlo_sq hhi_sq ⊢
        rw [Nat.fold_succ]
        have hpow : 2 ^ (M - k) = 2 * 2 ^ (M - (k + 1)) := by
          have hsub : M - k = (M - (k + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ]; omega
        rw [hpow] at hdiff
        exact isqrtStepNat_inv n _ (2 ^ (M - (k + 1))) (Nat.two_pow_pos _) hlt_p hdiff hlo_sq hhi_sq
    have ⟨hlt_f, hdiff_f, hlo_f, hhi_f⟩ := hinv M (Nat.le_refl M)
    have hpow0 : 2 ^ (M - M) = 1 := by simp
    rw [hpow0] at hdiff_f
    have hhi_eq : (M.fold (fun _ _ acc => isqrtStepNat n acc) (0, n + 1)).2 =
        (M.fold (fun _ _ acc => isqrtStepNat n acc) (0, n + 1)).1 + 1 := by omega
    rw [hhi_eq] at hhi_f
    exact nat_sqrt_unique hlo_f hhi_f

/-- One paired trial-division step at divisor candidate `d`: contributes `d` and, when `n / d != d`, its cofactor `n / d`. -/
def pairStepNat {β : Type u} (n : Nat) (op : β → Nat → β) (d : Nat) (b : β) : β :=
  if n % d == 0 then
    let q := n / d
    let b1 := op b d
    if d == q then b1 else op b1 q
  else b

/-- Fast `O(sqrt n)` divisor fold on `Nat`: `n = 0` performs zero steps, odd `n` tests only odd candidates `2*i + 1 <= sqrt n`,
    and even `n > 0` tests `1 .. sqrt n`. -/
def fastNat {β : Type u} (n : Nat) (op : β → Nat → β) (b0 : β) : β :=
  if n == 0 then b0
  else
    let s := isqrtNat n
    if n % 2 == 1 then
      ((s + 1) / 2).fold (fun i _ b => pairStepNat n op (i * 2 + 1) b) b0
    else
      s.fold (fun i _ b => pairStepNat n op (i + 1) b) b0

theorem le_div_of_sq_le {n d : Nat} (hd0 : 0 < d) (hsq : d * d ≤ n) : d ≤ n / d :=
  (Nat.le_div_iff_mul_le hd0).mpr hsq

theorem unique_cofactor_in_tail {n d q : Nat} (hd0 : 0 < d) (hu1 : max d (n / (d + 1)) < q)
    (hu0 : q ≤ n / d) (hdvd : n % q = 0) : n % d = 0 ∧ q = n / d := by
  have hqd : d < q := Nat.lt_of_le_of_lt (Nat.le_max_left d (n / (d + 1))) hu1
  have hq0 : 0 < q := by omega
  have hqn : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
  let c := n / q
  have hle1 : q * d ≤ n := Nat.le_trans (Nat.mul_le_mul_right d hu0) (Nat.div_mul_le_self n d)
  have hdc : d ≤ c := Nat.le_of_mul_le_mul_left (by show q * d ≤ q * c; rw [hqn]; exact hle1) hq0
  have hgt : n / (d + 1) < q := Nat.lt_of_le_of_lt (Nat.le_max_right d (n / (d + 1))) hu1
  have hlt1 : n < q * (d + 1) := by
    have hqge : n / (d + 1) + 1 ≤ q := hgt
    have hdiv : (d + 1) * (n / (d + 1)) + n % (d + 1) = n := Nat.div_add_mod n (d + 1)
    have hmod : n % (d + 1) < d + 1 := Nat.mod_lt n (by omega)
    have hmul : (d + 1) * (n / (d + 1) + 1) ≤ (d + 1) * q := Nat.mul_le_mul_left (d + 1) hqge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.mul_comm q (d + 1)]
    omega
  have hcd : c < d + 1 :=
    Nat.lt_of_mul_lt_mul_left (a := q) (by show q * c < q * (d + 1); rw [hqn]; exact hlt1)
  have hceq : c = d := by omega
  have hmul_eq : q * d = n := by rw [← hceq]; exact hqn
  refine ⟨?_, ?_⟩
  · have : (q * d) % d = 0 := Nat.mul_mod_left q d
    rwa [hmul_eq] at this
  · rw [← hmul_eq, Nat.mul_div_cancel q hd0]

theorem peel_step {β : Type u} (n k : Nat) (op : β → Nat → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x)
    (hsq : (k + 1) * (k + 1) ≤ n) (b : β) :
    let step := fun d acc => if n % d == 0 then op acc d else acc
    let rem := fun m => max m (n / (m + 1))
    ivFold k (rem k - k) step b =
      ivFold (k + 1) (rem (k + 1) - (k + 1)) step (pairStepNat n op (k + 1) b) := by
  intro step rem
  let d := k + 1
  have hd0 : 0 < d := by omega
  have hdu0 : d ≤ n / d := le_div_of_sq_le hd0 hsq
  have hremk : rem k = n / d := by
    show max k (n / (k + 1)) = n / (k + 1)
    exact Nat.max_eq_right (Nat.le_trans (Nat.le_succ k) hdu0)
  let u0 := n / d
  let u1 := rem d
  have hdu1 : d ≤ u1 := Nat.le_max_left d (n / (d + 1))
  have hu1u0 : u1 ≤ u0 := Nat.max_le.mpr ⟨hdu0, Nat.div_le_div_left (by omega) hd0⟩
  have hsplit : rem k - k = 1 + (u1 - d) + (u0 - u1) := by rw [hremk]; omega
  rw [hsplit, ivFold_add k (1 + (u1 - d)) (u0 - u1), ivFold_add k 1 (u1 - d), ivFold_one]
  have hkadd : k + (1 + (u1 - d)) = u1 := by omega
  have hrem1 : rem (k + 1) - (k + 1) = u1 - d := rfl
  rw [hkadd, hrem1]
  have hkd : k + 1 = d := rfl
  rw [hkd]
  by_cases hmod : n % d = 0
  · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
    have hstep_d : step d b = op b d := by simp [step, hmod]
    rw [hstep_d]
    by_cases hdeq : d = u0
    · have hdeqb : (d == u0) = true := beq_iff_eq.mpr hdeq
      have hu1eq : u1 = u0 := by omega
      have hpair : pairStepNat n op d b = op b d := by simp [pairStepNat, hbeq, u0, hdeqb]
      rw [hpair, show u0 - u1 = 0 by omega, ivFold_zero]
    · have hdeqb : (d == u0) = false := beq_eq_false_iff_ne.mpr hdeq
      have hdlt : d < u0 := by omega
      have hpair : pairStepNat n op d b = op (op b d) u0 := by simp [pairStepNat, hbeq, u0, hdeqb]
      have hdiv_lt : n / (d + 1) < u0 := by
        have hdn : d * u0 = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hu0_pos : 0 < u0 := by omega
        apply Nat.div_lt_of_lt_mul
        have hexp : (d + 1) * u0 = d * u0 + u0 := Nat.succ_mul d u0
        omega
      have hu1lt : u1 < u0 := Nat.max_lt.mpr ⟨hdlt, hdiv_lt⟩
      have htail_len : u0 - u1 = (u0 - u1 - 1) + 1 := by omega
      rw [htail_len, ivFold_add u1 (u0 - u1 - 1) 1]
      have hmid_false : ivFold u1 (u0 - u1 - 1) step (ivFold d (u1 - d) step (op b d)) =
          ivFold d (u1 - d) step (op b d) := by
        apply ivFold_false
        intro q hq1 hq2
        apply beq_eq_false_iff_ne.mpr
        intro hqmod
        have ⟨_, hqu0⟩ := unique_cofactor_in_tail hd0 hq1 (by omega) hqmod
        omega
      rw [hmid_false, ivFold_one]
      have hlast : u1 + (u0 - u1 - 1) + 1 = u0 := by omega
      rw [hlast]
      have hu0_mod : n % u0 = 0 := by
        have hdn : d * u0 = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        rw [← hdn, Nat.mul_mod_left]
      have hstep_u0 : step u0 (ivFold d (u1 - d) step (op b d)) = op (ivFold d (u1 - d) step (op b d)) u0 := by
        simp [step, hu0_mod]
      rw [hstep_u0, hpair, ivFold_comm_op d (u1 - d) (fun x => n % x == 0) op hcomm (op b d) u0]
  · have hbeq : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hmod
    have hstep_d : step d b = b := by simp [step, hmod]
    have hpair : pairStepNat n op d b = b := by simp [pairStepNat, hbeq]
    rw [hstep_d, hpair]
    apply ivFold_false
    intro q hq1 hq2
    apply beq_eq_false_iff_ne.mpr
    intro hqmod
    have ⟨hdmod, _⟩ := unique_cofactor_in_tail hd0 hq1 (by omega) hqmod
    exact hmod hdmod

theorem sqrt_pairing_core {β : Type u} (n : Nat) (op : β → Nat → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x) (b0 : β) :
    n.fold (fun i _ acc => if n % (i + 1) == 0 then op acc (i + 1) else acc) b0 =
      (Nat.sqrt n).fold (fun i _ b => pairStepNat n op (i + 1) b) b0 := by
  let step := fun d acc => if n % d == 0 then op acc d else acc
  let rem := fun m => max m (n / (m + 1))
  have h0 : n.fold (fun i _ acc => if n % (i + 1) == 0 then op acc (i + 1) else acc) b0 =
      ivFold 0 (rem 0 - 0) step b0 := by
    have hr0 : rem 0 - 0 = n := by simp [rem]
    rw [hr0]
    unfold ivFold
    congr 1
    funext i hi acc
    have hidx : 0 + 1 + i = i + 1 := by omega
    simp [step, hidx]
  rw [h0]
  have hloop : ∀ m, m ≤ Nat.sqrt n →
      ivFold 0 (rem 0 - 0) step b0 =
        ivFold m (rem m - m) step (m.fold (fun i _ b => pairStepNat n op (i + 1) b) b0) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      have hsq : (m + 1) * (m + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul hm hm) (Nat.sqrt_le n)
      rw [peel_step n m op hcomm hsq, Nat.fold_succ]
  rw [hloop (Nat.sqrt n) (Nat.le_refl _)]
  have hrem_end : rem (Nat.sqrt n) - Nat.sqrt n = 0 := by
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hdiv : n / (Nat.sqrt n + 1) < Nat.sqrt n + 1 := Nat.div_lt_of_lt_mul hlt
    show max (Nat.sqrt n) (n / (Nat.sqrt n + 1)) - Nat.sqrt n = 0
    omega
  rw [hrem_end, ivFold_zero]

theorem odd_skip_even_candidates {β : Type u} (n s : Nat) (hodd : n % 2 = 1)
    (op : β → Nat → β) (b0 : β) :
    s.fold (fun i _ b => pairStepNat n op (i + 1) b) b0 =
      ((s + 1) / 2).fold (fun i _ b => pairStepNat n op (i * 2 + 1) b) b0 := by
  have heven_skip : ∀ k b, pairStepNat n op (k * 2 + 2) b = b := by
    intro k b
    have hne : n % (k * 2 + 2) ≠ 0 := by
      intro h0
      have hdvd2 : 2 ∣ k * 2 + 2 := ⟨k + 1, by omega⟩
      have hdvdn : k * 2 + 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
      have h2n : 2 ∣ n := Nat.dvd_trans hdvd2 hdvdn
      have hm0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
      omega
    have hbeq : (n % (k * 2 + 2) == 0) = false := beq_eq_false_iff_ne.mpr hne
    simp [pairStepNat, hbeq]
  have hpair : ∀ m,
      (m * 2).fold (fun i _ b => pairStepNat n op (i + 1) b) b0 =
        m.fold (fun i _ b => pairStepNat n op (i * 2 + 1) b) b0 ∧
      (m * 2 + 1).fold (fun i _ b => pairStepNat n op (i + 1) b) b0 =
        (m + 1).fold (fun i _ b => pairStepNat n op (i * 2 + 1) b) b0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      rfl
    | succ m ih =>
      have ⟨ih0, ih1⟩ := ih
      have h1 : (m + 1) * 2 = (m * 2 + 1) + 1 := by omega
      have h0_eq : ((m + 1) * 2).fold (fun i _ b => pairStepNat n op (i + 1) b) b0 =
          (m + 1).fold (fun i _ b => pairStepNat n op (i * 2 + 1) b) b0 := by
        rw [h1, Nat.fold_succ, ih1]
        have hidx : m * 2 + 1 + 1 = m * 2 + 2 := by omega
        rw [hidx, heven_skip]
      refine ⟨h0_eq, ?_⟩
      rw [Nat.fold_succ ((m + 1) * 2), h0_eq, Nat.fold_succ (m + 1)]
  rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
  · have hdiv : s = (s / 2) * 2 := by omega
    have hhalf : (s + 1) / 2 = s / 2 := by omega
    rw [hhalf]
    conv => lhs; rw [hdiv]
    exact (hpair (s / 2)).1
  · have hdiv : s = (s / 2) * 2 + 1 := by omega
    have hhalf : (s + 1) / 2 = s / 2 + 1 := by omega
    rw [hhalf]
    conv => lhs; rw [hdiv]
    exact (hpair (s / 2)).2

/-- Main `Nat` divisor-pairing theorem for any right-commutative reducer `op`. -/
theorem nat_fold {β : Type u} (n : Nat) (op : β → Nat → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x) (b0 : β)
    (step : (i : Nat) → i < n → β → β)
    (hstep : ∀ i hi b, step i hi b = if n % (i + 1) == 0 then op b (i + 1) else b) :
    n.fold step b0 = fastNat n op b0 := by
  have hcongr : n.fold step b0 =
      n.fold (fun i _ acc => if n % (i + 1) == 0 then op acc (i + 1) else acc) b0 := by
    congr 1
    funext i hi b
    exact hstep i hi b
  rw [hcongr, sqrt_pairing_core n op hcomm b0]
  unfold fastNat
  rw [isqrtNat_eq_sqrt]
  by_cases hn : n = 0
  · subst hn; rfl
  · have hneb : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
    rw [hneb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hodd : n % 2 = 1
    · have hoddb : (n % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [hoddb]
      simp only [↓reduceIte]
      exact odd_skip_even_candidates n (Nat.sqrt n) hodd op b0
    · have hoddb : (n % 2 == 1) = false := beq_eq_false_iff_ne.mpr hodd
      rw [hoddb]
      rfl

/-! ## Bridge theorems for `(List.range n).foldl` and `(Array.range n).foldl` -/

theorem list_range_eq_fold {β : Type u} (n : Nat) (f : β → Nat → β) (b0 : β) :
    (List.range n).foldl f b0 = n.fold (fun i _ b => f b i) b0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl

theorem array_range_eq_fold {β : Type u} (n : Nat) (f : β → Nat → β) (b0 : β) :
    (Array.range n).foldl f b0 = n.fold (fun i _ b => f b i) b0 := by
  rw [← Array.foldl_toList, Array.toList_range, list_range_eq_fold]

/-! ## Native `UInt64` and `UInt32` divisor pairing (zero boxed `Nat` division in the fast loop) -/

def pairStepU64 {β : Type u} (n : UInt64) (op : β → UInt64 → β) (d : UInt64) (b : β) : β :=
  if n % d == 0 then
    let q := n / d
    let b1 := op b d
    if d == q then b1 else op b1 q
  else b

def fastU64 {β : Type u} (n : UInt64) (op : β → UInt64 → β) (b0 : β) : β :=
  if n == 0 then b0
  else
    let s := isqrtU64 n
    if n &&& 1 == 1 then
      ((s + 1) / 2).fold (fun i _ b => pairStepU64 n op (i.toUInt64 * 2 + 1) b) b0
    else
      s.fold (fun i _ b => pairStepU64 n op (i.toUInt64 + 1) b) b0

theorem sqrt_u64_lt (n : UInt64) : Nat.sqrt n.toNat < 4294967296 := by
  apply Nat.lt_of_not_le
  intro hle
  have hmul : 4294967296 * 4294967296 ≤ Nat.sqrt n.toNat * Nat.sqrt n.toNat := Nat.mul_le_mul hle hle
  have hsq : Nat.sqrt n.toNat * Nat.sqrt n.toNat ≤ n.toNat := Nat.sqrt_le n.toNat
  have hlt : n.toNat < UInt64.size := n.toBitVec.isLt
  have hsize : UInt64.size = 18446744073709551616 := rfl
  omega

theorem toU64_toNat_of_lt {d : Nat} (hd : d < 18446744073709551616) : d.toUInt64.toNat = d := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

theorem pairStepU64_eq {β : Type u} (n : UInt64) (op : β → UInt64 → β) (d : Nat)
    (hd : d < 18446744073709551616) (b : β) :
    pairStepU64 n op d.toUInt64 b = pairStepNat n.toNat (fun acc k => op acc k.toUInt64) d b := by
  have hdto : d.toUInt64.toNat = d := toU64_toNat_of_lt hd
  have hnlt : n.toNat < 18446744073709551616 := n.toBitVec.isLt
  have hmod : (n % d.toUInt64 == 0) = (n.toNat % d == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, hdto, UInt64.toNat_zero]
  have hdiv_to : (n / d.toUInt64).toNat = n.toNat / d := by
    rw [UInt64.toNat_div, hdto]
  have hdiv_lt : n.toNat / d < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnlt
  have hdiv_eq : (n.toNat / d).toUInt64 = n / d.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [toU64_toNat_of_lt hdiv_lt, hdiv_to]
  have hdeq : (d.toUInt64 == n / d.toUInt64) = (d == n.toNat / d) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt64.toNat_inj, hdto, hdiv_to]
  unfold pairStepU64 pairStepNat
  rw [hmod]
  cases n.toNat % d == 0 with
  | false => rfl
  | true => simp only [↓reduceIte, hdeq, hdiv_eq]

theorem uint64_fold {β : Type u} (n : UInt64) (op : β → UInt64 → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x) (b0 : β)
    (step : (i : Nat) → i < n.toNat → β → β)
    (hstep : ∀ i hi b, step i hi b = if n % (i.toUInt64 + 1) == 0 then op b (i.toUInt64 + 1) else b) :
    n.toNat.fold step b0 = fastU64 n op b0 := by
  let opN : β → Nat → β := fun acc k => op acc k.toUInt64
  have hcommN : ∀ b x y, opN (opN b x) y = opN (opN b y) x := fun b x y => hcomm b x.toUInt64 y.toUInt64
  have hnlt : n.toNat < 18446744073709551616 := n.toBitVec.isLt
  have hcast1 : ∀ i, i + 1 < 18446744073709551616 → i.toUInt64 + 1 = (i + 1).toUInt64 := by
    intro i hlt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, toU64_toNat_of_lt (by omega), toU64_toNat_of_lt hlt, UInt64.toNat_one]
    have hsize : UInt64.size = 18446744073709551616 := rfl
    omega
  have hstepN : ∀ i (hi : i < n.toNat) b,
      step i hi b = if n.toNat % (i + 1) == 0 then opN b (i + 1) else b := by
    intro i hi b
    have hlt : i + 1 < 18446744073709551616 := by omega
    rw [hstep i hi b, hcast1 i hlt]
    have hdto : (i + 1).toUInt64.toNat = i + 1 := toU64_toNat_of_lt hlt
    have hmod : (n % (i + 1).toUInt64 == 0) = (n.toNat % (i + 1) == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, hdto, UInt64.toNat_zero]
    rw [hmod]
  rw [nat_fold n.toNat opN hcommN b0 step hstepN]
  unfold fastNat fastU64
  rw [isqrtNat_eq_sqrt, isqrtU64_eq_sqrt]
  have hzero : (n == 0) = (n.toNat == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  rw [← hzero]
  cases n == 0 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hodd_eq : (n &&& 1 == 1) = (n.toNat % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
    rw [← hodd_eq]
    have hs_lt : Nat.sqrt n.toNat < 4294967296 := sqrt_u64_lt n
    cases n &&& 1 == 1 with
    | true =>
      simp only [↓reduceIte]
      congr 1
      funext i hi b
      have hdlt : i * 2 + 1 < 18446744073709551616 := by omega
      have hd_eq : i.toUInt64 * 2 + 1 = (i * 2 + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_mul, toU64_toNat_of_lt (by omega), toU64_toNat_of_lt hdlt,
          UInt64.toNat_one]
        have hto2 : (2 : UInt64).toNat = 2 := rfl
        have hsize : UInt64.size = 18446744073709551616 := rfl
        rw [hto2]; omega
      rw [hd_eq, pairStepU64_eq n op (i * 2 + 1) hdlt b]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i hi b
      have hdlt : i + 1 < 18446744073709551616 := by omega
      rw [hcast1 i hdlt, pairStepU64_eq n op (i + 1) hdlt b]

def pairStepU32 {β : Type u} (n : UInt32) (op : β → UInt32 → β) (d : UInt32) (b : β) : β :=
  if n % d == 0 then
    let q := n / d
    let b1 := op b d
    if d == q then b1 else op b1 q
  else b

def fastU32 {β : Type u} (n : UInt32) (op : β → UInt32 → β) (b0 : β) : β :=
  if n == 0 then b0
  else
    let s := isqrtU64 n.toUInt64
    if n &&& 1 == 1 then
      ((s + 1) / 2).fold (fun i _ b => pairStepU32 n op (i.toUInt32 * 2 + 1) b) b0
    else
      s.fold (fun i _ b => pairStepU32 n op (i.toUInt32 + 1) b) b0

theorem sqrt_u32_lt (n : UInt32) : Nat.sqrt n.toNat < 65536 := by
  apply Nat.lt_of_not_le
  intro hle
  have hmul : 65536 * 65536 ≤ Nat.sqrt n.toNat * Nat.sqrt n.toNat := Nat.mul_le_mul hle hle
  have hsq : Nat.sqrt n.toNat * Nat.sqrt n.toNat ≤ n.toNat := Nat.sqrt_le n.toNat
  have hlt : n.toNat < UInt32.size := n.toBitVec.isLt
  have hsize : UInt32.size = 4294967296 := rfl
  omega

theorem toU32_toNat_of_lt {d : Nat} (hd : d < 4294967296) : d.toUInt32.toNat = d := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

theorem pairStepU32_eq {β : Type u} (n : UInt32) (op : β → UInt32 → β) (d : Nat)
    (hd : d < 4294967296) (b : β) :
    pairStepU32 n op d.toUInt32 b = pairStepNat n.toNat (fun acc k => op acc k.toUInt32) d b := by
  have hdto : d.toUInt32.toNat = d := toU32_toNat_of_lt hd
  have hnlt : n.toNat < 4294967296 := n.toBitVec.isLt
  have hmod : (n % d.toUInt32 == 0) = (n.toNat % d == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_mod, hdto, UInt32.toNat_zero]
  have hdiv_to : (n / d.toUInt32).toNat = n.toNat / d := by
    rw [UInt32.toNat_div, hdto]
  have hdiv_lt : n.toNat / d < 4294967296 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnlt
  have hdiv_eq : (n.toNat / d).toUInt32 = n / d.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [toU32_toNat_of_lt hdiv_lt, hdiv_to]
  have hdeq : (d.toUInt32 == n / d.toUInt32) = (d == n.toNat / d) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt32.toNat_inj, hdto, hdiv_to]
  unfold pairStepU32 pairStepNat
  rw [hmod]
  cases n.toNat % d == 0 with
  | false => rfl
  | true => simp only [↓reduceIte, hdeq, hdiv_eq]

theorem uint32_fold {β : Type u} (n : UInt32) (op : β → UInt32 → β)
    (hcomm : ∀ b x y, op (op b x) y = op (op b y) x) (b0 : β)
    (step : (i : Nat) → i < n.toNat → β → β)
    (hstep : ∀ i hi b, step i hi b = if n % (i.toUInt32 + 1) == 0 then op b (i.toUInt32 + 1) else b) :
    n.toNat.fold step b0 = fastU32 n op b0 := by
  let opN : β → Nat → β := fun acc k => op acc k.toUInt32
  have hcommN : ∀ b x y, opN (opN b x) y = opN (opN b y) x := fun b x y => hcomm b x.toUInt32 y.toUInt32
  have hnlt : n.toNat < 4294967296 := n.toBitVec.isLt
  have hcast1 : ∀ i, i + 1 < 4294967296 → i.toUInt32 + 1 = (i + 1).toUInt32 := by
    intro i hlt
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, toU32_toNat_of_lt (by omega), toU32_toNat_of_lt hlt, UInt32.toNat_one]
    have hsize : UInt32.size = 4294967296 := rfl
    omega
  have hstepN : ∀ i (hi : i < n.toNat) b,
      step i hi b = if n.toNat % (i + 1) == 0 then opN b (i + 1) else b := by
    intro i hi b
    have hlt : i + 1 < 4294967296 := by omega
    rw [hstep i hi b, hcast1 i hlt]
    have hdto : (i + 1).toUInt32.toNat = i + 1 := toU32_toNat_of_lt hlt
    have hmod : (n % (i + 1).toUInt32 == 0) = (n.toNat % (i + 1) == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_mod, hdto, UInt32.toNat_zero]
    rw [hmod]
  rw [nat_fold n.toNat opN hcommN b0 step hstepN]
  unfold fastNat fastU32
  have hsqrt32 : isqrtU64 n.toUInt64 = Nat.sqrt n.toNat := by
    rw [isqrtU64_eq_sqrt, UInt32.toNat_toUInt64]
  rw [isqrtNat_eq_sqrt, hsqrt32]
  have hzero : (n == 0) = (n.toNat == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_zero]
  rw [← hzero]
  cases n == 0 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hodd_eq : (n &&& 1 == 1) = (n.toNat % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod]
    rw [← hodd_eq]
    have hs_lt : Nat.sqrt n.toNat < 65536 := sqrt_u32_lt n
    cases n &&& 1 == 1 with
    | true =>
      simp only [↓reduceIte]
      congr 1
      funext i hi b
      have hdlt : i * 2 + 1 < 4294967296 := by omega
      have hd_eq : i.toUInt32 * 2 + 1 = (i * 2 + 1).toUInt32 := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_mul, toU32_toNat_of_lt (by omega), toU32_toNat_of_lt hdlt,
          UInt32.toNat_one]
        have hto2 : (2 : UInt32).toNat = 2 := rfl
        have hsize : UInt32.size = 4294967296 := rfl
        rw [hto2]; omega
      rw [hd_eq, pairStepU32_eq n op (i * 2 + 1) hdlt b]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i hi b
      have hdlt : i + 1 < 4294967296 := by omega
      rw [hcast1 i hdlt, pairStepU32_eq n op (i + 1) hdlt b]

/-! ## Ready-made `RightComm` witnesses across numeric types -/

theorem rcomm_const {α : Type v} {β : Type u} (g : β → β) :
    ∀ (b : β) (_x _y : α), g (g b) = g (g b) := fun _ _ _ => rfl

theorem rcomm_nat_add {α : Type v} (w : α → Nat) :
    ∀ (b : Nat) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y; omega

theorem rcomm_nat_mul {α : Type v} (w : α → Nat) :
    ∀ (b : Nat) (x y : α), (b * w x) * w y = (b * w y) * w x := by
  intro b x y; rw [Nat.mul_assoc, Nat.mul_comm (w x) (w y), ← Nat.mul_assoc]

theorem rcomm_nat_max {α : Type v} (w : α → Nat) :
    ∀ (b : Nat) (x y : α), max (max b (w x)) (w y) = max (max b (w y)) (w x) := by
  intro b x y; omega

theorem rcomm_nat_min {α : Type v} (w : α → Nat) :
    ∀ (b : Nat) (x y : α), min (min b (w x)) (w y) = min (min b (w y)) (w x) := by
  intro b x y; omega

theorem rcomm_int_add {α : Type v} (w : α → Int) :
    ∀ (b : Int) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y; omega

theorem rcomm_int_mul {α : Type v} (w : α → Int) :
    ∀ (b : Int) (x y : α), (b * w x) * w y = (b * w y) * w x := by
  intro b x y; rw [Int.mul_assoc, Int.mul_comm (w x) (w y), ← Int.mul_assoc]

theorem rcomm_int_max {α : Type v} (w : α → Int) :
    ∀ (b : Int) (x y : α), max (max b (w x)) (w y) = max (max b (w y)) (w x) := by
  intro b x y
  simp only [Int.max_def]
  by_cases h1 : b ≤ w x <;> by_cases h2 : b ≤ w y <;> by_cases h3 : w x ≤ w y <;> by_cases h4 : w y ≤ w x <;>
    simp_all <;> omega

theorem rcomm_int_min {α : Type v} (w : α → Int) :
    ∀ (b : Int) (x y : α), min (min b (w x)) (w y) = min (min b (w y)) (w x) := by
  intro b x y
  simp only [Int.min_def]
  by_cases h1 : b ≤ w x <;> by_cases h2 : b ≤ w y <;> by_cases h3 : w x ≤ w y <;> by_cases h4 : w y ≤ w x <;>
    simp_all <;> omega

theorem rcomm_u64_add {α : Type v} (w : α → UInt64) :
    ∀ (b : UInt64) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, BitVec.add_assoc, BitVec.add_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u64_mul {α : Type v} (w : α → UInt64) :
    ∀ (b : UInt64) (x y : α), (b * w x) * w y = (b * w y) * w x := by
  intro b x y
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_mul, BitVec.mul_assoc, BitVec.mul_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u64_xor {α : Type v} (w : α → UInt64) :
    ∀ (b : UInt64) (x y : α), (b ^^^ w x) ^^^ w y = (b ^^^ w y) ^^^ w x := by
  intro b x y
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u64_or {α : Type v} (w : α → UInt64) :
    ∀ (b : UInt64) (x y : α), (b ||| w x) ||| w y = (b ||| w y) ||| w x := by
  intro b x y
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_or, BitVec.or_assoc, BitVec.or_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u64_and {α : Type v} (w : α → UInt64) :
    ∀ (b : UInt64) (x y : α), (b &&& w x) &&& w y = (b &&& w y) &&& w x := by
  intro b x y
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, BitVec.and_assoc, BitVec.and_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u32_add {α : Type v} (w : α → UInt32) :
    ∀ (b : UInt32) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_add, BitVec.add_assoc, BitVec.add_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u32_mul {α : Type v} (w : α → UInt32) :
    ∀ (b : UInt32) (x y : α), (b * w x) * w y = (b * w y) * w x := by
  intro b x y
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_mul, BitVec.mul_assoc, BitVec.mul_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u32_xor {α : Type v} (w : α → UInt32) :
    ∀ (b : UInt32) (x y : α), (b ^^^ w x) ^^^ w y = (b ^^^ w y) ^^^ w x := by
  intro b x y
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u32_or {α : Type v} (w : α → UInt32) :
    ∀ (b : UInt32) (x y : α), (b ||| w x) ||| w y = (b ||| w y) ||| w x := by
  intro b x y
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, BitVec.or_assoc, BitVec.or_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_u32_and {α : Type v} (w : α → UInt32) :
    ∀ (b : UInt32) (x y : α), (b &&& w x) &&& w y = (b &&& w y) &&& w x := by
  intro b x y
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, BitVec.and_assoc, BitVec.and_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_i64_add {α : Type v} (w : α → Int64) :
    ∀ (b : Int64) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, BitVec.add_assoc, BitVec.add_comm (w x).toBitVec (w y).toBitVec]

theorem rcomm_i32_add {α : Type v} (w : α → Int32) :
    ∀ (b : Int32) (x y : α), (b + w x) + w y = (b + w y) + w x := by
  intro b x y
  apply Int32.toBitVec_inj.mp
  simp only [Int32.toBitVec_add, BitVec.add_assoc, BitVec.add_comm (w x).toBitVec (w y).toBitVec]

/-! ## Pointwise step normalizers for modulo tests, candidate offsets, and symmetric operators -/

theorem ite_beq_zero_swap {α : Type v} {β : Type u} [BEq α] [LawfulBEq α] (r z : α) (t e : β) :
    (if z == r then t else e) = (if r == z then t else e) := by
  by_cases h : r == z
  · have hr : r = z := beq_iff_eq.mp h
    subst hr; simp
  · have h2 : (z == r) = false := by
      apply Bool.eq_false_iff.mpr
      intro hzr; exact h (beq_iff_eq.mpr (beq_iff_eq.mp hzr).symm)
    have h1 : (r == z) = false := Bool.eq_false_iff.mpr h
    rw [h1, h2]

theorem ite_bne_swap {α : Type v} {β : Type u} [BEq α] (r z : α) (t e : β) :
    (if r != z then e else t) = (if r == z then t else e) := by
  show (if !(r == z) = true then e else t) = (if (r == z) = true then t else e)
  cases r == z <;> rfl

theorem ite_prop_eq_beq {α : Type v} {β : Type u} [DecidableEq α] (r z : α) (t e : β) :
    (if r = z then t else e) = (if r == z then t else e) := by
  by_cases h : r = z
  · subst h; simp
  · have hb : (r == z) = false := beq_eq_false_iff_ne.mpr h
    simp [h, hb]

theorem ite_prop_eq_swap_beq {α : Type v} {β : Type u} [DecidableEq α] (r z : α) (t e : β) :
    (if z = r then t else e) = (if r == z then t else e) := by
  by_cases h : r = z
  · subst h; simp
  · have h2 : ¬ z = r := fun hzr => h hzr.symm
    have hb : (r == z) = false := beq_eq_false_iff_ne.mpr h
    simp [h2, hb]

theorem one_add_nat (i : Nat) : 1 + i = i + 1 := Nat.add_comm 1 i
theorem one_add_u64 (x : UInt64) : 1 + x = x + 1 := UInt64.add_comm 1 x
theorem one_add_u32 (x : UInt32) : 1 + x = x + 1 := UInt32.add_comm 1 x

theorem succ_toU64_of_lt (n : UInt64) (i : Nat) (hi : i < n.toNat) :
    (i + 1).toUInt64 = i.toUInt64 + 1 := by
  have hnlt : n.toNat < 18446744073709551616 := n.toBitVec.isLt
  apply UInt64.toNat_inj.mp
  rw [toU64_toNat_of_lt (by omega), UInt64.toNat_add, toU64_toNat_of_lt (by omega), UInt64.toNat_one]
  have hsize : UInt64.size = 18446744073709551616 := rfl
  omega

theorem one_add_toU64_of_lt (n : UInt64) (i : Nat) (hi : i < n.toNat) :
    (1 + i).toUInt64 = i.toUInt64 + 1 := by
  rw [Nat.add_comm 1 i, succ_toU64_of_lt n i hi]

theorem succ_toU32_of_lt (n : UInt32) (i : Nat) (hi : i < n.toNat) :
    (i + 1).toUInt32 = i.toUInt32 + 1 := by
  have hnlt : n.toNat < 4294967296 := n.toBitVec.isLt
  apply UInt32.toNat_inj.mp
  rw [toU32_toNat_of_lt (by omega), UInt32.toNat_add, toU32_toNat_of_lt (by omega), UInt32.toNat_one]
  have hsize : UInt32.size = 4294967296 := rfl
  omega

theorem one_add_toU32_of_lt (n : UInt32) (i : Nat) (hi : i < n.toNat) :
    (1 + i).toUInt32 = i.toUInt32 + 1 := by
  rw [Nat.add_comm 1 i, succ_toU32_of_lt n i hi]

theorem comm_nat_add (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem comm_nat_mul (a b : Nat) : a * b = b * a := Nat.mul_comm a b
theorem comm_int_add (a b : Int) : a + b = b + a := Int.add_comm a b
theorem comm_int_mul (a b : Int) : a * b = b * a := Int.mul_comm a b
theorem comm_u64_add (a b : UInt64) : a + b = b + a := UInt64.add_comm a b
theorem comm_u64_mul (a b : UInt64) : a * b = b * a := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.mul_comm]
theorem comm_u64_xor (a b : UInt64) : a ^^^ b = b ^^^ a := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.xor_comm]
theorem comm_u64_or (a b : UInt64) : a ||| b = b ||| a := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.or_comm]
theorem comm_u64_and (a b : UInt64) : a &&& b = b &&& a := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.and_comm]
theorem comm_u32_add (a b : UInt32) : a + b = b + a := UInt32.add_comm a b
theorem comm_u32_mul (a b : UInt32) : a * b = b * a := by
  apply UInt32.toBitVec_inj.mp; simp [BitVec.mul_comm]
theorem comm_u32_xor (a b : UInt32) : a ^^^ b = b ^^^ a := by
  apply UInt32.toBitVec_inj.mp; simp [BitVec.xor_comm]
theorem comm_u32_or (a b : UInt32) : a ||| b = b ||| a := by
  apply UInt32.toBitVec_inj.mp; simp [BitVec.or_comm]
theorem comm_u32_and (a b : UInt32) : a &&& b = b &&& a := by
  apply UInt32.toBitVec_inj.mp; simp [BitVec.and_comm]
theorem comm_i64_add (a b : Int64) : a + b = b + a := by
  apply Int64.toBitVec_inj.mp; simp [BitVec.add_comm]
theorem comm_i32_add (a b : Int32) : a + b = b + a := by
  apply Int32.toBitVec_inj.mp; simp [BitVec.add_comm]

end LeanNative.Driver.DivisorLaws
