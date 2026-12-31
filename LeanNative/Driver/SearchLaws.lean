/-! # Where a loop to the first hit can start, in data that stays true

A loop goes from one index to the next until the test `p` holds. If `p` stays true once it is true, `skip` gives an index from which the loop
gives the same: it probes 63 places ahead, and if there is no hit up to there, at distances that double, and then halves. A hit that is near
is left to the loop. Any function that goes on where `p` does not hold can start there (`loop_eq`), whatever it gives at a hit and at the
end. All together tests at most once more than the loop alone (`tests_le`). -/

namespace LeanNative.Driver.SearchLaws

universe u

/-- The first index from `i` on with `p`, or `n`. -/
def scan (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat) : Nat :=
  if h : i < n then if p i h then i else scan n p (i + 1) else n
termination_by n - i

/-- The first index from `lo` on with `p`, if it is at most `hi`. `fuel` is for the kernel: with `hi - lo` it is enough. -/
def halve (n : Nat) (p : (i : Nat) → i < n → Bool) (fuel lo hi : Nat) (le : hi ≤ n) : Nat :=
  match fuel with
  | 0 => lo
  | fuel + 1 =>
    if h : lo < hi then
      if p ((lo + hi) / 2) (by omega) then halve n p fuel lo ((lo + hi) / 2) (by omega) else halve n p fuel ((lo + hi) / 2 + 1) hi le
    else lo

/-- Probes behind `lo` at distances that double, then `halve` in front of the first hit. -/
def gallop (n : Nat) (p : (i : Nat) → i < n → Bool) (fuel lo step : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel + 1 =>
    if h : lo + step < n then
      if p (lo + step) h then halve n p step lo (lo + step) (Nat.le_of_lt h) else gallop n p fuel (lo + step + 1) (2 * step + 1)
    else halve n p (n - lo) lo n (Nat.le_refl n)

/-- The rest of `skip` if there is no hit up to `i + 63`. It is apart so that the short part is inlined, which is all that a near hit needs. -/
def far (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat) : Nat := if n ≤ 4294967295 then gallop n p (n - i) (i + 64) 63 else i

/-- An index from `i` on with no hit before it, from which it is not far to the first one. The loop only compares
`n`, and `i` can be big too. So `skip` calculates with each of them only if it is small. -/
def skip (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat) : Nat :=
  if i ≤ 4294967295 then
    if h : i + 63 < n then if p (i + 63) h then i else far n p i else i
  else i

/-- `p` stays true once it is true. -/
def Stays (n : Nat) (p : (i : Nat) → i < n → Bool) : Prop := ∀ i (h : i + 1 < n), p i (by omega) → p (i + 1) h

/-- `r` is the first index from `i` on with `p`, or `n`. -/
def First (n : Nat) (p : (i : Nat) → i < n → Bool) (i r : Nat) : Prop :=
  i ≤ r ∧ r ≤ n ∧ (∀ j (h : j < n), i ≤ j → j < r → p j h = false) ∧ (∀ h : r < n, p r h = true)

variable {n : Nat} {p : (i : Nat) → i < n → Bool}

theorem Stays.le (hm : Stays n p) {i j : Nat} (hi : i < n) (hj : j < n) (le : i ≤ j) (hp : p i hi = true) : p j hj = true := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact hp
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le le with a | rfl
    · exact hm j hj (ih (by omega) (by omega))
    · exact hp

theorem Stays.before (hm : Stays n p) {i j : Nat} (hi : i < n) (hj : j < n) (le : i ≤ j) (hp : p j hj = false) : p i hi = false := by
  cases h : p i hi with
  | false => rfl
  | true => rw [hm.le hi hj le h] at hp; exact hp

theorem halve_first (hm : Stays n p) (s fuel lo hi : Nat) (le : hi ≤ n) (enough : hi - lo ≤ fuel) (a : s ≤ lo) (b : lo ≤ hi)
    (no : ∀ j (h : j < n), s ≤ j → j < lo → p j h = false) (yes : ∀ h : hi < n, p hi h = true) :
    First n p s (halve n p fuel lo hi le) := by
  fun_induction halve n p fuel lo hi le with
  | case1 lo hi le => obtain rfl : lo = hi := by omega
                      exact ⟨a, le, no, yes⟩
  | case2 lo hi le fuel h hp ih => exact ih (by omega) a (by omega) no fun _ => hp
  | case3 lo hi le fuel h hp ih =>
    exact ih (by omega) (by omega) (by omega) (fun j hj _ c => hm.before hj (by omega) (by omega) ((Bool.not_eq_true _).mp hp)) yes
  | case4 lo hi le fuel h => obtain rfl : lo = hi := by omega
                             exact ⟨a, le, no, yes⟩

theorem gallop_first (hm : Stays n p) (s fuel lo step : Nat) (enough : n - lo ≤ fuel) (a : s ≤ lo) (b : lo ≤ n)
    (no : ∀ j (h : j < n), s ≤ j → j < lo → p j h = false) : First n p s (gallop n p fuel lo step) := by
  fun_induction gallop n p fuel lo step with
  | case1 lo step => obtain rfl : lo = n := by omega
                     exact ⟨a, b, no, fun h => by omega⟩
  | case2 lo step fuel h hp => exact halve_first hm s _ lo _ _ (by omega) a (by omega) no fun _ => hp
  | case3 lo step fuel h hp ih =>
    exact ih (by omega) (by omega) (by omega) fun j hj _ c => hm.before hj h (by omega) (by simpa using hp)
  | case4 lo step fuel h => exact halve_first hm s _ lo n _ (Nat.le_refl _) a b no fun h => by omega

theorem skip_first (hm : Stays n p) (i : Nat) : i ≤ skip n p i ∧ ∀ j, i ≤ j → j < skip n p i → ∃ h : j < n, p j h = false := by
  have stay : i ≤ i ∧ ∀ j, i ≤ j → j < i → ∃ h : j < n, p j h = false := ⟨Nat.le_refl _, fun j a b => by omega⟩
  unfold skip far
  split <;> try exact stay
  split
  · rename_i h
    split <;> try exact stay
    split
    · rename_i no _
      obtain ⟨a, b, c, _⟩ := gallop_first hm i (n - i) (i + 64) 63 (by omega) (by omega) (by omega)
        fun j hj _ d => hm.before hj h (by omega) (by simpa using no)
      exact ⟨a, fun j d e => ⟨by omega, c j (by omega) d e⟩⟩
    · exact stay
  · exact stay

/-- A function that goes on where there is no hit gives the same from `skip`. -/
theorem loop_eq {β : Sort u} (g : Nat → β) (next : ∀ i h, p i h = false → g i = g (i + 1)) (hm : Stays n p) (i : Nat) : g i = g (skip n p i) := by
  obtain ⟨le, no⟩ := skip_first hm i
  generalize skip n p i = r at le no
  induction r with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le le with a | rfl
    · obtain ⟨h, hp⟩ := no r (by omega) (by omega)
      rw [ih (by omega) fun j c d => no j c (by omega)]; exact next r h hp
    · rfl

/-- `loop_eq` for a loop that ends where the proposition `P` holds, with its equation. -/
theorem first {β : Sort u} (g : Nat → β) (n : Nat) (P : (i : Nat) → i < n → Prop) (dec : ∀ i h, Decidable (P i h)) (hit : (i : Nat) → i < n → β) (none : Nat → β)
    (eq : ∀ i, g i = if h : i < n then @ite _ (P i h) (dec i h) (hit i h) (g (i + 1)) else none i)
    (stays : ∀ i (h : i + 1 < n), P i (Nat.lt_of_succ_lt h) → P (i + 1) h) (i : Nat) :
    g i = g (skip n (fun i h => @decide (P i h) (dec i h)) i) :=
  loop_eq g (fun i h hp => by rw [eq, dite_eq_left h, ite_eq_right (by simpa using hp)]) (fun i h hp => by simpa using stays i h (by simpa using hp)) i

/-- The same if the loop goes on where `P` holds. -/
theorem firstNot {β : Sort u} (g : Nat → β) (n : Nat) (P : (i : Nat) → i < n → Prop) (dec : ∀ i h, Decidable (P i h)) (hit : (i : Nat) → i < n → β) (none : Nat → β)
    (eq : ∀ i, g i = if h : i < n then @ite _ (P i h) (dec i h) (g (i + 1)) (hit i h) else none i)
    (stays : ∀ i (h : i + 1 < n), ¬ P i (Nat.lt_of_succ_lt h) → ¬ P (i + 1) h) (i : Nat) :
    g i = g (skip n (fun i h => !@decide (P i h) (dec i h)) i) :=
  loop_eq g (fun i h hp => by rw [eq, dite_eq_left h, ite_eq_left (by simpa using hp)]) (fun i h hp => by simpa using stays i h (by simpa using hp)) i

/-! ## How many tests -/

/-- How often `scan` tests. -/
def scanTests (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat) : Nat :=
  if h : i < n then if p i h then 1 else scanTests n p (i + 1) + 1 else 0
termination_by n - i

/-- How often `halve` and `gallop` test: their code with a count in the place of the result. -/
def halveTests (n : Nat) (p : (i : Nat) → i < n → Bool) (fuel lo hi : Nat) (le : hi ≤ n) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if h : lo < hi then
      if p ((lo + hi) / 2) (by omega) then halveTests n p fuel lo ((lo + hi) / 2) (by omega) + 1 else halveTests n p fuel ((lo + hi) / 2 + 1) hi le + 1
    else 0

def gallopTests (n : Nat) (p : (i : Nat) → i < n → Bool) (fuel lo step : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if h : lo + step < n then
      if p (lo + step) h then halveTests n p step lo (lo + step) (Nat.le_of_lt h) + 1 else gallopTests n p fuel (lo + step + 1) (2 * step + 1) + 1
    else halveTests n p (n - lo) lo n (Nat.le_refl n)

/-- How often `skip` tests, and then the loop from there. -/
def skipTests (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat) : Nat :=
  (if i ≤ 4294967295 then
    if h : i + 63 < n then if p (i + 63) h then 1 else if n ≤ 4294967295 then gallopTests n p (n - i) (i + 64) 63 + 1 else 1 else 0
  else 0) + scanTests n p (skip n p i)

theorem halveTests_le (k fuel lo hi : Nat) (le : hi ≤ n) (short : hi - lo < 2 ^ k) : halveTests n p fuel lo hi le ≤ k := by
  induction k generalizing fuel lo hi with
  | zero => cases fuel <;> unfold halveTests <;> simp <;> omega
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
    cases fuel <;> unfold halveTests
    · omega
    · split
      · split
        · have := ih ‹_› lo ((lo + hi) / 2) (by omega) (by omega); omega
        · have := ih ‹_› ((lo + hi) / 2 + 1) hi le (by omega); omega
      · omega

theorem scanTests_past (hm : Stays n p) (d i : Nat) (h : i + d < n) (no : p (i + d) h = false) :
    scanTests n p i = scanTests n p (i + d + 1) + (d + 1) := by
  induction d generalizing i with
  | zero => conv => lhs; unfold scanTests
            simp [no, show i < n by omega] at no ⊢
  | succ d ih =>
    have now := hm.before (show i < n by omega) h (by omega) no
    conv => lhs; unfold scanTests
    simp only [show i < n by omega, dite_true, now]
    have := ih (i + 1) (by omega) (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using no)
    simp only [show i + 1 + d + 1 = i + (d + 1) + 1 by omega] at this
    simp; omega

theorem scanTests_pos (i : Nat) (h : i < n) : 1 ≤ scanTests n p i := by
  unfold scanTests; simp only [h, dite_true]; split <;> omega

theorem gallopTests_le (hm : Stays n p) (k fuel lo step : Nat) (size : step + 1 = 2 ^ k) :
    gallopTests n p fuel lo step + k ≤ scanTests n p lo + step + 1 := by
  have small : ∀ k, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have twice : 1 ≤ k → 2 * k ≤ 2 ^ k := fun h => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := small j; have : 2 ^ (j + 1) = 2 * 2 ^ j := by omega
    omega
  induction fuel generalizing lo step k with
  | zero => unfold gallopTests; have := small k; omega
  | succ fuel ih =>
    unfold gallopTests
    have := small k
    have two : 2 * k ≤ 2 ^ k + 0 ∨ k = 0 := by rcases Nat.eq_zero_or_pos k with h | h; exact .inr h; exact .inl (by have := twice h; omega)
    split
    · split
      · have := halveTests_le (p := p) k step lo (lo + step) (by omega) (by omega)
        have := scanTests_pos (p := p) lo (by omega)
        omega
      · rename_i h no
        have e := scanTests_past hm step lo h (by simpa using no)
        have t : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
        have := ih (k + 1) (lo + step + 1) (2 * step + 1) (by omega) (fun _ => by have := small k; omega)
        omega
    · have := halveTests_le (p := p) k (n - lo) lo n (Nat.le_refl n) (by omega)
      omega

/-- At a first hit, or at the end, the loop tests at most once. -/
theorem First.tests {s r : Nat} (f : First n p s r) : scanTests n p r ≤ 1 := by
  obtain ⟨_, _, _, yes⟩ := f
  unfold scanTests; split
  · rw [ite_eq_left (yes ‹_›)]; omega
  · omega

/-- `skip`, and the loop from there, test at most once more than the loop alone. -/
theorem tests_le (hm : Stays n p) (i : Nat) : skipTests n p i ≤ scanTests n p i + 1 := by
  unfold skipTests
  by_cases a : i ≤ 4294967295
  case neg => simp only [skip, a, ite_false]; omega
  simp only [skip, a, ite_true]
  by_cases h : i + 63 < n
  · by_cases hp : p (i + 63) h
    · simp only [h, hp, dite_true, ite_true]; omega
    · by_cases b : n ≤ 4294967295
      case neg => simp only [far, h, hp, b, dite_true, ite_false]; simp; omega
      have no : p (i + 63) h = false := by simpa using hp
      have e := scanTests_past hm 63 i h no
      have g := gallopTests_le hm 6 (n - i) (i + 64) 63 rfl
      have f := (gallop_first hm i (n - i) (i + 64) 63 (by omega) (by omega) (by omega) fun j hj _ d => hm.before hj h (by omega) no).tests
      simp only [show i + 63 + 1 = i + 64 by omega] at e
      simp only [far, h, no, b, dite_true, ite_true]
      simp; omega
  · simp only [h, dite_false]; omega

end LeanNative.Driver.SearchLaws
