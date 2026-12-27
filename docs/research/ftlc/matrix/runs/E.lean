/-! Two general theorems for proposals P1 and P3, proved here, and what they give at run time. No axioms beyond Lean's own. -/

/-- A loop over `Nat` counting down, any state, any body that may use the counter. -/
@[specialize] def loopN {σ : Type} (f : σ → Nat → σ) : Nat → σ → σ
  | 0, s => s
  | k+1, s => loopN f k (f s k)

theorem pred_lt {w : UInt64} (h : ¬ w = 0) : (w - 1).toNat = w.toNat - 1 := by
  have : w.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega

/-- The same loop with a word counter; the body gets the word. -/
@[specialize] def loopW {σ : Type} (g : σ → UInt64 → σ) (w : UInt64) (s : σ) : σ :=
  if h : w = 0 then s else loopW g (w - 1) (g s (w - 1))
termination_by w.toNat
decreasing_by
  have : w.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  rw [pred_lt h]; omega

/-- P1: one theorem for every state and every body that agrees on words. -/
theorem loopW_eq {σ : Type} (f : σ → Nat → σ) (g : σ → UInt64 → σ) (hg : ∀ s w, g s w = f s w.toNat)
    (n : Nat) : ∀ (w : UInt64) (s : σ), w.toNat = n → loopW g w s = loopN f n s := by
  induction n with
  | zero => intro w s h; rw [loopW]; have : w = 0 := UInt64.toNat_inj.mp (by simpa using h); simp [this, loopN]
  | succ n ih =>
    intro w s h
    have h0 : ¬ w = 0 := by intro e; simp [e] at h
    have hp : (w - 1).toNat = n := by rw [pred_lt h0]; omega
    rw [loopW, dite_eq_right h0, ih _ _ hp, hg, hp]; rfl

/-- P1 with the widest guard, `n < 2^64`: outside the word range the old loop runs. -/
theorem guarded {σ : Type} (f : σ → Nat → σ) (g : σ → UInt64 → σ) (hg : ∀ s w, g s w = f s w.toNat) (n : Nat) (s : σ) :
    (if n < 2^64 then loopW g n.toUInt64 s else loopN f n s) = loopN f n s := by
  split
  · next h => exact loopW_eq f g hg n _ s (by simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega)
  · rfl

/-- P1 with the guard that the proposal asks for, `n < 2^63`: these are the values that a tagged `Nat` can hold. -/
theorem guarded63 {σ : Type} (f : σ → Nat → σ) (g : σ → UInt64 → σ) (hg : ∀ s w, g s w = f s w.toNat) (n : Nat) (s : σ) :
    (if n < 2^63 then loopW g n.toUInt64 s else loopN f n s) = loopN f n s := by
  split
  · next h => exact loopW_eq f g hg n _ s (by simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega)
  · rfl

/-- P3: steps as data `M` that act on states `X`. The only demand: `mul p q` acts as "first q, then p". -/
class Acts (M X : Type) where
  act : M → X → X
  mul : M → M → M
  act_mul : ∀ p q x, act (mul p q) x = act p (act q x)
open Acts
def rep {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => rep f n (f x)
theorem rep_two {M X} [Acts M X] (p : M) : ∀ n (x : X), rep (act p) (2*n) x = rep (act (X := X) (mul X p p)) n x := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; show rep (act p) (2*n+1+1) x = _; simp only [rep]; rw [ih, act_mul]
/-- n steps in about log2 n rounds. -/
@[specialize] def fast {M X} [Acts M X] (p : M) (n : Nat) (x : X) : X :=
  if n = 0 then x else fast (mul X p p) (n / 2) (if n % 2 = 1 then act p x else x)
termination_by n
theorem fast_eq {M X} [Acts M X] : ∀ n (p : M) (x : X), fast p n x = rep (act p) n x := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ih =>
    intro p x; rw [fast]; split
    · next h => subst h; rfl
    · next h =>
      rw [ih (n/2) (by omega), ← rep_two]; split
      · next o => obtain ⟨m, hm⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
                  subst hm; rw [show (2*m+1)/2 = m by omega]; rfl
      · next o => rw [show 2*(n/2) = n by omega]

/-- Instance 1: x ↦ a*x+b. Covers sums of a constant, products, geometric sums, linear generators. -/
structure Aff where
  a : UInt64
  b : UInt64
instance : Acts Aff UInt64 where
  act p x := p.a * x + p.b
  mul p q := ⟨p.a * q.a, p.a * q.b + p.b⟩
  act_mul p q x := by simp [UInt64.mul_add, UInt64.mul_assoc, UInt64.add_assoc]
/-- Instance 2: keep some bits, flip some. Covers repeated and, or, xor with constants. -/
structure Msk where
  k : UInt64
  f : UInt64
instance : Acts Msk UInt64 where
  act p x := (x &&& p.k) ^^^ p.f
  mul p q := ⟨q.k &&& p.k, (q.f &&& p.k) ^^^ p.f⟩
  act_mul p q x := by
    apply UInt64.toBitVec_inj.mp; simp; ext i hi; simp; cases (x.toBitVec[i]) <;> cases (p.k.toBitVec[i]) <;> cases (q.k.toBitVec[i]) <;> simp
/-- Instance 3: two values that feed each other linearly (Fibonacci, sum of a running sum, counter and total). -/
structure Lin2 where
  (a b e c d f : UInt64)
instance : Acts Lin2 (UInt64 × UInt64) where
  act p x := (p.a * x.1 + p.b * x.2 + p.e, p.c * x.1 + p.d * x.2 + p.f)
  mul p q := ⟨p.a*q.a + p.b*q.c, p.a*q.b + p.b*q.d, p.a*q.e + p.b*q.f + p.e,
              p.c*q.a + p.d*q.c, p.c*q.b + p.d*q.d, p.c*q.e + p.d*q.f + p.f⟩
  act_mul p q x := by
    simp only [Prod.mk.injEq]; constructor <;>
    simp only [UInt64.mul_add, UInt64.add_mul, UInt64.mul_assoc] <;> ac_rfl
-- planted fault: with the factors in the wrong order the instance must not be provable
example (p q : Aff) (x : UInt64) : True := by
  fail_if_success
    have : p.a * q.a * x + (q.a * p.b + q.b) = p.a * (q.a * x + q.b) + p.b := by
      simp [UInt64.mul_add, UInt64.mul_assoc, UInt64.add_assoc]
  trivial
#guard (3 * 5 * 1 + (5 * 1 + 7) : UInt64) != 3 * (5 * 1 + 7) + 1

#print axioms guarded
#print axioms guarded63
#print axioms fast_eq

@[noinline] def linN (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | k+1 => linN k (a + 3)
@[noinline] def twoN (n : Nat) (x a : UInt64) : UInt64 := match n with | 0 => a + x | k+1 => twoN k (x + 1) (a + 3)
@[noinline] def geoN (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | k+1 => geoN k (a * 3 + 1)
theorem down {w : UInt64} (h : ¬ w = 0) : (w - 1).toNat < w.toNat := by
  have : w.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  rw [pred_lt h]; omega
@[noinline] def linW (w a : UInt64) : UInt64 := if h : w = 0 then a else linW (w-1) (a + 3)
termination_by w.toNat
decreasing_by exact down h
@[noinline] def twoW (w x a : UInt64) : UInt64 := if h : w = 0 then a + x else twoW (w-1) (x+1) (a + 3)
termination_by w.toNat
decreasing_by exact down h
@[noinline] def geoW (w a : UInt64) : UInt64 := if h : w = 0 then a else geoW (w-1) (a * 3 + 1)
termination_by w.toNat
decreasing_by exact down h
@[noinline] def geoF (n : Nat) (a : UInt64) : UInt64 := fast (⟨3, 1⟩ : Aff) n a
@[noinline] def fibN (n : Nat) (x y : UInt64) : UInt64 := match n with | 0 => x | k+1 => fibN k y (x + y)
@[noinline] def fibF (n : Nat) (x y : UInt64) : UInt64 := (fast (⟨0, 1, 0, 1, 1, 0⟩ : Lin2) n (x, y)).1

@[noinline] def timed (name : String) (f : Unit → UInt64) : IO Unit := do
  let mut best := 1000000000000
  let mut r : UInt64 := 0
  for _ in [0:11] do
    let t0 ← IO.monoNanosNow
    r := f ()
    if r == 12345678912345 then IO.println "x"
    let t1 ← IO.monoNanosNow
    best := min best (t1 - t0)
  IO.println s!"{name} {best} {r}"
def main (args : List String) : IO Unit := do
  let n := 20000000 + args.length
  let w := n.toUInt64
  timed "linear_nat " fun _ => linN n 1
  timed "linear_word" fun _ => linW w 1
  timed "two_nat    " fun _ => twoN n 1 1
  timed "two_word   " fun _ => twoW w 1 1
  timed "geom_nat   " fun _ => geoN n 1
  timed "geom_word  " fun _ => geoW w 1
  timed "geom_fast  " fun _ => geoF n 1
  timed "fib_nat    " fun _ => fibN n 0 1
  timed "fib_fast   " fun _ => fibF n 0 1
