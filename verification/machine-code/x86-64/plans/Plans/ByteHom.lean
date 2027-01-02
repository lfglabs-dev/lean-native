import Plans.ByteFold

/-!
# Steps that can be split

A fold over bytes goes in blocks if one step is `s ↦ φ s ⋄ g b`, where `⋄` is an addition or an exclusive or and `φ` respects it. Then the state
behind two pieces is `φ^|second| (first) ⋄ second`, and the pieces can be computed side by side. `homOf` looks for `φ` in the term of a step: a factor, or a
matrix over GF(2) with one column for each bit. What it finds is right (`homOf_den`); what it does not find has no split.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-- `mul a` is `x ↦ x * a`, for sums. `cols cs` is the exclusive or of those `cs[k]` for which bit `k` of `x` is set. -/
inductive Hom where
  | mul (a : Nat)
  | cols (cs : List Nat)
  deriving Repr, DecidableEq

variable {n : Nat}

def colsAt (x : BitVec n) : List Nat → Nat → BitVec n
  | [], _ => 0
  | c :: cs, k => colsAt x cs (k + 1) ^^^ onBit x k (BitVec.ofNat n c)

def Hom.op : Hom → Op
  | .mul _ => .add
  | .cols _ => .xor

def Hom.act (h : Hom) (x : BitVec n) : BitVec n :=
  match h with
  | .mul a => x * BitVec.ofNat n a
  | .cols cs => colsAt x cs 0

def Hom.ok (n : Nat) : Hom → Bool
  | .mul _ => true
  | .cols cs => decide (cs.length ≤ n)

/-- `⋄`. -/
def Hom.join (h : Hom) (x y : BitVec n) : BitVec n := h.op.den x y

/-! ## Laws -/

theorem onBit_xor (x y c : BitVec n) (k : Nat) : onBit (x ^^^ y) k c = onBit x k c ^^^ onBit y k c := by
  unfold onBit
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD k <;> cases y.getLsbD k <;> simp

theorem xor_four (a b c d : BitVec n) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_comm b c, BitVec.xor_assoc c]

theorem colsAt_xor (x y : BitVec n) : ∀ (cs : List Nat) (k : Nat), colsAt (x ^^^ y) cs k = colsAt x cs k ^^^ colsAt y cs k
  | [], _ => by simp [colsAt]
  | c :: cs, k => by rw [colsAt, colsAt_xor x y cs, onBit_xor, colsAt, colsAt, xor_four]

theorem colsAt_zero : ∀ (cs : List Nat) (k : Nat), colsAt (0 : BitVec n) cs k = 0
  | [], _ => rfl
  | c :: cs, k => by rw [colsAt, colsAt_zero cs]; simp [onBit]

theorem join_assoc (h : Hom) (x y z : BitVec n) : h.join (h.join x y) z = h.join x (h.join y z) := by
  cases h
  · exact BitVec.add_assoc x y z
  · exact BitVec.xor_assoc x y z
theorem join_comm (h : Hom) (x y : BitVec n) : h.join x y = h.join y x := by
  cases h
  · exact BitVec.add_comm x y
  · exact BitVec.xor_comm x y
theorem join_zero (h : Hom) (x : BitVec n) : h.join x 0 = x := by
  cases h
  · exact BitVec.add_zero x
  · exact BitVec.xor_zero
theorem zero_join (h : Hom) (x : BitVec n) : h.join 0 x = x := (join_comm h 0 x).trans (join_zero h x)
theorem act_join (h : Hom) (x y : BitVec n) : h.act (h.join x y) = h.join (h.act x) (h.act y) := by
  cases h
  · exact BitVec.add_mul
  · exact colsAt_xor x y _ 0
theorem act_zero (h : Hom) : h.act (0 : BitVec n) = 0 := by
  cases h
  · exact BitVec.zero_mul
  · exact colsAt_zero _ 0

/-- `φ` `k` times. -/
def Hom.pow (h : Hom) : Nat → BitVec n → BitVec n
  | 0, x => x
  | k + 1, x => h.act (h.pow k x)

theorem pow_join (h : Hom) (x y : BitVec n) : ∀ k, h.pow k (h.join x y) = h.join (h.pow k x) (h.pow k y)
  | 0 => rfl
  | k + 1 => by rw [Hom.pow, pow_join h x y k, act_join]; rfl
theorem pow_zero (h : Hom) : ∀ k, h.pow k (0 : BitVec n) = 0
  | 0 => rfl
  | k + 1 => by rw [Hom.pow, pow_zero h k, act_zero]
theorem pow_add (h : Hom) (x : BitVec n) (j : Nat) : ∀ k, h.pow (j + k) x = h.pow k (h.pow j x)
  | 0 => rfl
  | k + 1 => congrArg h.act (pow_add h x j k)
theorem pow_comm (h : Hom) (x : BitVec n) (j k : Nat) : h.pow j (h.pow k x) = h.pow k (h.pow j x) := by
  rw [← pow_add, ← pow_add, Nat.add_comm]

/-! ## Powers of two, by squaring -/

/-- `colsAt` on numbers. -/
def colsNat (x : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, k => colsNat x cs (k + 1) ^^^ bif x.testBit k then c else 0

def Hom.sq (n : Nat) : Hom → Hom
  | .mul a => .mul (a * a % 2 ^ n)
  | .cols cs => .cols (cs.map fun c => colsNat c cs 0)

def Hom.pow2 (n : Nat) (h : Hom) : Nat → Hom
  | 0 => h
  | e + 1 => (h.pow2 n e).sq n

theorem colsNat_ofNat (x : Nat) : ∀ (cs : List Nat) (k : Nat), k + cs.length ≤ n →
    BitVec.ofNat n (colsNat x cs k) = colsAt (BitVec.ofNat n x) cs k
  | [], _, _ => rfl
  | c :: cs, k, h => by
    rw [List.length_cons] at h
    rw [colsNat, ofNat_xor, colsNat_ofNat x cs (k + 1) (by omega), colsAt]
    congr 1
    rw [onBit, BitVec.getLsbD_ofNat, decide_eq_true (show k < n by omega), Bool.true_and]
    cases x.testBit k <;> rfl

theorem colsAt_onBit (x c : BitVec n) (j : Nat) (ds : List Nat) : colsAt (onBit x j c) ds 0 = onBit x j (colsAt c ds 0) := by
  unfold onBit; split
  · rfl
  · exact colsAt_zero ds 0

/-- A map that respects the exclusive or goes into the columns. -/
theorem colsAt_through (x : BitVec n) {f : Nat → Nat} {G : BitVec n → BitVec n} (hf : ∀ c, BitVec.ofNat n (f c) = G (BitVec.ofNat n c)) (h0 : G 0 = 0)
    (hG : ∀ a b, G (a ^^^ b) = G a ^^^ G b) : ∀ (cs : List Nat) (k : Nat), colsAt x (cs.map f) k = G (colsAt x cs k)
  | [], _ => h0.symm
  | c :: cs, k => by
    rw [List.map_cons, colsAt, colsAt_through x hf h0 hG cs, colsAt, hG, hf]
    congr 1
    unfold onBit; split
    · rfl
    · exact h0.symm

theorem colsAt_map (x : BitVec n) {ds : List Nat} (hd : ds.length ≤ n) (cs : List Nat) (k : Nat) :
    colsAt x (cs.map fun c => colsNat c ds 0) k = colsAt (colsAt x cs k) ds 0 :=
  colsAt_through x (G := fun y => colsAt y ds 0) (fun c => colsNat_ofNat c ds 0 (by omega)) (colsAt_zero ds 0) (fun a b => colsAt_xor a b ds 0) cs k

theorem act_sq {h : Hom} (ok : h.ok n = true) (x : BitVec n) : (h.sq n).act x = h.act (h.act x) := by
  cases h with
  | mul a =>
    show x * BitVec.ofNat n (a * a % 2 ^ n) = x * BitVec.ofNat n a * BitVec.ofNat n a
    rw [BitVec.mul_assoc, ← BitVec.ofNat_mul]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp
  | cols cs => exact colsAt_map x (of_decide_eq_true ok) cs 0

theorem ok_sq {h : Hom} (ok : h.ok n = true) : (h.sq n).ok n = true := by
  cases h with
  | mul => rfl
  | cols cs => show decide ((cs.map _).length ≤ n) = true; rw [List.length_map]; exact ok
theorem ok_pow2 {h : Hom} (ok : h.ok n = true) : ∀ e, (h.pow2 n e).ok n = true
  | 0 => ok
  | e + 1 => ok_sq (ok_pow2 ok e)
theorem op_pow2 (h : Hom) : ∀ e, (h.pow2 n e).op = h.op
  | 0 => rfl
  | e + 1 => by
    rw [← op_pow2 h e, Hom.pow2]; cases h.pow2 n e <;> rfl

theorem act_pow2 {h : Hom} (ok : h.ok n = true) : ∀ (e : Nat) (x : BitVec n), (h.pow2 n e).act x = h.pow (2 ^ e) x
  | 0, _ => rfl
  | e + 1, x => by
    rw [Hom.pow2, act_sq (ok_pow2 ok e), act_pow2 ok e, act_pow2 ok e, ← pow_add, Nat.pow_succ, Nat.mul_two]

/-! ## The step of a term -/

/-- No state word occurs. -/
def BTerm.free : {k : Kind} → BTerm n k → Bool
  | _, .st _ => false
  | _, .byte | _, .lit _ | _, .bool _ => true
  | _, .bin _ a b | _, .cmp _ a b | _, .and a b | _, .or a b => a.free && b.free
  | _, .ite c a b => c.free && a.free && b.free
  | _, .tab _ i => i.free
  | _, .not a => a.free

theorem BTerm.free_den (σ τ : Nat → BitVec n) (b : BitVec 8) {k : Kind} (t : BTerm n k) (h : t.free = true) : t.den σ b = t.den τ b := by
  induction t with
  | st => exact nomatch h
  | byte | lit | bool => rfl
  | bin _ _ _ ha hb | cmp _ _ _ ha hb | and _ _ ha hb | or _ _ ha hb =>
    rw [free, Bool.and_eq_true] at h; simp only [den, ha h.1, hb h.2]
  | ite _ _ _ hc ha hb =>
    rw [free, Bool.and_eq_true, Bool.and_eq_true] at h; simp only [den, hc h.1.1, ha h.1.2, hb h.2]
  | tab _ _ ha => simp only [den, ha h]
  | not _ ha => simp only [den, ha h]

/-- The state that is 0. -/
def zeroSt : Nat → BitVec n := fun _ => 0

/-- The factor of state word 0. It is for words; the kind is an argument only for the recursion. -/
def BTerm.factor : {k : Kind} → BTerm n k → Option Nat
  | _, .st i => if i = 0 then some 1 else none
  | _, .bin .add a b => do return ((← a.factor) + (← b.factor)) % 2 ^ n
  | _, .bin .sub a b => do return ((← a.factor) + (2 ^ n - (← b.factor) % 2 ^ n)) % 2 ^ n
  | _, .bin .mul a (.lit v) => do return (← a.factor) * v % 2 ^ n
  | _, .bin .mul (.lit v) a => do return (← a.factor) * v % 2 ^ n
  | _, .bin .shl a (.lit v) => if v < n then do return (← a.factor) * 2 ^ v % 2 ^ n else none
  | _, .ite c a b => do
    let x ← a.factor
    let y ← b.factor
    if c.free ∧ x = y then return x else none
  | _, t => if t.free then some 0 else none

def rowList (T : List Nat) (k : Nat) : List Nat := (List.range k).map (rowOf T)

/-- The columns of state word 0. -/
def BTerm.columns : {k : Kind} → BTerm n k → Option (List Nat)
  | _, .st i => if i = 0 then some ((List.range n).map (2 ^ ·)) else none
  | _, .bin .xor a b => do
    let x ← a.columns
    let y ← b.columns
    if x.length = y.length then return List.zipWith (· ^^^ ·) x y else none
  | _, .bin .and a (.lit v) => do return (← a.columns).map (· &&& v)
  | _, .bin .shl a (.lit v) => if v < n then do return (← a.columns).map (· <<< v % 2 ^ n) else none
  | _, .bin .shr a (.lit v) => if v < n then do return (← a.columns).map (fun c => (c % 2 ^ n) >>> v) else none
  | _, .tab T i => do
    let x ← i.columns
    if i.bits ≤ n ∧ i.bits ≤ 10 ∧ linTab T i.bits then return x.map fun c => colsNat c (rowList T i.bits) 0 else none
  | _, t => if t.free then some (List.replicate n 0) else none

def homOf (t : BTerm n .word) : Option Hom := (t.factor.map .mul).or (t.columns.map .cols)

/-! ## What `homOf` finds is right -/

theorem colsAt_append (x : BitVec n) (ds : List Nat) : ∀ (cs : List Nat) (k : Nat), colsAt x (cs ++ ds) k = colsAt x ds (k + cs.length) ^^^ colsAt x cs k
  | [], k => by simp [colsAt]
  | c :: cs, k => by
    rw [List.cons_append, colsAt, colsAt_append x ds cs, colsAt, List.length_cons, BitVec.xor_assoc, show k + 1 + cs.length = k + (cs.length + 1) by omega]

theorem colsAt_zip (x : BitVec n) : ∀ (as bs : List Nat) (k : Nat), as.length = bs.length →
    colsAt x (List.zipWith (· ^^^ ·) as bs) k = colsAt x as k ^^^ colsAt x bs k
  | [], [], _, _ => by simp [colsAt]
  | a :: as, b :: bs, k, h => by
    rw [List.zipWith_cons_cons, colsAt, colsAt_zip x as bs _ (by simpa using h), colsAt, colsAt, ofNat_xor, xor_four]
    congr 1
    unfold onBit; split <;> simp
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem colsAt_replicate (x : BitVec n) : ∀ (m k : Nat), colsAt x (List.replicate m 0) k = 0
  | 0, _ => rfl
  | m + 1, k => by rw [List.replicate_succ, colsAt, colsAt_replicate x m]; unfold onBit; split <;> simp

/-- Columns `1, 2, 4, …` move the bits from `c` on to 0. -/
theorem colsAt_unit (x : BitVec n) (c : Nat) {i : Nat} (hi : i < n) : ∀ (m j : Nat),
    (colsAt x ((List.range' j m).map (2 ^ ·)) (j + c)).getLsbD i = (decide (j ≤ i ∧ i < j + m) && x.getLsbD (i + c))
  | 0, j => by
    rw [decide_eq_false (by omega), Bool.false_and]; exact BitVec.getLsbD_zero
  | m + 1, j => by
    rw [List.range'_succ, List.map_cons, colsAt, BitVec.getLsbD_xor, show j + c + 1 = j + 1 + c by omega, colsAt_unit x c hi m (j + 1), onBit]
    by_cases e : i = j
    · subst e
      rw [decide_eq_false (by omega), decide_eq_true (by omega)]
      have : (BitVec.ofNat n (2 ^ i)).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Nat.testBit_two_pow_self]; rfl
      cases x.getLsbD (i + c)
      · exact congrArg (xor false) BitVec.getLsbD_zero
      · exact congrArg (xor false) this
    · have : (if x.getLsbD (j + c) then BitVec.ofNat n (2 ^ j) else 0).getLsbD i = false := by
        split
        · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_false (Ne.symm e), Bool.and_false]
        · exact BitVec.getLsbD_zero
      rw [this, Bool.xor_false]
      congr 1
      exact decide_eq_decide.2 (by omega)

theorem colsAt_id (x : BitVec n) : colsAt x ((List.range n).map (2 ^ ·)) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [List.range_eq_range', show (0 : Nat) = 0 + 0 from rfl, colsAt_unit x 0 hi, decide_eq_true (by omega), Bool.true_and]; rfl

theorem rows_cols (T : List Nat) (x : BitVec n) : ∀ k, rows T x k = entryOf n T 0 ^^^ colsAt x (rowList T k) 0
  | 0 => by simp [rows, rowList, colsAt]
  | k + 1 => by
    rw [rows, rows_cols T x k, rowList, rowList, List.range_succ, List.map_append, colsAt_append, BitVec.xor_assoc]
    congr 1
    rw [List.length_map, List.length_range, Nat.zero_add, BitVec.xor_comm]
    simp [colsAt]

theorem ofNat_mod (x : Nat) : BitVec.ofNat n (x % 2 ^ n) = BitVec.ofNat n x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- `x = c ⋄ y`, for words. -/
def Apart (h : Hom) (c : BitVec n) : (k : Kind) → k.T n → k.T n → Prop
  | .word, x, y => x = h.join c y
  | .cond, _, _ => True

theorem apart_zero (h : Hom) : ∀ (k : Kind) (x : k.T n), Apart h (0 : BitVec n) k x x
  | .word, x => (zero_join h x).symm
  | .cond, _ => trivial

theorem BTerm.factor_apart (σ : Nat → BitVec n) (b : BitVec 8) {k : Kind} (t : BTerm n k) :
    ∀ a, t.factor = some a → Apart (.mul a) (σ 0 * BitVec.ofNat n a) k (t.den σ b) (t.den zeroSt b) := by
  fun_induction BTerm.factor t
  all_goals intro r h
  all_goals try contradiction
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case case1 => subst h; show σ 0 = σ 0 * BitVec.ofNat n 1 + 0; simp
  case case3 x y hx hy =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    replace hy := fun p h => show y.den σ b = σ 0 * BitVec.ofNat n p + y.den zeroSt b from hy p h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    show x.den σ b + y.den σ b = _ + (x.den zeroSt b + y.den zeroSt b)
    rw [hx p hp, hy q hq, ofNat_mod, BitVec.ofNat_add, BitVec.mul_add]; ac_rfl
  case case4 x y hx hy =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    replace hy := fun p h => show y.den σ b = σ 0 * BitVec.ofNat n p + y.den zeroSt b from hy p h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    show x.den σ b - y.den σ b = _ + (x.den zeroSt b - y.den zeroSt b)
    have : BitVec.ofNat n (p + (2 ^ n - q % 2 ^ n)) = BitVec.ofNat n p - BitVec.ofNat n q := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_comm (2 ^ n - _), Nat.mod_add_mod]
    rw [hx p hp, hy q hq, ofNat_mod, this, BitVec.mul_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
    ac_rfl
  case case5 x v hx =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    show x.den σ b * BitVec.ofNat n v = _ + x.den zeroSt b * BitVec.ofNat n v
    rw [hx p hp, ofNat_mod, BitVec.ofNat_mul, BitVec.add_mul, BitVec.mul_assoc]
  case case6 v x _ hx =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    show BitVec.ofNat n v * x.den σ b = _ + BitVec.ofNat n v * x.den zeroSt b
    rw [hx p hp, ofNat_mod, BitVec.ofNat_mul, BitVec.mul_add]; ac_rfl
  case case7 x v hv hx =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    have shl (y : BitVec n) : Op.shl.den y (BitVec.ofNat n v) = y * BitVec.ofNat n (2 ^ v) := by
      show y <<< ((BitVec.ofNat n v).toNat % n) = _
      rw [dist hv]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq]
    show Op.shl.den (x.den σ b) (BitVec.ofNat n v) = _ + Op.shl.den (x.den zeroSt b) (BitVec.ofNat n v)
    rw [shl, shl, hx p hp, ofNat_mod, BitVec.ofNat_mul, BitVec.add_mul, BitVec.mul_assoc]
  case case9 c x y hx hy =>
    replace hx := fun p h => show x.den σ b = σ 0 * BitVec.ofNat n p + x.den zeroSt b from hx p h
    replace hy := fun p h => show y.den σ b = σ 0 * BitVec.ofNat n p + y.den zeroSt b from hy p h
    obtain ⟨p, hp, q, hq, h⟩ := h
    split at h
    · rename_i e
      cases h
      show (bif c.den σ b then x.den σ b else y.den σ b) = _ + bif c.den zeroSt b then x.den zeroSt b else y.den zeroSt b
      rw [c.free_den σ zeroSt b e.1, hx _ hp, hy _ (e.2 ▸ hq)]
      cases c.den zeroSt b <;> rfl
    · exact nomatch h
  case case10 x _ _ _ _ _ _ _ hf =>
    subst h; rw [x.free_den σ zeroSt b hf, show σ 0 * BitVec.ofNat n 0 = 0 from BitVec.mul_zero]; exact apart_zero _ _ _

theorem BTerm.factor_den (σ : Nat → BitVec n) (b : BitVec 8) (t : BTerm n .word) (a : Nat) (h : t.factor = some a) :
    t.den σ b = σ 0 * BitVec.ofNat n a + t.den zeroSt b := t.factor_apart σ b a h

theorem BTerm.columns_apart (σ : Nat → BitVec n) (b : BitVec 8) {k : Kind} (t : BTerm n k) :
    ∀ cs, t.columns = some cs → cs.length = n ∧ Apart (.cols cs) (colsAt (σ 0) cs 0) k (t.den σ b) (t.den zeroSt b) := by
  fun_induction BTerm.columns t
  all_goals intro r h
  all_goals try contradiction
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case case1 => subst h; exact ⟨by simp, by show σ 0 = colsAt (σ 0) _ 0 ^^^ 0; rw [colsAt_id]; exact BitVec.xor_zero.symm⟩
  case case3 x y hx hy =>
    replace hx := fun p h => show List.length p = n ∧ x.den σ b = colsAt (σ 0) p 0 ^^^ x.den zeroSt b from hx p h
    replace hy := fun p h => show List.length p = n ∧ y.den σ b = colsAt (σ 0) p 0 ^^^ y.den zeroSt b from hy p h
    obtain ⟨p, hp, q, hq, h⟩ := h
    split at h
    · rename_i e
      cases h
      refine ⟨by rw [List.length_zipWith, e, Nat.min_self]; exact (hy q hq).1, ?_⟩
      show x.den σ b ^^^ y.den σ b = _ ^^^ (x.den zeroSt b ^^^ y.den zeroSt b)
      rw [(hx p hp).2, (hy q hq).2, colsAt_zip _ _ _ _ e, xor_four]
    · exact nomatch h
  case case4 x v hx =>
    replace hx := fun p h => show List.length p = n ∧ x.den σ b = colsAt (σ 0) p 0 ^^^ x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    refine ⟨by rw [List.length_map]; exact (hx p hp).1, ?_⟩
    have dis (y z : BitVec n) : (y ^^^ z) &&& BitVec.ofNat n v = (y &&& BitVec.ofNat n v) ^^^ (z &&& BitVec.ofNat n v) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp [Bool.and_xor_distrib_right]
    show x.den σ b &&& BitVec.ofNat n v = _ ^^^ (x.den zeroSt b &&& BitVec.ofNat n v)
    rw [(hx p hp).2, dis, colsAt_through (f := (· &&& v)) (G := (· &&& BitVec.ofNat n v)) _ (fun c => BitVec.ofNat_and) BitVec.zero_and dis]
  case case5 x v hv hx =>
    replace hx := fun p h => show List.length p = n ∧ x.den σ b = colsAt (σ 0) p 0 ^^^ x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    refine ⟨by rw [List.length_map]; exact (hx p hp).1, ?_⟩
    have dis (y z : BitVec n) : (y ^^^ z) <<< v = (y <<< v) ^^^ (z <<< v) := BitVec.shiftLeft_xor_distrib ..
    show x.den σ b <<< ((BitVec.ofNat n v).toNat % n) = _ ^^^ (x.den zeroSt b <<< ((BitVec.ofNat n v).toNat % n))
    rw [dist hv, (hx p hp).2, dis, colsAt_through (f := (· <<< v % 2 ^ n)) (G := (· <<< v)) _ (fun c => ?_) (BitVec.zero_shiftLeft ..) dis]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  case case7 x v hv hx =>
    replace hx := fun p h => show List.length p = n ∧ x.den σ b = colsAt (σ 0) p 0 ^^^ x.den zeroSt b from hx p h
    obtain ⟨p, hp, rfl⟩ := h
    refine ⟨by rw [List.length_map]; exact (hx p hp).1, ?_⟩
    have dis (y z : BitVec n) : (y ^^^ z) >>> v = (y >>> v) ^^^ (z >>> v) := BitVec.ushiftRight_xor_distrib ..
    show x.den σ b >>> ((BitVec.ofNat n v).toNat % n) = _ ^^^ (x.den zeroSt b >>> ((BitVec.ofNat n v).toNat % n))
    rw [dist hv, (hx p hp).2, dis, colsAt_through (f := (fun c => (c % 2 ^ n) >>> v)) (G := (· >>> v)) _ (fun c => ?_) (BitVec.zero_ushiftRight ..) dis]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos n)))
  case case9 T i hi =>
    replace hi := fun p h => show List.length p = n ∧ i.den σ b = colsAt (σ 0) p 0 ^^^ i.den zeroSt b from hi p h
    obtain ⟨p, hp, h⟩ := h
    split at h
    · rename_i c
      cases h
      have len : (rowList T i.bits).length ≤ n := by rw [rowList, List.length_map, List.length_range]; exact c.1
      refine ⟨by rw [List.length_map]; exact (hi p hp).1, ?_⟩
      show entryOf n T (i.den σ b).toNat = _ ^^^ entryOf n T (i.den zeroSt b).toNat
      rw [← rows_entry c.2.2 (i.bits_den σ b), ← rows_entry c.2.2 (i.bits_den zeroSt b), rows_cols, rows_cols, colsAt_map _ len,
        (hi p hp).2, colsAt_xor, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (entryOf n T 0)]
    · exact nomatch h
  case case10 x _ _ _ _ _ _ hf =>
    subst h; exact ⟨List.length_replicate, by rw [colsAt_replicate, x.free_den σ zeroSt b hf]; exact apart_zero _ _ _⟩

theorem BTerm.columns_den (σ : Nat → BitVec n) (b : BitVec 8) (t : BTerm n .word) (cs : List Nat) (h : t.columns = some cs) :
    cs.length = n ∧ t.den σ b = colsAt (σ 0) cs 0 ^^^ t.den zeroSt b := t.columns_apart σ b cs h

/-- **The step is `φ` of the state, joined with what the byte gives.** -/
theorem homOf_den {t : BTerm n .word} {h : Hom} (e : homOf t = some h) :
    h.ok n = true ∧ ∀ σ b, t.den σ b = h.join (h.act (σ 0)) (t.den zeroSt b) := by
  rcases Option.or_eq_some_iff.1 e with e | ⟨_, e⟩ <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  · exact ⟨rfl, fun σ b => t.factor_den σ b x hx⟩
  · exact ⟨decide_eq_true (Nat.le_of_eq (t.columns_den zeroSt 0 x hx).1), fun σ b => (t.columns_den σ b x hx).2⟩

end Entry
