import Plans.Rounds

/-!
# Terms for the step of an ordered fold over bytes

A `BTerm n k` is an expression over some state words of `n` bits and one byte. `BTerm.den` is its meaning, `BTerm.exp` the same as an expression
of the loop language, and `BTerm.exp_eval` says that they agree, for every term. A kernel is code without data, so a look-up in a constant table has no
load: a table that is linear over GF(2) becomes an exclusive or of its rows, and any other one a chain of comparisons.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

inductive BTerm (n : Nat) : Kind → Type where
  /-- State word `i`. -/
  | st (i : Nat) : BTerm n .word
  /-- The byte, extended with zeros. -/
  | byte : BTerm n .word
  | lit (v : Nat) : BTerm n .word
  | bin (op : Op) (a b : BTerm n .word) : BTerm n .word
  | ite (c : BTerm n .cond) (a b : BTerm n .word) : BTerm n .word
  /-- Entry `i` of a table; 0 behind its end. -/
  | tab (T : List Nat) (i : BTerm n .word) : BTerm n .word
  | bool (b : Bool) : BTerm n .cond
  | cmp (op : Cmp) (a b : BTerm n .word) : BTerm n .cond
  | and (a b : BTerm n .cond) : BTerm n .cond
  | or (a b : BTerm n .cond) : BTerm n .cond
  | not (a : BTerm n .cond) : BTerm n .cond
  deriving Repr, DecidableEq

/-- Entry `i` of a table. -/
def entryOf (n : Nat) (T : List Nat) (i : Nat) : BitVec n := BitVec.ofNat n (T.getD i 0)

def BTerm.den {n : Nat} (σ : Nat → BitVec n) (b : BitVec 8) : {k : Kind} → BTerm n k → k.T n
  | _, .st i => σ i
  | _, .byte => b.setWidth n
  | _, .lit v => BitVec.ofNat n v
  | _, .bin op x y => op.den (x.den σ b) (y.den σ b)
  | _, .ite c x y => bif c.den σ b then x.den σ b else y.den σ b
  | _, .tab T i => entryOf n T (i.den σ b).toNat
  | _, .bool v => v
  | _, .cmp op x y => op.den (x.den σ b) (y.den σ b)
  | _, .and x y => x.den σ b && y.den σ b
  | _, .or x y => x.den σ b || y.den σ b
  | _, .not x => !x.den σ b

/-! ## One bit as a mask -/

/-- `c` if bit `k` of `x` is set, else 0. -/
def onBit {n : Nat} (x : BitVec n) (k : Nat) (c : BitVec n) : BitVec n := if x.getLsbD k then c else 0

theorem bit_mask {n k : Nat} (x c : BitVec n) (hk : k < n) : (x <<< (n - 1 - k)).sshiftRight (n - 1) &&& c = onBit x k c := by
  have : (x <<< (n - 1 - k)).sshiftRight (n - 1) = if x.getLsbD k then BitVec.allOnes n else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    have e : (x <<< (n - 1 - k)).getLsbD (n - 1) = x.getLsbD k := by
      rw [BitVec.getLsbD_shiftLeft, show n - 1 - (n - 1 - k) = k by omega]
      simp [show n - 1 < n by omega, show ¬ n - 1 < n - 1 - k by omega]
    have e' : n - 1 + i < n → (x <<< (n - 1 - k)).getLsbD (n - 1 + i) = x.getLsbD k := fun h => by
      rw [show n - 1 + i = n - 1 by omega, e]
    rw [e]
    by_cases h : n - 1 + i < n
    · rw [ite_eq_left h, e' h]; cases x.getLsbD k <;> simp [hi, show ¬ n ≤ i by omega]
    · rw [ite_eq_right h]; cases x.getLsbD k <;> simp [hi, show ¬ n ≤ i by omega]
  rw [this, onBit]
  split <;> simp

/-- The distance of a shift, as the loop language has it. -/
theorem dist {n d : Nat} (h : d < n) : (BitVec.ofNat n d).toNat % n = d := by
  have := Nat.lt_two_pow_self (n := n)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2 ^ n by omega), Nat.mod_eq_of_lt h]

def bitExp {w : IntWidth} (x : Exp w) (k c : Nat) : Exp w :=
  .bin .and_ (.bin .ashr (.bin .shl x (.lit (BitVec.ofNat w.bits (w.bits - 1 - k)))) (.lit (BitVec.ofNat w.bits (w.bits - 1)))) (.lit (BitVec.ofNat w.bits c))

theorem bitExp_eval {w : IntWidth} (env : Env) (x : Exp w) {k : Nat} (c : Nat) (hk : k < w.bits) :
    (bitExp x k c).eval env = onBit (x.eval env) k (BitVec.ofNat w.bits c) := by
  rw [← bit_mask _ _ hk]
  simp only [bitExp, Exp.eval, BinOp.eval]
  rw [dist (by omega), dist (by omega)]

/-! ## Tables -/

/-- Entry `i + 2 ^ j` is the exclusive or of the entries `2 ^ j`, `i` and 0, below `2 ^ k`. -/
def linTab (T : List Nat) (k : Nat) : Bool :=
  (List.range k).all fun j => (List.range (2 ^ j)).all fun i => T.getD (2 ^ j + i) 0 == T.getD (2 ^ j) 0 ^^^ T.getD 0 0 ^^^ T.getD i 0

/-- Row `j`. -/
def rowOf (T : List Nat) (j : Nat) : Nat := T.getD (2 ^ j) 0 ^^^ T.getD 0 0

def rows {n : Nat} (T : List Nat) (x : BitVec n) : Nat → BitVec n
  | 0 => entryOf n T 0
  | k + 1 => rows T x k ^^^ onBit x k (BitVec.ofNat n (rowOf T k))

theorem ofNat_xor (n a b : Nat) : BitVec.ofNat n (a ^^^ b) = BitVec.ofNat n a ^^^ BitVec.ofNat n b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Only the bits below `k` of `x` count. -/
theorem rows_mod {n : Nat} (T : List Nat) (x : BitVec n) : ∀ k, rows T x k = entryOf n T (x.toNat % 2 ^ k) ∨ linTab T k = false
  | 0 => .inl (by rw [rows, Nat.pow_zero, Nat.mod_one])
  | k + 1 => by
    cases h : linTab T (k + 1) with
    | false => exact .inr rfl
    | true =>
      have all := List.all_eq_true.1 h
      have less : linTab T k = true := List.all_eq_true.2 fun j hj => all j (by rw [List.mem_range] at hj ⊢; omega)
      have here := List.all_eq_true.1 (all k (List.mem_range.2 (Nat.lt_succ_self k)))
      have ih := (rows_mod T x k).resolve_right (by rw [less]; decide)
      refine .inl ?_
      rw [rows, ih, onBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mod_mul]
      have lt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ k) with e | e
      · simp [e]
      · have := beq_iff_eq.1 (here _ (List.mem_range.2 lt))
        rw [e, Nat.mul_one, Nat.add_comm, entryOf, entryOf, this, ofNat_xor, ← rowOf, BitVec.xor_comm]
        simp

theorem rows_entry {n k : Nat} {T : List Nat} (h : linTab T k = true) {x : BitVec n} (hx : x.toNat < 2 ^ k) :
    rows T x k = entryOf n T x.toNat := by
  have := (rows_mod T x k).resolve_right (by rw [h]; decide)
  rwa [Nat.mod_eq_of_lt hx] at this

def rowsExp {w : IntWidth} (T : List Nat) (x : Exp w) : Nat → Exp w
  | 0 => .lit (entryOf w.bits T 0)
  | k + 1 => .bin .xor (rowsExp T x k) (bitExp x k (rowOf T k))

theorem rowsExp_eval {w : IntWidth} (env : Env) (T : List Nat) (x : Exp w) :
    ∀ k, k ≤ w.bits → (rowsExp T x k).eval env = rows T (x.eval env) k
  | 0, _ => rfl
  | k + 1, h => by
    show (rowsExp T x k).eval env ^^^ (bitExp x k (rowOf T k)).eval env = _
    rw [rowsExp_eval env T x k (by omega), bitExp_eval _ _ _ (by omega)]; rfl

/-- The entries from `j` on, compared one after the other. -/
def chainExp {w : IntWidth} (x : Exp w) : List Nat → Nat → Exp w
  | [], _ => .lit 0
  | t :: ts, j => .sel (.cmp .eq x (.lit (BitVec.ofNat w.bits j))) (.lit (BitVec.ofNat w.bits t)) (chainExp x ts (j + 1))

theorem chainExp_eval {w : IntWidth} (env : Env) (x : Exp w) : ∀ (T : List Nat) (j : Nat), j ≤ (x.eval env).toNat →
    (chainExp x T j).eval env = entryOf w.bits T ((x.eval env).toNat - j)
  | [], j, _ => by simp [chainExp, Exp.eval, entryOf]
  | t :: ts, j, h => by
    have lt := (x.eval env).isLt
    show (if truth (BitVec.ofBool (x.eval env == BitVec.ofNat w.bits j)) then BitVec.ofNat w.bits t else (chainExp x ts (j + 1)).eval env) = _
    by_cases e : x.eval env = BitVec.ofNat w.bits j
    · have : (x.eval env).toNat = j := by
        have := congrArg BitVec.toNat e
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_self, e]; simp [truth, entryOf]
    · have ne : (x.eval env).toNat ≠ j := fun e' => e (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e']))
      rw [chainExp_eval env x ts (j + 1) (by omega), beq_eq_false_iff_ne.2 e]
      rw [show (x.eval env).toNat - j = (x.eval env).toNat - (j + 1) + 1 by omega]
      simp [truth, entryOf]

/-! ## How many bits a word has -/

/-- No bit from here on is set. -/
def BTerm.bits {n : Nat} : {k : Kind} → BTerm n k → Nat
  | _, .byte => 8
  | _, .lit v => v.log2 + 1
  | _, .bin .and a b => min a.bits b.bits
  | _, .bin .or a b | _, .bin .xor a b | _, .ite _ a b => max a.bits b.bits
  | _, .bin .shr a (.lit v) => if v < n then a.bits - v else n
  | _, _ => n

theorem BTerm.bits_den {n : Nat} (σ : Nat → BitVec n) (b : BitVec 8) {k : Kind} (t : BTerm n k) :
    match k, t with | .word, t => (t.den σ b).toNat < 2 ^ t.bits | .cond, _ => True := by
  induction t with
  | bool | cmp | and | or | not => trivial
  | st i => exact (σ i).isLt
  | tab T i => exact BitVec.isLt _
  | byte =>
    show (b.setWidth n).toNat < 2 ^ 8
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  | lit v =>
    show (BitVec.ofNat n v).toNat < 2 ^ (v.log2 + 1)
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) Nat.lt_log2_self
  | ite c x y _ hx hy =>
    show (bif c.den σ b then x.den σ b else y.den σ b).toNat < 2 ^ max x.bits y.bits
    have h1 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left x.bits y.bits)
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right x.bits y.bits)
    cases c.den σ b
    · exact Nat.lt_of_lt_of_le hy h2
    · exact Nat.lt_of_lt_of_le hx h1
  | bin op x y hx hy =>
    have h1 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left x.bits y.bits)
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right x.bits y.bits)
    cases op with
    | add | sub | mul | div | mod | shl => exact BitVec.isLt _
    | and =>
      show (x.den σ b &&& y.den σ b).toNat < 2 ^ min x.bits y.bits
      rw [BitVec.toNat_and]
      rcases Nat.le_total x.bits y.bits with h | h
      · rw [Nat.min_eq_left h]; exact Nat.lt_of_le_of_lt Nat.and_le_left hx
      · rw [Nat.min_eq_right h]; exact Nat.lt_of_le_of_lt Nat.and_le_right hy
    | or =>
      show (x.den σ b ||| y.den σ b).toNat < 2 ^ max x.bits y.bits
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hx h1) (Nat.lt_of_lt_of_le hy h2)
    | xor =>
      show (x.den σ b ^^^ y.den σ b).toNat < 2 ^ max x.bits y.bits
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le hx h1) (Nat.lt_of_lt_of_le hy h2)
    | shr =>
      cases y with
      | lit v =>
        show (x.den σ b >>> ((BitVec.ofNat n v).toNat % n)).toNat < 2 ^ (if v < n then x.bits - v else n)
        split
        · rename_i h
          rw [dist h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos v), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        · exact BitVec.isLt _
      | _ => exact BitVec.isLt _

/-! ## Terms as expressions -/

/-- State word `i` and the next value of it; the byte. -/
def stateVar (i : Nat) : Nat := 4 + 2 * i
def nextVar (i : Nat) : Nat := 5 + 2 * i

/-- Whether the table is read as rows. -/
def byRows {n : Nat} (T : List Nat) (i : BTerm n .word) : Bool := decide (i.bits ≤ n) && decide (i.bits ≤ 10) && linTab T i.bits

def BTerm.exp (w : IntWidth) : {k : Kind} → BTerm w.bits k → Exp (k.width w)
  | _, .st i => .var (w := w) (stateVar i)
  | _, .byte => .var (w := w) 3
  | _, .lit v => .lit (w := w) (BitVec.ofNat w.bits v)
  | _, .bin op a b => .bin (w := w) op.bin (a.exp w) (b.exp w)
  | _, .ite c a b => .sel (w := w) (c.exp w) (a.exp w) (b.exp w)
  | _, .tab T i => if byRows T i then rowsExp T (i.exp w) i.bits else chainExp (i.exp w) T 0
  | _, .bool b => .lit (w := .i1) (BitVec.ofBool b)
  | _, .cmp op a b => .cmp (w := w) op.op (a.exp w) (b.exp w)
  | _, .and a b => .bin (w := .i1) .and_ (a.exp w) (b.exp w)
  | _, .or a b => .bin (w := .i1) .or_ (a.exp w) (b.exp w)
  | _, .not a => .cmp (w := .i1) .eq (a.exp w) (.lit (w := .i1) 0#1)

/-- The variables hold the state and the byte. -/
structure Reads (w : IntWidth) (σ : Nat → BitVec w.bits) (b : BitVec 8) (env : Env) : Prop where
  st : ∀ i, env.get (.int w, stateVar i) = σ i
  byte : env.get (.int w, 3) = b.setWidth w.bits

theorem BTerm.exp_eval {w : IntWidth} {σ : Nat → BitVec w.bits} {b : BitVec 8} {env : Env} (h : Reads w σ b env) {k : Kind}
    (t : BTerm w.bits k) : (t.exp w).eval env = k.bv w (t.den σ b) := by
  induction t with
  | st i => exact h.st i
  | byte => exact h.byte
  | lit | bool => rfl
  | bin op x y hx hy => simp only [BTerm.exp, Exp.eval, hx, hy, Op.bin_eval, BTerm.den]
  | cmp op x y hx hy => simp only [BTerm.exp, Exp.eval, hx, hy, Kind.bv, Cmp.op_eval, BTerm.den]; rfl
  | ite c x y hc hx hy =>
    simp only [BTerm.exp, Exp.eval, hc, hx, hy, BTerm.den]
    cases c.den σ b <;> rfl
  | and x y hx hy => simp only [BTerm.exp, Exp.eval, hx, hy, BTerm.den]; exact ofBool_and _ _
  | or x y hx hy => simp only [BTerm.exp, Exp.eval, hx, hy, BTerm.den]; exact ofBool_or _ _
  | not x hx => simp only [BTerm.exp, Exp.eval, hx, BTerm.den]; exact ofBool_not _
  | tab T i hi =>
    replace hi : (i.exp w).eval env = i.den σ b := hi
    show (if byRows T i then rowsExp T (i.exp w) i.bits else chainExp (i.exp w) T 0).eval env = entryOf w.bits T (i.den σ b).toNat
    split
    · rename_i r
      simp only [byRows, Bool.and_eq_true, decide_eq_true_eq] at r
      rw [rowsExp_eval _ _ _ _ r.1.1, hi]
      exact rows_entry r.2 (i.bits_den σ b)
    · rw [chainExp_eval _ _ _ _ (Nat.zero_le _), hi, Nat.sub_zero]

end Entry
