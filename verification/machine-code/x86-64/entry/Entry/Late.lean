import Entry.Reduce

/-!
# Folds that work on the slots as they lie, and shift once at the end

A slot is `2 v + 1`. A fold does not need `v` itself in every step: the minimum, the maximum and the operations on bits give the same before and
after a shift, and the sum of the slots is twice the sum of the elements, plus their number. `late op g` is a body `h` for the lanes with
`h = 2 g + p`, where it exists; the shift comes once, behind the loop over the blocks. The last slots go one by one with `g`, as before.

For a sum the shift loses the highest bit. So the result is right in its low 63 bits, and `Shape.fit` keeps this form away from sums of 64 bits.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

namespace Term

/-- `h` with `h >>> 1 = g`. -/
def doubled : {k : Kind} → Term 64 k → Option (Term 64 k)
  | _, .lit v => if v < 2 ^ 63 then some (.lit (2 * v)) else none
  | _, .bin op a b =>
    match op, b with
    | .shr, .lit 1 => some a
    | .xor, b => do return .bin .xor (← a.doubled) (← b.doubled)
    | .and, b => do return .bin .and (← a.doubled) (← b.doubled)
    | .or, b => do return .bin .or (← a.doubled) (← b.doubled)
    | _, _ => none
  | _, .ite c a b => do return .ite c (← a.doubled) (← b.doubled)
  | _, _ => none

def Half : {k : Kind} → k.T 64 → k.T 64 → Prop
  | .word, h, g => h >>> 1 = g
  | .cond, _, _ => True

theorem doubled_den (s : BitVec 64) {k : Kind} (g : Term 64 k) : ∀ {h}, g.doubled = some h → Half (h.den s) (g.den s) := by
  induction g with
  | lit v =>
    intro h e
    unfold doubled at e
    split at e
    · cases e
      apply BitVec.eq_of_toNat_eq
      show (BitVec.ofNat 64 (2 * v) >>> 1).toNat = (BitVec.ofNat 64 v).toNat
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    · cases e
  | bin op a b ha hb =>
    intro h e
    unfold doubled at e
    split at e
    · cases e
      show a.den s >>> 1 = Op.den .shr (a.den s) (BitVec.ofNat 64 1)
      apply BitVec.eq_of_toNat_eq
      rw [Term.shr_den _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    all_goals first
      | cases e; done
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
         obtain ⟨a', ea, b', eb, rfl⟩ := e
         have h1 : a'.den s >>> 1 = a.den s := ha ea
         have h2 : b'.den s >>> 1 = b.den s := hb eb
         first
         | (show (a'.den s ^^^ b'.den s) >>> 1 = a.den s ^^^ b.den s; rw [← h1, ← h2, BitVec.ushiftRight_xor_distrib])
         | (show (a'.den s &&& b'.den s) >>> 1 = a.den s &&& b.den s; rw [← h1, ← h2, BitVec.ushiftRight_and_distrib])
         | (show (a'.den s ||| b'.den s) >>> 1 = a.den s ||| b.den s; rw [← h1, ← h2, BitVec.ushiftRight_or_distrib]))
  | ite c a b _ ha hb =>
    intro h e
    simp only [doubled, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨a', ea, b', eb, rfl⟩ := e
    have h1 : a'.den s >>> 1 = a.den s := ha ea
    have h2 : b'.den s >>> 1 = b.den s := hb eb
    show (bif c.den s then a'.den s else b'.den s) >>> 1 = bif c.den s then a.den s else b.den s
    cases c.den s
    · exact h2
    · exact h1
  | _ => intro h e; cases e

/-- `h` and `p` with `h = 2 g + p` on every slot `2 v + 1`. -/
def twofold : {k : Kind} → Term 64 k → Option (Term 64 k × BitVec 64)
  | _, .lit v => some (.lit (2 * v), 0)
  | _, .bin op a b =>
    match op, a, b with
    | .shr, .x, .lit 1 => some (.x, 1)
    | .add, a, b => do let (a, p) ← a.twofold; let (b, q) ← b.twofold; return (.bin .add a b, p + q)
    | .sub, a, b => do let (a, p) ← a.twofold; let (b, q) ← b.twofold; return (.bin .sub a b, p - q)
    | .mul, a, .lit c => do let (a, p) ← a.twofold; return (.bin .mul a (.lit c), p * BitVec.ofNat 64 c)
    | _, _, _ => none
  | _, _ => none

def Two (p : BitVec 64) : {k : Kind} → k.T 64 → k.T 64 → Prop
  | .word, h, g => h = g + g + p
  | .cond, _, _ => True

theorem twofold_den {s : BitVec 64} (odd : s = s >>> 1 + s >>> 1 + 1) {k : Kind} (g : Term 64 k) :
    ∀ {h p}, g.twofold = some (h, p) → Two p (h.den s) (g.den s) := by
  induction g with
  | lit v =>
    intro h p e
    cases e
    show BitVec.ofNat 64 (2 * v) = BitVec.ofNat 64 v + BitVec.ofNat 64 v + 0#64
    rw [BitVec.add_zero, ← BitVec.ofNat_add]; congr 1; omega
  | bin op a b ha hb =>
    intro h p e
    unfold twofold at e
    split at e
    · cases e
      show s = (unslot : Term 64 .word).den s + (unslot : Term 64 .word).den s + 1
      rw [unslot_den]; exact odd
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at e
      obtain ⟨a', p, ea, b', q, eb, rfl, rfl⟩ := e
      have h1 : a'.den s = _ := ha ea
      have h2 : b'.den s = _ := hb eb
      show a'.den s + b'.den s = (a.den s + b.den s) + (a.den s + b.den s) + (p + q)
      rw [h1, h2]; ac_rfl
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at e
      obtain ⟨a', p, ea, b', q, eb, rfl, rfl⟩ := e
      have h1 : a'.den s = _ := ha ea
      have h2 : b'.den s = _ := hb eb
      show a'.den s - b'.den s = (a.den s - b.den s) + (a.den s - b.den s) + (p - q)
      rw [h1, h2]
      generalize a.den s = x, b.den s = y
      grind
    · rename_i c
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at e
      obtain ⟨a', p, ea, rfl, rfl⟩ := e
      have h1 : a'.den s = _ := ha ea
      show a'.den s * BitVec.ofNat 64 c = a.den s * BitVec.ofNat 64 c + a.den s * BitVec.ofNat 64 c + p * BitVec.ofNat 64 c
      rw [h1, BitVec.add_mul, BitVec.add_mul]
    · cases e
  | _ => intro h p e; cases e

end Term

/-- The body for the lanes, and what it has too much in each. -/
def late : Acc → Term 64 .word → Option (Term 64 .word × BitVec 64)
  | .add, g => g.twofold
  | .join _, g => g.doubled.map (·, 0)

/-- The result of the blocks, from the joined lanes in variable 3 and the number of their slots in variable 10. -/
def settle (op : Acc) (p : BitVec 64) : Exp .i64 :=
  match op with
  | .add => lshr (.bin .sub (v64 3) (if p = 1 then v64 10 else .bin .mul (v64 10) (.lit p))) 1
  | .join _ => lshr (v64 3) 1

/-- `foldFast` with `late op g` for the blocks. None also if the start of a result, shifted, would count: a minimum from `2 ^ 63` on. -/
def lateFast (name : String) (op : Acc) (g : Term 64 .word) (i : Nat) (h : Shape) : Option K :=
  if 2 ^ h.e ≤ 8 ∧ op.den (BitVec.ofNat 64 i) (BitVec.ofNat 64 op.unit >>> 1) = BitVec.ofNat 64 i then do
    let g' ← late op g
    let t ← vlets 8 .i64 0 (16 + h.consts.length) (hoisted 64 16 h.consts) h.lanes
    let r ← g'.1.vexp 8 (w := .i64) t.2 (.var 0)
    return {
      name := name ++ "_avx512"
      params := [.bytes]
      body := block [ends h.e, set 3 (c64 op.unit), hoist 8 .i64 16 h.consts,
        rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) (2 ^ h.e),
        blocksLoop h.e (foldStep op t.1 r),
        rounds (fun j => .vset 8 .i64 1 (op.vexp (.var 1) (.var (2 + j)))) (2 ^ h.e - 1),
        swirl op 4, swirl op 2, swirl op 1, .lane 8 .i64 5 (.var 1) 0, set 3 (op.exp (v64 3) (v64 5)),
        set 3 (op.exp (c64 i) (settle op g'.2)),
        slotsLoop (v64 10) (foldSlot op g h.words)]
      out := .word .i64 (v64 3) }
  else none

/-! ## What it computes -/

/-- Every slot is `2 v + 1`. -/
def Odds (b : ByteArray) : Prop := ∀ j, j < b.size / 8 → slotAt b j = slotAt b j >>> 1 + slotAt b j >>> 1 + 1

/-- How many low bits of the result are right. -/
def Acc.width (op : Acc) (late : Bool) : Nat := if op = .add ∧ late = true then 63 else 64

/-- The starts `i` and `i'` differ at most in bits that are not in the result. -/
def Close (op : Acc) (late : Bool) (i i' : Nat) : Prop := (BitVec.ofNat 64 i').setWidth (op.width late) = (BitVec.ofNat 64 i).setWidth (op.width late)

theorem met_from (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) : met .add g i b k = BitVec.ofNat 64 i + met .add g 0 b k := by
  induction k with
  | zero => exact (BitVec.add_zero _).symm
  | succ k ih =>
    rw [met_succ, met_succ, ih]
    exact BitVec.add_assoc _ _ _

theorem join_half (op : Join) (a b : BitVec 64) : op.den a b >>> 1 = op.den (a >>> 1) (b >>> 1) := by
  cases op with
  | xor => exact BitVec.ushiftRight_xor_distrib _ _ _
  | and => exact BitVec.ushiftRight_and_distrib _ _ _
  | or => exact BitVec.ushiftRight_or_distrib _ _ _
  | min =>
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Join.min_nat, Join.min_nat, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]
    simp only [Nat.shiftRight_eq_div_pow]
    show min _ _ / _ = min _ _
    omega
  | max =>
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Join.max_nat, Join.max_nat, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]
    simp only [Nat.shiftRight_eq_div_pow]
    show max _ _ / _ = max _ _
    omega

theorem met_half {op : Join} {g h : BitVec 64 → BitVec 64} (e : ∀ s, h s >>> 1 = g s) {i : Nat}
    (unit : op.den (BitVec.ofNat 64 i) (BitVec.ofNat 64 (op.unit 64) >>> 1) = BitVec.ofNat 64 i) (b : ByteArray) (k : Nat) :
    op.den (BitVec.ofNat 64 i) (met (.join op) h (op.unit 64) b k >>> 1) = met (.join op) g i b k := by
  induction k with
  | zero => exact unit
  | succ k ih =>
    rw [met_succ, met_succ, ← ih]
    show op.den _ (op.den _ _ >>> 1) = op.den (op.den _ _) _
    rw [join_half, e, op.assoc]

theorem met_two {g h : BitVec 64 → BitVec 64} {p : BitVec 64} {b : ByteArray} (e : ∀ j, j < b.size / 8 → h (slotAt b j) = g (slotAt b j) + g (slotAt b j) + p) :
    ∀ k, k ≤ b.size / 8 → met .add h 0 b k = met .add g 0 b k + met .add g 0 b k + BitVec.ofNat 64 k * p
  | 0, _ => by show 0#64 = 0#64 + 0#64 + 0#64 * p; rw [BitVec.zero_mul]; rfl
  | k + 1, hk => by
    rw [met_succ, met_succ, met_two e k (by omega), show ∀ a b, Acc.den .add a b = a + b from fun _ _ => rfl,
      show ∀ a b, Acc.den .add a b = a + b from fun _ _ => rfl, e k (by omega), BitVec.ofNat_add, BitVec.add_mul]
    rw [show BitVec.ofNat 64 1 * p = p from BitVec.one_mul p]
    ac_rfl

theorem double_half (x : BitVec 64) : ((x + x) >>> 1).setWidth 63 = x.setWidth 63 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- The word after the shift is the fold of the slots so far, from a start that is near `i`. -/
theorem late_start {op : Acc} {t h : Term 64 .word} {p : BitVec 64} (hl : late op t = some (h, p)) {i : Nat}
    (unit : op.den (BitVec.ofNat 64 i) (BitVec.ofNat 64 op.unit >>> 1) = BitVec.ofNat 64 i) {b : ByteArray} {k : Nat} (hk : k ≤ b.size / 8) {env : Env}
    (h3 : env.get (.i64, 3) = met op h.den op.unit b k) (h10 : env.get (.i64, 10) = BitVec.ofNat 64 k) :
    ∃ i', op.den (BitVec.ofNat 64 i) ((settle op p).eval env) = met op t.den i' b k ∧ (Odds b → Close op true i i') := by
  cases op with
  | join op =>
    obtain ⟨h', e, e'⟩ := Option.map_eq_some_iff.mp hl
    cases e'
    refine ⟨i, ?_, fun _ => rfl⟩
    have : (settle (.join op) 0).eval env = met (.join op) h.den (op.unit 64) b k >>> 1 := by
      show (show BitVec 64 from env.get (.i64, 3)) >>> 1 = _
      rw [h3]; rfl
    rw [this]
    exact met_half (fun s => Term.doubled_den s t e) unit b k
  | add =>
    have fin : (settle .add p).eval env = (met .add h.den 0 b k - BitVec.ofNat 64 k * p) >>> 1 := by
      by_cases e : p = 1
      · subst e
        show ((show BitVec 64 from env.get (.i64, 3)) - (show BitVec 64 from env.get (.i64, 10))) >>> 1 = _
        rw [h3, h10, show BitVec.ofNat 64 k * 1 = BitVec.ofNat 64 k from BitVec.mul_one _]; rfl
      · unfold settle
        dsimp only
        rw [ite_eq_right e]
        show ((show BitVec 64 from env.get (.i64, 3)) - (show BitVec 64 from env.get (.i64, 10)) * p) >>> 1 = _
        rw [h3, h10]; rfl
    rw [fin]
    generalize hv : (met .add h.den 0 b k - BitVec.ofNat 64 k * p) >>> 1 = v
    have back : ∀ x y : BitVec 64, x + (y - met .add t.den 0 b k) + met .add t.den 0 b k = x + y := fun x y => by
      rw [BitVec.add_assoc, BitVec.sub_add_cancel]
    refine ⟨(BitVec.ofNat 64 i + (v - met .add t.den 0 b k)).toNat, ?_, fun odd => ?_⟩
    · rw [met_from, BitVec.ofNat_toNat, BitVec.setWidth_eq, back]; rfl
    · show (BitVec.ofNat 64 _).setWidth 63 = (BitVec.ofNat 64 i).setWidth 63
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hv, met_two (g := t.den) (h := h.den) (p := p) (fun j hj => Term.twofold_den (odd j hj) t hl) k hk, BitVec.add_sub_cancel]
      generalize met .add t.den 0 b k = m
      have := double_half m
      have e : (m + m) >>> 1 - m = (m + m) >>> 1 + -m := BitVec.sub_eq_add_neg _ _
      rw [e, BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide), this, ← BitVec.setWidth_add _ _ (by decide),
        BitVec.add_neg_eq_sub, BitVec.sub_self]
      exact BitVec.add_zero _

variable {op : Acc} {i : Nat} {b : ByteArray} {t : Term 64 .word}

theorem late_fast {name : String} {h : Shape} {k : K} (hk : lateFast name op t i h = some k) (hb : b.size < 2 ^ 64) :
    k.params = [.bytes] ∧ k.out = .word .i64 (v64 3) ∧ k.inBounds [.bytes b] = true ∧
      ∃ i', k.denote [.bytes b] = .word .i64 (met op t.den i' b (b.size / 8)) ∧ (Odds b → Close op true i i') := by
  unfold lateFast at hk
  split at hk
  case isFalse => cases hk
  rename_i he
  obtain ⟨he, unit⟩ := he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  obtain ⟨⟨g', p⟩, hg, l, hl, r, hr, rfl⟩ := hk
  refine ⟨rfl, rfl, ?_⟩
  let inp := inputBuf [.bytes b]
  obtain ⟨a, _, _⟩ := ends_exec (inp := inp) (s := begin1 b) (e := h.e) he hb rfl rfl
  have a2 := a.same (Same.word _ (BitVec.ofNat 64 op.unit) (i := 3) (by decide))
  obtain ⟨S, hS⟩ : ∃ S, S = (set 3 (op.exp (v64 3) (v64 5))).exec inp ((Stmt.lane 8 .i64 5 (.var 1) 0).exec inp
      ((swirl op 1).exec inp ((swirl op 2).exec inp ((swirl op 4).exec inp
        ((rounds (fun j => .vset 8 .i64 1 (op.vexp (.var 1) (.var (2 + j)))) (2 ^ h.e - 1)).exec inp
          ((blocksLoop h.e (foldStep op l.1 r)).exec inp
            ((rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) (2 ^ h.e)).exec inp
              ((hoist 8 .i64 16 h.consts).exec inp ((set 3 (c64 op.unit)).exec inp ((ends h.e).exec inp (begin1 b))))))))))) := ⟨_, rfl⟩
  obtain ⟨ok, vars, h3⟩ := blocks_exec (op := op) (i := op.unit) (b := b) (inp := inp) he hl hr rfl hb a2 (get_setVar _ _ _) _ _ _ S rfl rfl rfl hS
  have h10 := (vars 10 (by omega) (by omega)).trans a2.v10
  have h11 := (vars 11 (by omega) (by omega)).trans a2.v11
  obtain ⟨i', e, near⟩ := late_start hg unit (b := b) (k := 8 * (b.size / 64)) (by omega) h3 h10
  have e3 := (op.exp_eval (c64 i) (settle op p) _).trans e
  have run := fold_slots (s := S.setVar (.i64, 3) ((op.exp (c64 i) (settle op p)).eval S.vars)) (op := op) (i := i') (t := t) (inp := inp) (b := b)
    h.words rfl hb (lo := v64 10) (k := 8 * (b.size / 64)) (by omega) ok ((get_setVar_ne _ _ (by decide)).trans h11)
    ((get_setVar_ne _ _ (by decide)).trans h10) ((get_setVar _ _ _).trans e3)
  exact (fun (w : _ ∧ _) => ⟨w.1, i', w.2, near⟩) (run_word rfl (by subst hS; rfl) run)

/-- Two starts that are near each other give the same low bits. -/
theorem met_near {l : Bool} {m i i' : Nat} (g : BitVec 64 → BitVec 64) (hm : m ≤ op.width l) (near : Close op l i i') (b : ByteArray) (k : Nat) :
    (met op g i' b k).setWidth m = (met op g i b k).setWidth m := by
  by_cases c : op = .add ∧ l = true
  · obtain ⟨rfl, rfl⟩ := c
    have hm : m ≤ 63 := hm
    have near : (BitVec.ofNat 64 i').setWidth 63 = (BitVec.ofNat 64 i).setWidth 63 := near
    have := congrArg (BitVec.setWidth m) near
    rw [BitVec.setWidth_setWidth_of_le _ hm, BitVec.setWidth_setWidth_of_le _ hm] at this
    rw [met_from g i', met_from g i, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega), this]
  · have w : op.width l = 64 := ite_eq_right c
    unfold Close at near
    rw [w, BitVec.setWidth_eq, BitVec.setWidth_eq] at near
    congr 1
    induction k with
    | zero => exact near
    | succ k ih => rw [met_succ, met_succ, ih]

/-! ## The plan and its rule -/

/-- For a sum of `m` bits: the late shift only if all of them are right. -/
def Shape.fit (m : Nat) (h : Shape) : Shape := { h with late := h.late && decide (m ≤ 63) }

/-- The plan for the fold with `op`, the body `g` and the start `i`, over elements of `n` bits, with the choices of `h`. The
caller passes the address of the array object; the slots begin 24 bytes behind it. -/
def foldPlan (name : String) (n : Nat) (op : Acc) (g : Term 64 .word) (i : Nat) (h : Shape) : Plan where
  name := name
  guard := []
  base := foldK name op (foldTerm n g) i h.words
  needs := if shortBody n g then [.sse2, .cmov] else [.sse2, .cmov, .avx512f, .avx512dq]
  fast := (if h.late then lateFast name op (foldTerm n g) i h else foldFast name op (foldTerm n g) i h).map
    fun k => (k, [.sse2, .cmov, .avx512f, .avx512dq])
  moves := [(0, 24)]

/-- The word is the fold from `i`. With the late shift it is the fold from an `i'` with the same low bits, if every slot is `2 v + 1`. -/
def foldRule (name : String) (n : Nat) (op : Acc) (g : Term 64 .word) (i : Nat) (h : Shape) : Rule where
  toPlan := foldPlan name n op g i h
  post xs r := ∃ b, xs = [.bytes b] ∧ ∃ i', r = .word .i64 (met op (foldTerm n g).den i' b (b.size / 8)) ∧ (Odds b → Close op h.late i i')
  meets ht _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes ht
    exact ⟨(fold_base _ hb).1, ⟨b, rfl, i, (fold_base _ hb).2, fun _ => rfl⟩, nofun⟩
  same k fs hk := by
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp hk
    cases e
    cases hl : h.late with
    | false =>
      rw [hl] at hk'
      have := fun {b} => fold_fast (b := b) hk'
      refine ⟨(this (b := .empty) (by decide)).1, (this (b := .empty) (by decide)).2.1, fun ht _ => ?_⟩
      obtain ⟨b, rfl, hb⟩ := typed_bytes ht
      exact ⟨(this hb).2.2.1, ⟨b, rfl, i, (this hb).2.2.2, fun _ => rfl⟩, nofun⟩
    | true =>
      rw [hl] at hk'
      have := fun {b} => late_fast (b := b) hk'
      refine ⟨(this (b := .empty) (by decide)).1, (this (b := .empty) (by decide)).2.1, fun ht _ => ?_⟩
      obtain ⟨b, rfl, hb⟩ := typed_bytes ht
      exact ⟨(this hb).2.2.1, ⟨b, rfl, (this hb).2.2.2⟩, nofun⟩

end Entry
