import Plans.Table
import Entry.Sum

/-!
# One loop over the slots of an array, for every body

A round handles `u` blocks of eight slots (`step 0`, …, `step (u - 1)`) and has one test at its end. What is left goes block by block, and the
last seven slots one by one. The sums, the joins and the filters all have this loop, and its proof is here once: `over_blocks` and `over_slots`
take what a step does to an invariant, and give what the loop does to it, for every `u` up to eight.

64-bit variables: 0 size in bytes, 1 number of the slot, 9 end of the rounds, 10 end of the blocks, 11 number of the slots.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-- `step 0`, …, `step (u - 1)`. -/
def rounds (step : Nat → Stmt) : Nat → Stmt
  | 0 => .skip
  | u + 1 => .seq (rounds step u) (step u)

/-- The ends of the three loops, for `2 ^ e` blocks in a round. -/
def ends (e : Nat) : Stmt := block [
  set 11 (lshr (v64 0) 3), set 10 (.bin .shl (lshr (v64 0) 6) (c64 3)), set 9 (.bin .shl (lshr (v64 0) (6 + e)) (c64 (3 + e)))]

/-- The place of block `j` of a round. -/
def spot (j : Nat) : Exp .i64 := .bin .shl (v64 1) (c64 3) + c64 (64 * j)

def blocksLoop (e : Nat) (step : Nat → Stmt) : Stmt :=
  .seq (.for_ 1 (c64 0) (v64 9) (c64 (8 * 2 ^ e)) (rounds step (2 ^ e))) (.for_ 1 (v64 9) (v64 10) (c64 8) (step 0))

def slotsLoop (lo : Exp .i64) (slot : Stmt) : Stmt := .for_ 1 lo (v64 11) (c64 1) slot

variable {b : ByteArray} {inp : Nat → ByteArray} {s t u : St}

theorem rounds_inv {step : Nat → Stmt} (P : Nat → St → Prop) : ∀ (n : Nat) (s : St), P 0 s →
    (∀ j t, j < n → P j t → P (j + 1) ((step j).exec inp t)) → P n ((rounds step n).exec inp s)
  | 0, _, h, _ => h
  | n + 1, s, h, hs => hs n _ (Nat.lt_succ_self n) (rounds_inv P n s h fun j t hj => hs j t (Nat.lt_succ_of_lt hj))

/-- The variables of the loop. -/
def Own (j : Nat) : Prop := j ≤ 1 ∨ 9 ≤ j ∧ j ≤ 11
instance (j : Nat) : Decidable (Own j) := inferInstanceAs (Decidable (_ ∨ _))

/-- A step leaves the variables of the loop alone, and stays in bounds. -/
structure Same (s t : St) : Prop where
  ok : t.ok = s.ok
  vars : ∀ j, Own j → t.vars.get (.i64, j) = s.vars.get (.i64, j)

theorem Same.refl : Same s s := ⟨rfl, fun _ _ => rfl⟩
theorem Same.trans (h : Same s t) (h' : Same t u) : Same s u := ⟨h'.ok.trans h.ok, fun j hj => (h'.vars j hj).trans (h.vars j hj)⟩
theorem Same.word (s : St) {i : Nat} (a : BitVec 64) (hi : ¬Own i) : Same s (s.setVar (.i64, i) a) :=
  ⟨rfl, fun _ hj => get_setVar_ne _ _ fun e => by
    have : _ = i := congrArg Prod.snd e
    subst this; exact hi hj⟩
theorem Same.vec (s : St) {n i : Nat} {w : IntWidth} (a : (Ty.vec n w).Val) : Same s (s.setVar (.vec n w, i) a) :=
  ⟨rfl, fun _ _ => get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)⟩
theorem Same.bufs (s : St) (B : Bufs) : Same s { s with bufs := B } := ⟨rfl, fun _ _ => rfl⟩
theorem Above.same_vec {n i : Nat} {w : IntWidth} (h : Above (.vec n w) i s t) : Same s t :=
  ⟨h.ok, fun _ _ => h.other fun e => Ty.noConfusion e⟩
theorem Above.same_word {i : Nat} (h : Above .i64 i s t) (hi : 12 ≤ i) : Same s t :=
  ⟨h.ok, fun j hj => h.low (by unfold Own at hj; omega)⟩

/-- What the loop keeps from the state `s` before it. -/
structure Held (s t : St) : Prop where
  ok : t.ok = true
  vars : ∀ j, 9 ≤ j → j ≤ 11 → t.vars.get (.i64, j) = s.vars.get (.i64, j)

theorem Held.set1 (h : Held s t) (a : BitVec 64) : Held s (t.setVar (.i64, 1) a) :=
  ⟨h.ok, fun j h1 h2 => (get_setVar_ne _ _ fun e => by have : j = 1 := congrArg Prod.snd e; omega).trans (h.vars j h1 h2)⟩
theorem Held.same (h : Held s t) (h' : Same t u) : Held s u :=
  ⟨h'.ok.trans h.ok, fun j h1 h2 => (h'.vars j (.inr ⟨h1, h2⟩)).trans (h.vars j h1 h2)⟩

/-- An invariant that does not speak of variable 1. -/
def Still (P : Nat → St → Prop) : Prop := ∀ k t (a : BitVec 64), P k t → P k (t.setVar (.i64, 1) a)

/-- **The loop over the slots** from slot `k` on. -/
theorem over_slots {P : Nat → St → Prop} {lo : Exp .i64} {slot : Stmt} {n k : Nat} (hn : n < 2 ^ 61) (hk : k ≤ n) (ok : s.ok = true)
    (h11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 n) (hlo : lo.eval s.vars = BitVec.ofNat 64 k) (still : Still P) (h : P k s)
    (step : ∀ i t, i < n → t.ok = true → t.vars.get (.i64, 1) = BitVec.ofNat 64 i → P i t →
      Same t (slot.exec inp t) ∧ P (i + 1) (slot.exec inp t)) :
    Held s ((slotsLoop lo slot).exec inp s) ∧ P n ((slotsLoop lo slot).exec inp s) := by
  rw [slotsLoop, for_exec (hi := v64 11) (l := k) (n := n - k) (d := 1) hlo (h11.trans (by congr 1; omega)) rfl (by omega) (by omega) ok]
  have := loop_inv (f := fun i t => slot.exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (fun k t => Held s t ∧ P k t)
    (n - k) k s k ⟨⟨ok, fun _ _ _ => rfl⟩, h⟩ fun j t hj ht => by
      have r := step (k + j) _ (by omega) (ht.1.set1 (BitVec.ofNat 64 (k + j * 1))).ok ((get_setVar _ _ _).trans (by congr 1; omega))
        (still _ _ _ ht.2)
      exact ⟨(ht.1.set1 _).same r.1, r.2⟩
  rw [show k + (n - k) = n by omega] at this
  exact ⟨this.1.set1 _, still _ _ _ this.2⟩

section
variable {P : Nat → St → Prop} {step : Nat → Stmt} {m : Nat}

theorem rounds_loop {u : Nat} (pos : 0 < u) (he : u ≤ 8) (hm : m < 2 ^ 58) (ok : s.ok = true)
    (h9 : s.vars.get (.i64, 9) = BitVec.ofNat 64 (m / u * (8 * u))) (still : Still P) (h : P 0 s)
    (hs : ∀ j k t, j < u → k + j < m → t.ok = true → t.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k) → P (k + j) t →
      Same t ((step j).exec inp t) ∧ P (k + j + 1) ((step j).exec inp t)) :
    Held s ((Stmt.for_ 1 (c64 0) (v64 9) (c64 (8 * u)) (rounds step u)).exec inp s) ∧
      P (m / u * u) ((Stmt.for_ 1 (c64 0) (v64 9) (c64 (8 * u)) (rounds step u)).exec inp s) := by
  have le : m / u * u ≤ m := Nat.div_mul_le_self m u
  have eq : m / u * (8 * u) = 8 * (m / u * u) := by rw [Nat.mul_left_comm]
  rw [for_exec (hi := v64 9) (l := 0) (n := m / u) (d := 8 * u) rfl (h9.trans (by rw [Nat.zero_add])) rfl (by omega) (by omega) ok]
  have := loop_inv (f := fun i t => (rounds step u).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 8 * u)
    (fun k t => Held s t ∧ P (k * u) t) (m / u) 0 s 0 ⟨⟨ok, fun _ _ _ => rfl⟩, by rw [Nat.zero_mul]; exact h⟩ fun j t hj ht => by
      have lt : (j + 1) * u ≤ m / u * u := Nat.mul_le_mul_right u hj
      rw [Nat.succ_mul] at lt
      simp only [Nat.zero_add] at ht ⊢
      rw [show j * (8 * u) = 8 * (j * u) from Nat.mul_left_comm ..]
      let t0 := t.setVar (.i64, 1) (BitVec.ofNat 64 (8 * (j * u)))
      have r := rounds_inv (inp := inp) (step := step) (fun i t => Same t0 t ∧ P (j * u + i) t) u t0 ⟨.refl, still _ _ _ ht.2⟩
        fun i t hi ht' => by
          have r := hs i (j * u) t hi (by omega) (ht'.1.ok.trans ht.1.ok) ((ht'.1.vars 1 (by decide)).trans (get_setVar _ _ _)) ht'.2
          exact ⟨ht'.1.trans r.1, r.2⟩
      exact ⟨(ht.1.set1 _).same r.1, by rw [Nat.succ_mul]; exact r.2⟩
  rw [Nat.zero_add] at this
  exact ⟨this.1.set1 _, still _ _ _ this.2⟩

theorem rest_loop {q : Nat} (hq : q ≤ m) (hm : m < 2 ^ 58) (ok : s.ok = true)
    (h9 : s.vars.get (.i64, 9) = BitVec.ofNat 64 (8 * q)) (h10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (8 * m)) (still : Still P) (h : P q s)
    (hs : ∀ k t, k < m → t.ok = true → t.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k) → P k t →
      Same t ((step 0).exec inp t) ∧ P (k + 1) ((step 0).exec inp t)) :
    Held s ((Stmt.for_ 1 (v64 9) (v64 10) (c64 8) (step 0)).exec inp s) ∧ P m ((Stmt.for_ 1 (v64 9) (v64 10) (c64 8) (step 0)).exec inp s) := by
  rw [for_exec (lo := v64 9) (hi := v64 10) (l := 8 * q) (n := m - q) (d := 8) h9 (h10.trans (by congr 1; omega)) rfl (by omega) (by omega) ok]
  have := loop_inv (f := fun i t => (step 0).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 8) (fun k t => Held s t ∧ P k t)
    (m - q) (8 * q) s q ⟨⟨ok, fun _ _ _ => rfl⟩, h⟩ fun j t hj ht => by
      have r := hs (q + j) _ (by omega) (ht.1.set1 (BitVec.ofNat 64 (8 * q + j * 8))).ok ((get_setVar _ _ _).trans (by congr 1; omega))
        (still _ _ _ ht.2)
      exact ⟨(ht.1.set1 _).same r.1, r.2⟩
  rw [show q + (m - q) = m by omega] at this
  exact ⟨this.1.set1 _, still _ _ _ this.2⟩

/-- **The loops over the blocks.** Step `j` of a round takes block `k + j`, where the round begins at block `k`. -/
theorem over_blocks {e : Nat} (he : 2 ^ e ≤ 8) (hm : m < 2 ^ 58) (ok : s.ok = true)
    (h9 : s.vars.get (.i64, 9) = BitVec.ofNat 64 (m / 2 ^ e * (8 * 2 ^ e))) (h10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (8 * m))
    (still : Still P) (h : P 0 s)
    (hs : ∀ j k t, j < 2 ^ e → k + j < m → t.ok = true → t.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k) → P (k + j) t →
      Same t ((step j).exec inp t) ∧ P (k + j + 1) ((step j).exec inp t)) :
    Held s ((blocksLoop e step).exec inp s) ∧ P m ((blocksLoop e step).exec inp s) := by
  have pos := Nat.two_pow_pos e
  have one := rounds_loop pos he hm ok h9 still h hs
  have two := rest_loop (inp := inp) (step := step) (Nat.div_mul_le_self m (2 ^ e)) hm one.1.ok
    ((one.1.vars 9 (by omega) (by omega)).trans (h9.trans (by rw [Nat.mul_left_comm])))
    ((one.1.vars 10 (by omega) (by omega)).trans h10) still one.2 fun k t hk => hs 0 k t pos hk
  exact ⟨⟨two.1.ok, fun j h1 h2 => (two.1.vars j h1 h2).trans (one.1.vars j h1 h2)⟩, two.2⟩
end

/-- What `ends` computes. -/
structure Marks (b : ByteArray) (e : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v9 : s.vars.get (.i64, 9) = BitVec.ofNat 64 (b.size / 64 / 2 ^ e * (8 * 2 ^ e))
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (8 * (b.size / 64))
  v11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (b.size / 8)

theorem Marks.same {e : Nat} (h : Marks b e s) (h' : Same s t) : Marks b e t :=
  ⟨h'.ok.trans h.ok, (h'.vars _ (by decide)).trans h.v0, (h'.vars _ (by decide)).trans h.v9, (h'.vars _ (by decide)).trans h.v10,
    (h'.vars _ (by decide)).trans h.v11⟩

theorem shifted {x p q : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x >>> p) <<< q = BitVec.ofNat 64 (x / 2 ^ p * 2 ^ q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx]

theorem ends_exec {e : Nat} (he : 2 ^ e ≤ 8) (hb : b.size < 2 ^ 64) (ok : s.ok = true) (h0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size) :
    Marks b e ((ends e).exec inp s) ∧ (∀ v : Var, (∀ j, 9 ≤ j → j ≤ 11 → v ≠ (.i64, j)) →
      ((ends e).exec inp s).vars.get v = s.vars.get v) ∧ ((ends e).exec inp s).bufs = s.bufs := by
  have e4 : e < 4 := Nat.lt_of_not_le fun h => by have := Nat.pow_le_pow_right (n := 2) (by omega) h; omega
  let s1 := s.setVar (.i64, 11) (BitVec.ofNat 64 (b.size / 8))
  have x1 : (set 11 (lshr (v64 0) 3)).exec inp s = s1 := by
    show s.setVar (.i64, 11) ((show BitVec 64 from s.vars.get (.i64, 0)) >>> 3) = _
    rw [h0]
    refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (8 * (b.size / 64)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 6) (c64 3))).exec inp s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 6) <<< 3) = _
    rw [show s1.vars.get (.i64, 0) = _ from (get_setVar_ne _ _ (by decide)).trans h0, shifted hb]
    exact congrArg _ (congrArg _ (Nat.mul_comm _ _))
  let s3 := s2.setVar (.i64, 9) (BitVec.ofNat 64 (b.size / 64 / 2 ^ e * (8 * 2 ^ e)))
  have x3 : (set 9 (.bin .shl (lshr (v64 0) (6 + e)) (c64 (3 + e)))).exec inp s2 = s3 := by
    show s2.setVar (.i64, 9) (((show BitVec 64 from s2.vars.get (.i64, 0)) >>> ((BitVec.ofNat 64 (6 + e)).toNat % 64)) <<<
      ((BitVec.ofNat 64 (3 + e)).toNat % 64)) = _
    rw [show s2.vars.get (.i64, 0) = _ from (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h0),
      small (by omega), small (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shifted hb,
      Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have x : (ends e).exec inp s = s3 := by
    show (set 9 _).exec inp ((set 10 _).exec inp ((set 11 _).exec inp s)) = s3
    rw [x1, x2, x3]
  rw [x]
  have old : ∀ v : Var, (∀ j, 9 ≤ j → j ≤ 11 → v ≠ (.i64, j)) → s3.vars.get v = s.vars.get v := fun v h =>
    (get_setVar_ne _ _ (h 9 (by omega) (by omega))).trans ((get_setVar_ne _ _ (h 10 (by omega) (by omega))).trans
      (get_setVar_ne _ _ (h 11 (by omega) (by omega))))
  exact ⟨⟨ok, (old _ fun j h1 _ e => by have : 0 = j := congrArg Prod.snd e; omega).trans h0, get_setVar _ _ _,
    (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _),
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _))⟩, old, rfl⟩

theorem spot_eval {j k : Nat} (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k)) :
    (spot j).eval s.vars = BitVec.ofNat 64 (8 * (8 * (k + j))) := by
  show (show BitVec 64 from s.vars.get (.i64, 1)) <<< 3 + BitVec.ofNat 64 (64 * j) = _
  rw [h1, shift3, ← BitVec.ofNat_add]; congr 1; omega

theorem slot_eval {k : Nat} (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) :
    (Exp.bin .shl (v64 1) (c64 3)).eval s.vars = BitVec.ofNat 64 (8 * k) := by
  show (show BitVec 64 from s.vars.get (.i64, 1)) <<< 3 = _
  rw [h1]; exact shift3 k

end Entry
