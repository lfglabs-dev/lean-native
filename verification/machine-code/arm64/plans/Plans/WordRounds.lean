import Plans.Rounds
import Plans.Words

/-!
# A fold with several slots in a round, one word after the other

For a body that has no vector form, as one with a product of 64 bits: `2 ^ e` pairs of slots with one test of the loop, and the constants in
registers. The proof is one for all operations, bodies and numbers of slots.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-- The body, on a slot. -/
def foldWord (t : Term 64 .word) : Term 64 .word := t.quick.onSlot.upper.once

theorem foldWord_den {x : BitVec 64} (h : IsSlot x) (t : Term 64 .word) : (foldWord t).den x = t.den (x >>> 1) := by
  have l : (x >>> 1).toNat < 2 ^ 32 := by
    obtain ⟨y, hy, rfl⟩ := h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rw [foldWord, Term.once_den, Term.upper_den, Term.onSlot_den h, Term.quick_den l]

/-! ## The kernel

64-bit variables: 0 size in bytes, 1 the position in bytes and later the number of the element, 2 the slot, 3 the result so far, 4 what the body
makes of the slot, 7 end of the rounds in bytes, from `held` on the constants. -/

def wordOff : Nat → Exp .i64
  | 0 => v64 1
  | j + 1 => v64 1 + c64 (8 * (j + 1))

/-- Slot `j` of a round. A minimum and a maximum use the word twice, so it gets a variable. -/
def joinWord (op : Mix) (cs : List Nat) (t : Term 64 .word) (j : Nat) : Stmt :=
  let e := (foldWord t).held cs (v64 2)
  .seq (.load .i64 2 (.inp 0) (wordOff j)) (if op.twice then .seq (set 4 e) (set 3 (op.exp (v64 3) (v64 4))) else set 3 (op.exp (v64 3) e))

def Words.few (w : Words) : Nat := min w.e 3

def wordsK (name : String) (op : Mix) (w : Words) (t : Term 64 .word) (i : Nat) : K where
  name := name
  params := [.bytes]
  body := block [
    set 3 (c64 i),
    set 7 (.bin .shl (lshr (.bin .shl (v64 0) (c64 1)) (5 + w.few)) (c64 (4 + w.few))),
    holdAll 0 w.cs,
    .for_ 1 (c64 0) (v64 7) (c64 (16 * 2 ^ w.few)) (inRow (joinWord op w.cs t) (2 * 2 ^ w.few)),
    .for_ 1 (lshr (v64 7) 3) (lshr (v64 0) 3) (c64 1) (oneGather op (t.flat (v64 4)))]
  out := .word .i64 (v64 3)

/-! ## What it computes -/

variable {s : St} {inp : Nat → ByteArray} {b : ByteArray} {op : Mix} {cs : List Nat} {t : Term 64 .word} {i q : Nat}

/-- After `k` slots. The result so far is right if the slots are as Lean writes them; the run is in bounds for any bytes. -/
structure Sofar (op : Mix) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (cs : List Nat) (q k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v7 : s.vars.get (.i64, 7) = BitVec.ofNat 64 q
  consts : Held cs s.vars
  sofar : Slots b → s.vars.get (.i64, 3) = gathered op g i b k

/-- A round changes the variables 1 to 4 only. -/
theorem Sofar.set {g : BitVec 64 → BitVec 64} {k : Nat} (h : Sofar op g i b cs q k s) {j : Nat} (hj : j = 1 ∨ j = 2 ∨ j = 4) (a : BitVec 64) :
    Sofar op g i b cs q k (s.setVar (.i64, j) a) := by
  have ne : ∀ x, x ≠ j → (s.setVar (.i64, j) a).vars.get (.i64, x) = s.vars.get (.i64, x) := fun x hx =>
    get_setVar_ne _ _ fun e => hx (congrArg Prod.snd e)
  exact ⟨h.ok, (ne 0 (by omega)).trans h.v0, (ne 7 (by omega)).trans h.v7,
    fun l v hv => (ne _ (by unfold held; omega)).trans (h.consts l v hv), fun hs => (ne 3 (by omega)).trans (h.sofar hs)⟩

theorem Sofar.next {g : BitVec 64 → BitVec 64} {k : Nat} (h : Sofar op g i b cs q k s) {a : BitVec 64}
    (ha : Slots b → a = gathered op g i b (k + 1)) : Sofar op g i b cs q (k + 1) (s.setVar (.i64, 3) a) := by
  have ne : ∀ x, x ≠ 3 → (s.setVar (.i64, 3) a).vars.get (.i64, x) = s.vars.get (.i64, x) := fun x hx =>
    get_setVar_ne _ _ fun e => hx (congrArg Prod.snd e)
  exact ⟨h.ok, (ne 0 (by omega)).trans h.v0, (ne 7 (by omega)).trans h.v7,
    fun l v hv => (ne _ (by unfold held; omega)).trans (h.consts l v hv), fun hs => (get_setVar _ _ _).trans (ha hs)⟩

theorem wordOff_eval {j o : Nat} (h : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)) :
    (wordOff j).eval s.vars = BitVec.ofNat 64 (8 * (o + j)) := by
  cases j with
  | zero => exact h
  | succ j =>
    show s.vars.get (.i64, 1) + BitVec.ofNat 64 (8 * (j + 1)) = _
    rw [h, ← BitVec.ofNat_add]; congr 1; omega

theorem joinWord_exec (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {o j : Nat} (hk : o + j < b.size / 8) (h : Sofar op t.den i b cs q (o + j) s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)) : Sofar op t.den i b cs q (o + j + 1) ((joinWord op cs t j).exec inp s) ∧
      ((joinWord op cs t j).exec inp s).vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o) := by
  have ho := wordOff_eval (j := j) h1
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (Stmt.load .i64 2 (.inp 0) (wordOff j)).exec inp s := ⟨_, rfl⟩
  have x1 : s1 = s.setVar (.i64, 2) (boxedAt b (o + j)) := by
    have : s.need (decide (((wordOff j).eval s.vars).toNat + 8 ≤ (inp 0).size)) = s := by
      rw [at_ ho (by omega), h0, decide_eq_true (by omega)]
      cases s; simp only [St.need, Bool.and_true]
    rw [e1]
    show (s.need (decide (((wordOff j).eval s.vars).toNat + 8 ≤ (inp 0).size))).setVar (.i64, 2)
      (BitVec.ofNat 64 (readLE (inp 0) ((wordOff j).eval s.vars).toNat 8)) = _
    rw [this, at_ ho (by omega), h0]; rfl
  have S1 : Sofar op t.den i b cs q (o + j) s1 := by rw [x1]; exact h.set (by omega) _
  have g2 : s1.vars.get (.i64, 2) = boxedAt b (o + j) := by rw [x1]; exact get_setVar _ _ _
  have g1 : s1.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o) := by rw [x1]; exact (get_setVar_ne _ _ (by decide)).trans h1
  have v : Slots b → ((foldWord t).held cs (v64 2)).eval s1.vars = t.den (boxedAt b (o + j) >>> 1) := fun hs => by
    rw [Term.held_eval S1.consts, Term.exp_eval, ← foldWord_den (hs _ hk) t]
    exact congrArg (foldWord t).den g2
  have x : (joinWord op cs t j).exec inp s = (if op.twice then .seq (Loops.set 4 ((foldWord t).held cs (v64 2))) (Loops.set 3 (op.exp (v64 3) (v64 4)))
      else Loops.set 3 (op.exp (v64 3) ((foldWord t).held cs (v64 2)))).exec inp s1 := by rw [e1]; rfl
  rw [x]
  split
  · have S2 := S1.set (j := 4) (by omega) (((foldWord t).held cs (v64 2)).eval s1.vars)
    refine ⟨S2.next fun hs => ?_, (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans g1)⟩
    rw [op.exp_eval, gathered_succ, ← v hs]
    exact congr (congrArg op.den (S2.sofar hs)) (get_setVar _ _ _)
  · refine ⟨S1.next fun hs => ?_, (get_setVar_ne _ _ (by decide)).trans g1⟩
    rw [op.exp_eval, gathered_succ, v hs]
    exact congrArg (op.den · _) (S1.sofar hs)

theorem joinRow_exec (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {o : Nat} (h : Sofar op t.den i b cs q o s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)) : ∀ m, o + m ≤ b.size / 8 →
      Sofar op t.den i b cs q (o + m) ((inRow (joinWord op cs t) m).exec inp s) ∧
        ((inRow (joinWord op cs t) m).exec inp s).vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)
  | 0, _ => ⟨h, h1⟩
  | m + 1, hm => have ⟨h2, h3⟩ := joinRow_exec h0 hb h h1 m (by omega); joinWord_exec h0 hb (by omega) h2 h3

/-- The rounds, `n` in all. -/
theorem joinRows_exec (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {r n : Nat} (hr : 0 < r ∧ r ≤ 8) (hn : n * (16 * r) ≤ b.size % 2 ^ 63)
    (h : Sofar op t.den i b cs (n * (16 * r)) 0 s) : Sofar op t.den i b cs (n * (16 * r)) (n * (2 * r))
      ((Stmt.for_ 1 (c64 0) (v64 7) (c64 (16 * r)) (inRow (joinWord op cs t) (2 * r))).exec inp s) := by
  have hlt : b.size % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hle := Nat.mod_le b.size (2 ^ 63)
  have eight : ∀ k, k * (16 * r) = 8 * (k * (2 * r)) := fun k => by
    rw [show 16 * r = 8 * (2 * r) by omega, Nat.mul_left_comm]
  rw [for_exec (hi := v64 7) (l := 0) (n := n) (d := 16 * r) rfl (h.v7.trans (by rw [Nat.zero_add])) rfl (by omega) (by omega) h.ok]
  have := loop_inv (f := fun j u => (inRow (joinWord op cs t) (2 * r)).exec inp (u.setVar (.i64, 1) (BitVec.ofNat 64 j))) (d := 16 * r)
    (fun k => Sofar op t.den i b cs (n * (16 * r)) (k * (2 * r))) n 0 s 0 (by rw [Nat.zero_mul]; exact h) fun j u hj hu => by
      have m := Nat.mul_le_mul_right (16 * r) (show j + 1 ≤ n by omega)
      have e := eight (j + 1)
      have e' : (j + 1) * (2 * r) = j * (2 * r) + 2 * r := Nat.succ_mul ..
      simp only [Nat.zero_add] at hu ⊢
      have := (joinRow_exec h0 hb (hu.set (j := 1) (by omega) (BitVec.ofNat 64 (j * (16 * r)))) (o := j * (2 * r))
        ((get_setVar _ _ _).trans (by rw [eight])) (2 * r) (by omega)).1
      rw [e']; exact this
  rw [Nat.zero_add] at this
  exact this.set (by omega) _

theorem words_run {name : String} {w : Words} (hb : b.size < 2 ^ 64) :
    (wordsK name op w t i).inBounds [.bytes b] = true ∧
      (Slots b → (wordsK name op w t i).denote [.bytes b] = .word .i64 (gathered op t.den i b (b.size / 8))) := by
  have he : ∀ env : Env, (t.flat (v64 4)).eval env = t.den (env.get (.i64, 4)) := fun env => Term.flat_eval env (v64 4) t
  let inp := inputBuf [.bytes b]
  let s0 : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  let s1 := (set 3 (c64 i)).exec inp s0
  let s2 := (set 7 (.bin .shl (lshr (.bin .shl (v64 0) (c64 1)) (5 + w.few)) (c64 (4 + w.few)))).exec inp s1
  have small : w.few ≤ 3 := Nat.min_le_right ..
  have pos : 0 < 2 ^ w.few := Nat.two_pow_pos _
  have most : 2 ^ w.few ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) small
  have p4 : 2 ^ (4 + w.few) = 16 * 2 ^ w.few := Nat.pow_add ..
  obtain ⟨n, hn⟩ : ∃ n, n = b.size % 2 ^ 63 / (16 * 2 ^ w.few) := ⟨_, rfl⟩
  have g7 : s2.vars.get (.i64, 7) = BitVec.ofNat 64 (n * (16 * 2 ^ w.few)) := by
    rw [hn, ← p4]; exact (get_setVar _ _ _).trans (end_eval (s := s1) hb small rfl)
  have le : n * (16 * 2 ^ w.few) ≤ b.size % 2 ^ 63 := by rw [hn]; exact Nat.div_mul_le_self ..
  have le' := Nat.mod_le b.size (2 ^ 63)
  obtain ⟨a1, _, a3, a4⟩ := holdAll_exec (inp := inp) w.cs 0 s2
  have old : ∀ j, j < held → ((holdAll 0 w.cs).exec inp s2).vars.get (.i64, j) = s2.vars.get (.i64, j) := fun j hj =>
    a3 _ fun l e => by have := congrArg Prod.snd e; simp only at this; omega
  have S3 : Sofar op t.den i b w.cs (n * (16 * 2 ^ w.few)) 0 ((holdAll 0 w.cs).exec inp s2) :=
    ⟨a1, old 0 (by decide), (old 7 (by decide)).trans g7, fun l v hv => by have := a4 l v hv; rwa [Nat.zero_add] at this, fun _ => old 3 (by decide)⟩
  have S4 := joinRows_exec (inp := inp) rfl hb ⟨pos, most⟩ le S3
  let s4 := (Stmt.for_ 1 (c64 0) (v64 7) (c64 (16 * 2 ^ w.few)) (inRow (joinWord op w.cs t) (2 * 2 ^ w.few))).exec inp ((holdAll 0 w.cs).exec inp s2)
  have eight : n * (16 * 2 ^ w.few) = 8 * (n * (2 * 2 ^ w.few)) := by
    rw [show 16 * 2 ^ w.few = 8 * (2 * 2 ^ w.few) by omega, Nat.mul_left_comm]
  have lo : (lshr (v64 7) 3).eval s4.vars = BitVec.ofNat 64 (n * (2 * 2 ^ w.few)) := by
    show (show BitVec 64 from s4.vars.get (.i64, 7)) >>> 3 = _
    rw [show s4.vars.get (.i64, 7) = _ from S4.v7, eight]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have le8 : n * (2 * 2 ^ w.few) ≤ b.size / 8 := by omega
  let last := (Stmt.for_ 1 (lshr (v64 7) 3) (lshr (v64 0) 3) (c64 1) (oneGather op (t.flat (v64 4)))).exec inp s4
  have run : ∀ {r}, last.ok = true ∧ (v64 3).eval last.vars = r → _ := fun {r} =>
    run_word (k := wordsK name op w t i) (xs := [.bytes b]) (u := last) (r := r) rfl rfl
  refine ⟨(run ⟨?_, rfl⟩).1, fun hs => ?_⟩
  · exact tail_ok rfl hb le8 lo S4.ok S4.v0
  · have r := gather_words (b := b) he (inp := inp) rfl hb le8 lo ⟨S4.ok, S4.v0, S4.sofar hs⟩
    exact (run ⟨r.ok, r.v3⟩).2

end Entry
