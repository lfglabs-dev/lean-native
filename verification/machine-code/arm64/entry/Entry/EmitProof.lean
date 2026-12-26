import Entry.Emit
import Entry.Slots

/-!
# The kernels of `Emit.lean` write what they should, for all terms

`made c g b t` are the new slots for the first `t` slots of `b`. The loop for one slot computes on 32 bits and the one for two on lanes of
64, and they agree only on slots that Lean writes: `Tagged`. A run stays in bounds for any bytes, and leaves `made c g b n` if they are
`Tagged`: that is `emitTask`. `emit_fits` gives what `call_correct` needs, for every plan of `emitPlan`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops
open LeanNative.Loop.E3 (rg set_ok)
open LeanNative.Loop.Compact (L2 B2 L2_congr bin2 shuffle2 vload2 put2 vstore2 rd_put2 block2 block2_le compress2 getD_left getD_right
  evDiv next next_exec step_eq setVar_bufs)

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

variable {inp : Nat → ByteArray} {s : St} {b : ByteArray} {n t : Nat} {c : Term 32 .cond} {g : Term 32 .word} {cs : List Nat}

theorem exec_cons (a : Stmt) (l : List Stmt) : (block (a :: l)).exec inp s = (block l).exec inp (a.exec inp s) := by cases l <;> rfl

/-! ## Terms on lanes of 64 bits -/

theorem Term.noShl_bin {n : Nat} {op : Op} {a b : Term n .word} (h : ∀ d, op = .shl → b = .lit d → False) :
    (Term.bin op a b).noShl = .bin op a.noShl b.noShl := by
  cases op <;> cases b <;> first | rfl | exact (h _ rfl rfl).elim

theorem Term.noShl_den {n : Nat} (x : BitVec n) {k : Kind} (t : Term n k) : t.noShl.den x = t.den x := by
  induction t with
  | x | lit | bool => rfl
  | cmp _ _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 => simp only [Term.noShl, Term.den, h1, h2]
  | ite _ _ _ h1 h2 h3 => simp only [Term.noShl, Term.den, h1, h2, h3]
  | not _ h => simp only [Term.noShl, Term.den, h]
  | bin op a b h1 h2 =>
    by_cases h : ∃ d, op = .shl ∧ b = .lit d
    · obtain ⟨d, rfl, rfl⟩ := h
      simp only [Term.noShl, Term.den, h1, Op.den]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]
    · rw [Term.noShl_bin fun d e1 e2 => h ⟨d, e1, e2⟩]
      simp only [Term.den, h1, h2]

theorem Term.masked_den (a : Term 64 .word) (x : BitVec 64) : a.masked.den x = a.den x &&& 4294967295#64 := by
  unfold Term.masked
  split
  · show _ &&& 4294967295#64 = (_ &&& 4294967295#64) &&& 4294967295#64
    rw [BitVec.and_assoc, BitVec.and_self]
  · rfl

theorem Term.times_den (a b : Term 64 .word) (x : BitVec 64) : (Term.times a b).den x = a.den x * b.den x := by
  unfold Term.times
  split
  · exact BitVec.mul_comm _ _
  · rfl

/-- Equal, or equal in the lower 32 bits. -/
def Low : Bool → {k : Kind} → k.T 64 → k.T 64 → Prop
  | false, .word, a, b => a.setWidth 32 = b.setWidth 32
  | _, _, a, b => a = b

theorem Low.of_eq {e : Bool} {k : Kind} {a b : k.T 64} (h : a = b) : Low e a b := by
  subst h; cases e <;> cases k <;> rfl

theorem low_mask {a b : BitVec 64} (h : a.setWidth 32 = b.setWidth 32) : a &&& 4294967295#64 = b &&& 4294967295#64 := by
  have k : ∀ v : BitVec 64, (v &&& 4294967295#64).toNat = (v.setWidth 32).toNat := fun v => by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  exact BitVec.eq_of_toNat_eq (by rw [k, k, h])

theorem mask_low (a : BitVec 64) : (a &&& 4294967295#64).setWidth 32 = a.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  exact (congrArg (· % 2 ^ 32) (Nat.and_two_pow_sub_one_eq_mod a.toNat 32)).trans (Nat.mod_mod _ _)

theorem Low.bin {e : Bool} {op : Op} (h : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .and ∨ op = .or ∨ op = .xor) {a a' b b' : BitVec 64}
    (ha : Low (k := .word) e a a') (hb : Low (k := .word) e b b') : Low (k := .word) e (op.den a b) (op.den a' b') := by
  cases e with
  | true =>
    have ha : a = a' := ha
    have hb : b = b' := hb
    rw [ha, hb]; exact .of_eq rfl
  | false =>
    have ha : a.setWidth 32 = a'.setWidth 32 := ha
    have hb : b.setWidth 32 = b'.setWidth 32 := hb
    show (op.den a b).setWidth 32 = (op.den a' b').setWidth 32
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Op.den]
    · rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide), ha, hb]
    · have k := congrArg BitVec.toNat ha
      have l := congrArg BitVec.toNat hb
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at k l ⊢
      omega
    · rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_mul _ _ (by decide), ha, hb]
    · rw [BitVec.setWidth_and, BitVec.setWidth_and, ha, hb]
    · rw [BitVec.setWidth_or, BitVec.setWidth_or, ha, hb]
    · rw [BitVec.setWidth_xor, BitVec.setWidth_xor, ha, hb]

theorem Term.lowMul_den (x : BitVec 64) (e : Bool) {k : Kind} (t : Term 64 k) : Low e ((t.lowMul e).den x) (t.den x) := by
  have eqs : ∀ {k : Kind} {a b : k.T 64}, Low true a b → a = b := fun {k _ _} h => by cases k <;> exact h
  fun_induction Term.lowMul e t with
  | case1 a b ha hb =>
    show ((Term.masked _).den x).setWidth 32 = _
    rw [Term.masked_den, mask_low, Term.times_den]
    exact Low.bin (op := .mul) (e := false) (by simp) ha hb
  | case2 e a ha =>
    refine .of_eq ?_
    rw [Term.masked_den]; exact low_mask ha
  | case3 e a b ha hb | case4 e a b ha hb | case5 e a b _ ha hb | case6 e a b ha hb | case7 e a b ha hb =>
    exact Low.bin (by simp) ha hb
  | case8 e op a b _ _ _ _ _ _ _ ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case9 e c a b hc ha hb =>
    have hc := eqs hc
    simp only [Term.den, hc]
    cases c.den x
    · exact hb
    · exact ha
  | case10 e op a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case11 e a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case12 e a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case13 e a ha => refine .of_eq ?_; simp only [Term.den, eqs ha]
  | case14 => exact .of_eq rfl

theorem lane_word (t : Term 32 .word) (x : BitVec 32) : t.lane.den (x.setWidth 64) = (t.den x).setWidth 64 :=
  (Term.lowMul_den _ true _ : _ = _).trans
    ((Term.noShl_den _ _).trans ((Term.simp_den _ _).trans (widen_word (by decide) (by decide) x t)))
theorem lane_cond (t : Term 32 .cond) (x : BitVec 32) : t.lane.den (x.setWidth 64) = t.den x :=
  (Term.lowMul_den _ true _ : _ = _).trans
    ((Term.noShl_den _ _).trans ((Term.simp_den _ _).trans (widen_cond (by decide) (by decide) x t)))

/-! ## Slots -/

/-- The number in a slot, and the slot of a number. -/
def num (w : BitVec 64) : BitVec 32 := (w >>> 1).setWidth 32
def tag (y : BitVec 32) : BitVec 64 := y.setWidth 64 + y.setWidth 64 + 1#64

theorem tag_toNat (y : BitVec 32) : (tag y).toNat = 2 * y.toNat + 1 := by
  have := y.isLt
  rw [tag, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth]
  show ((y.toNat % 2 ^ 64 + y.toNat % 2 ^ 64) % 2 ^ 64 + 1) % 2 ^ 64 = _
  omega

theorem tag_shift (y : BitVec 32) : tag y >>> 1 = y.setWidth 64 := by
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, tag_toNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]; omega

/-- The first `n` words are slots of numbers of 32 bits. -/
def Tagged (b : ByteArray) (n : Nat) : Prop := ∀ i, i < n → rd .i64 b i = tag (num (rd .i64 b i))

/-- The new slots for the first `t` slots. -/
def made (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) (t : Nat) : List (BitVec 64) :=
  (((List.range t).map (rd .i64 b)).filter fun w => c.den (num w)).map fun w => tag (g.den (num w))

theorem made_le (t : Nat) : (made c g b t).length ≤ t := by
  rw [made, List.length_map]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_range]; exact Nat.le_refl _

theorem made_add (t k : Nat) : made c g b (t + k) = made c g b t ++
    ((List.range k).filter fun i => c.den (num (rd .i64 b (t + i)))).map fun i => tag (g.den (num (rd .i64 b (t + i)))) := by
  unfold made
  rw [List.range_add, List.map_append, List.filter_append, List.map_append]
  congr 1
  rw [List.map_map, List.filter_map, List.map_map]
  rfl

theorem made_succ (t : Nat) : made c g b (t + 1) =
    made c g b t ++ if c.den (num (rd .i64 b t)) then [tag (g.den (num (rd .i64 b t)))] else [] := by
  rw [made_add, show List.range 1 = [0] from rfl, List.filter_cons, List.filter_nil, Nat.add_zero]
  split <;> rfl

/-- What the loops write for the slot `w`: by numbers of 32 bits, and by lanes. -/
def narrow (g : Term 32 .word) (w : BitVec 64) : BitVec 64 := if g = .x then w else tag (g.den (num w))
def slotWord (g : Term 32 .word) (w : BitVec 64) : BitVec 64 :=
  if g = .x then w else g.lane.den (w >>> 1) + g.lane.den (w >>> 1) + 1#64

theorem good_shift {w : BitVec 64} (h : w = tag (num w)) : w >>> 1 = (num w).setWidth 64 :=
  (congrArg (fun v : BitVec 64 => v >>> 1) h).trans (tag_shift _)

theorem narrow_good {w : BitVec 64} (h : w = tag (num w)) : narrow g w = tag (g.den (num w)) := by
  unfold narrow; split
  · next e => rw [e]; exact h
  · rfl

theorem slotWord_good {w : BitVec 64} (h : w = tag (num w)) : slotWord g w = tag (g.den (num w)) := by
  unfold slotWord; split
  · next e => rw [e]; exact h
  · rw [good_shift h, lane_word]; rfl

theorem newSlot_eval {env : Env} {w : BitVec 64} (h4 : env.get (.i64, 4) = w) (h0 : env.get (.i32, 0) = num w) :
    (newSlot g).eval env = narrow g w := by
  unfold newSlot narrow
  split
  · exact h4
  · show ((g.exp (w := .i32) (.var 0)).eval env).setWidth 64 + ((g.exp (w := .i32) (.var 0)).eval env).setWidth 64 + 1#64 = _
    rw [Term.exp_eval, show (Exp.var 0 : Exp .i32).eval env = num w from h0]; rfl

theorem newSlots_eval {env : Env} {f : Nat → BitVec 64} (hh : Hoisted 2 .i64 cs env) (h0 : env.get (.vec 2 .i64, 0) = L2 f)
    (h2 : env.get (.vec 2 .i64, 2) = L2 fun i => f i >>> 1) {r : Pair} (hr : newSlots cs g = some r) :
    r.eval env = L2 fun i => slotWord g (f i) := by
  unfold newSlots at hr
  unfold slotWord
  split at hr
  · next e => cases hr; simp only [e, ite_true]; exact h0
  · next e =>
    obtain ⟨r, h, rfl⟩ := Option.map_eq_some_iff.mp hr
    have v := Term.vexp_eval hh (e := nums) (f := fun i : Fin 2 => f i >>> 1) h2 _ h
    simp only [e, ite_false]
    exact bin2 .add (bin2 .add (f := fun i => g.lane.den (f i >>> 1)) (g := fun i => g.lane.den (f i >>> 1)) v v)
      (g := fun _ => 1#64) (constant_eval hh 1)

/-! ## The frame of both loops -/

/-- `m` treats the first `t` slots, for some `t`, and leaves `8 * t` in variable 1. -/
def Middle (P : Nat → St → Prop) (inp : Nat → ByteArray) (n : Nat) (m : Stmt) : Prop :=
  (.i64, 5) ∉ m.assigned ∧ ∀ s, rg s 0 = (inp 0).size → (s.bufs.get 0).size = 16 + 8 * n → s.ok = true → P 0 s →
    ∃ t, t ≤ n ∧ (m.exec inp s).ok = true ∧ P t (m.exec inp s) ∧ rg (m.exec inp s) 1 = t * 8

/-- `P` speaks of the buffers and of the variables 0 and 3 only. -/
def Stays (P : Nat → St → Prop) : Prop :=
  ∀ t s s', s'.bufs = s.bufs → rg s' 0 = rg s 0 → rg s' 3 = rg s 3 → P t s → P t s'

theorem Stays.set {P : Nat → St → Prop} (h : Stays P) {t : Nat} {s : St} {v : Var} (a : v.1.Val) (h0 : v ≠ (.i64, 0)) (h3 : v ≠ (.i64, 3))
    (p : P t s) : P t (s.setVar v a) :=
  h t s _ rfl (congrArg BitVec.toNat (setVar_ne _ _ h0.symm)) (congrArg BitVec.toNat (setVar_ne _ _ h3.symm)) p

theorem none_middle {P : Nat → St → Prop} (h : Stays P) : Middle P inp n noBlocks :=
  ⟨by simp [noBlocks, Loops.set, Stmt.assigned], fun _ _ _ ok I =>
    ⟨0, Nat.zero_le _, ok, h.set _ (by decide) (by decide) I, (set_ok (inp := inp) (EvN.lit 0 (by decide))).1⟩⟩

theorem ofNat_eval {e : Exp .i64} {k : Nat} (h : EvN s.vars e k) : e.eval s.vars = BitVec.ofNat 64 k :=
  (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _)).symm.trans (congrArg (BitVec.ofNat 64) h)

theorem loops_exec {P : Nat → St → Prop} {m one : Stmt} {size : Exp .i64} (stay : Stays P) (hm : Middle P inp n m)
    (start : ∀ s, rg s 0 = (inp 0).size → rg s 3 = 16 → rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n → P 0 s)
    (step : ∀ s t, P t s → rg s 2 = t * 8 → t < n → (s.bufs.get 0).size = 16 + 8 * n →
      (one.exec inp s).ok = s.ok ∧ P (t + 1) (one.exec inp s))
    (h0 : rg s 0 = (inp 0).size) (hn : n = (inp 0).size / 8) (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : (inp 0).size < 2 ^ 60)
    (ok : s.ok = true) : ((slotLoops m one size).exec inp s).ok = true ∧ ∃ u, P n u ∧ (u.bufs.get 0).size = 16 + 8 * n ∧
      ∀ i, rd .i64 (((slotLoops m one size).exec inp s).bufs.get 0) i = if i = 0 then size.eval u.vars else rd .i64 (u.bufs.get 0) i := by
  obtain ⟨z, hz⟩ : ∃ z, z = (inp 0).size := ⟨_, rfl⟩
  rw [← hz] at h0 hn small
  have d8 := Nat.div_mul_le_self z 8
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s) (i := 5) (x := z / 8 * 8) (e := slotsEnd * c64 8)
    (EvN.mul (evDiv (show EvN s.vars (v64 0) z from h0) 8 (by decide)) (EvN.lit 8 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Loops.set 5 (slotsEnd * c64 8)).exec inp s := ⟨_, rfl⟩
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact setVar_bufs _ _ _
  change rg ((Loops.set 5 (slotsEnd * c64 8)).exec inp s) 5 = _ at a2
  change ∀ j, j ≠ 5 → rg ((Loops.set 5 (slotsEnd * c64 8)).exec inp s) j = _ at a2'
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h0
  have v3 : EvN s2.vars slotsEnd n := by rw [hn]; exact evDiv (show EvN s2.vars (v64 0) z from h2) 8 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c64 8) slotsEnd).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [← ofNat_eval v3]; exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 8 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 n := by rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c64 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c64 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact setVar_bufs _ _ _
  rw [← e4] at a4 a4'
  have g0 : rg s4 0 = z := by rw [a4' 0 (by decide)]; unfold rg; rw [w3.1]; exact h2
  have g5 : rg s4 5 = z / 8 * 8 := by rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 8 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, ok]
  obtain ⟨t, ht, o5, I5, g1'⟩ := hm.2 s4 (g0.trans hz) b4 ok4 (start s4 (g0.trans hz) a4 (by rw [x4.1, c3]))
  have g5' : rg (m.exec inp s4) 5 = z / 8 * 8 := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ hm.1 s4)
  have b5 := (exec_size inp m s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = m.exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := v64 1) (hi := v64 5) (step := c64 8) (body := one) (s := s5)
    (fun k u => P (t + k) u) (show EvN s5.vars (v64 1) _ from g1') (show EvN s5.vars (v64 5) _ from g5')
    (EvN.lit 8 (by decide)) (by decide) (by omega) o5 (fun k t a I => stay.set _ (by decide) (by decide) I) I5
    (fun k u hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := step u (t + k) I (h2.trans (by omega)) (by omega) ((ar.size 0).trans b5)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (v64 1) (v64 5) (c64 8) one) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (v64 1) (v64 5) (c64 8) one).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  have et : t + trip (t * 8) (z / 8 * 8) 8 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  rw [et] at I6
  have z7 : 0 * 8 + 8 ≤ (s6.bufs.get 0).size := by omega
  have r7 : (Stmt.store .i64 0 (c64 0) size).exec inp s6 = s6.put .i64 0 0 (size.eval s6.vars) :=
    exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (slotLoops m one size).exec inp s = s6.put .i64 0 0 (size.eval s6.vars) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  exact ⟨by rw [ex]; exact o6, s6, I6, b6, fun i => by rw [ex, put_rd (by decide) _ _ z7]⟩

/-! ## The blocks of two slots -/

theorem Hoisted.keep {env env' : Env} (h : Hoisted 2 .i64 cs env)
    (k : ∀ i, env'.get (.vec 2 .i64, first + i) = env.get (.vec 2 .i64, first + i)) : Hoisted 2 .i64 cs env' :=
  fun i v hv => (k i).trans (h i v hv)

theorem hoist_assigned : ∀ (vs : List Nat) (i j : Nat), (Ty.i64, j) ∉ (hoist 2 .i64 i vs).assigned
  | [], _, _ => by simp [hoist, Stmt.assigned]
  | _ :: vs, i, j => by simp [hoist, Stmt.assigned, hoist_assigned vs (i + 1) j]

theorem pairs_middle {P : Nat → St → Prop} {two : Stmt} (stay : Stays P) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60)
    (h1 : (.i64, 1) ∉ two.assigned) (h5 : (.i64, 5) ∉ two.assigned) (hc : ∀ i, (.vec 2 .i64, first + i) ∉ two.assigned)
    (step : ∀ s t, P t s → Hoisted 2 .i64 cs s.vars → rg s 2 = t * 8 → t + 2 ≤ n → (s.bufs.get 0).size = 16 + 8 * n →
      (two.exec inp s).ok = s.ok ∧ P (t + 2) (two.exec inp s)) : Middle P inp n (pairs cs two) := by
  refine ⟨?_, fun s h0 hb ok I => ?_⟩
  · simp [pairs, block, Loops.set, Stmt.assigned, hoist_assigned, h5]
  obtain ⟨z, hz⟩ : ∃ z, z = (inp 0).size := ⟨_, rfl⟩
  rw [← hz] at h0 hn small
  have d16 := Nat.div_mul_le_self z 16
  obtain ⟨a1, a2, a3, a4⟩ := hoist_exec (inp := inp) (n := 2) (w := .i64) cs first s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (hoist 2 .i64 first cs).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  have r1 : ∀ j, rg s1 j = rg s j := fun j => congrArg BitVec.toNat (a3 _ fun _ e => by cases (Prod.mk.inj e).1)
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / 16 * 16) (e := .bin .udiv (v64 0) (c64 16) * c64 16)
    (EvN.mul (evDiv (show EvN s1.vars (v64 0) z from (r1 0).trans h0) 16 (by decide)) (EvN.lit 16 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .udiv (v64 0) (c64 16) * c64 16)).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  have H2 : Hoisted 2 .i64 cs s2.vars := Hoisted.keep (env := s1.vars) a4 fun i => by
    rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, a2, hb]
  have I2 : P (0 * 2) s2 := stay 0 s s2 (x2.1.trans a2) ((b2 0 (by decide)).trans (r1 0)) ((b2 3 (by decide)).trans (r1 3)) I
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := v64 1) (step := c64 16) (body := two) (s := s2)
    (fun k t => P (k * 2) t ∧ Hoisted 2 .i64 cs t.vars) (EvN.lit 0 (by decide)) (show EvN s2.vars (v64 1) _ from b1)
    (EvN.lit 16 (by decide)) (by decide) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨stay.set _ (by decide) (by decide) I.1, I.2.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1⟩) ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := step t (k * 2) I.1 I.2 (h2.trans (by omega)) (by omega) ((ar.size 0).trans B2)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, I.2.keep fun i => exec_vars inp _ (hc i) t⟩)
  rw [LeanNative.Loop.trip_mul (by decide)] at J3
  have ex : (pairs cs two).exec inp s = (Stmt.for_ 2 (c64 0) (v64 1) (c64 16) two).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / 16 * 2, by omega, o3, J3, Eq.trans ?_ (b1.trans (by omega))⟩
  exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, h1]) s2)

/-- After the load: the slots, their numbers, and nothing else is new. -/
theorem loadTwo_exec {l : List Stmt} (hh : Hoisted 2 .i64 cs s.vars) (h2 : rg s 2 = t * 8) (ht : (t + 2) * 8 ≤ (inp 0).size) :
    ∃ u, (block (loadTwo ++ l)).exec inp s = (block l).exec inp u ∧ u.bufs = s.bufs ∧ u.ok = s.ok ∧ (∀ j, rg u j = rg s j) ∧
      Hoisted 2 .i64 cs u.vars ∧ u.vars.get (.vec 2 .i64, 0) = L2 (fun i => rd .i64 (inp 0) (t + i)) ∧
      u.vars.get (.vec 2 .i64, 2) = L2 fun i => rd .i64 (inp 0) (t + i) >>> 1 := by
  obtain ⟨f, ef⟩ : ∃ f : Nat → BitVec 64, f = fun i => rd .i64 (inp 0) (t + i) := ⟨_, rfl⟩
  have r1 : (Stmt.vload 2 .i64 0 (.inp 0) (v64 2)).exec inp s = s.setVar (.vec 2 .i64, 0) (L2 f) := by
    rw [ef]; exact vload2 (src := .inp 0) (p := t) (show EvN s.vars (v64 2) (t * 8) from h2) ht
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 2 .i64, 0) (L2 f) := ⟨_, rfl⟩
  have v1 : s1.vars.get (.vec 2 .i64, 0) = L2 f := by rw [e1]; exact setVar_same _ _ _
  have r2 : (Stmt.vset 2 .i64 2 (.bin .lshr (.var 0) (.splat (.lit 1#64)))).exec inp s1 =
      s1.setVar (.vec 2 .i64, 2) (L2 fun i => f i >>> 1) :=
    congrArg (s1.setVar _) (bin2 .lshr (x := .var 0) v1 (g := fun _ => 1#64) rfl)
  refine ⟨s1.setVar (.vec 2 .i64, 2) (L2 fun i => f i >>> 1), ?_, by rw [e1]; rfl, by rw [e1]; rfl, fun j => ?_, hh.keep fun i => ?_,
    ?_, ?_⟩
  · show (block (_ :: _ :: l)).exec inp s = _
    rw [exec_cons, exec_cons, r1, ← e1, r2]
  · rw [e1]; exact congrArg BitVec.toNat ((setVar_ne _ _ (by simp)).trans (setVar_ne _ _ (by simp)))
  · rw [e1]
    exact (setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; simp [first] at this; omega).trans
      (setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; simp [first] at this)
  · rw [← ef]; exact (setVar_ne _ _ (by decide)).trans v1
  · rw [show (fun i => rd .i64 (inp 0) (t + i) >>> 1) = fun i => f i >>> 1 by rw [ef]]; exact setVar_same _ _ _

/-! ## The filter -/

/-- The slots `L` are in the buffer. -/
structure Filled (n : Nat) (L : List (BitVec 64)) (s : St) : Prop where
  j : rg s 3 = 16 + 8 * L.length
  slot : ∀ i, i < L.length → rd .i64 (s.bufs.get 0) (2 + i) = L.getD i 0
  cap : rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n

theorem Filled.more {s s' : St} {L B : List (BitVec 64)} (I : Filled n L s) (hj : rg s' 3 = 16 + 8 * L.length + B.length * 8)
    (old : ∀ i, i < 2 + L.length → rd .i64 (s'.bufs.get 0) i = rd .i64 (s.bufs.get 0) i)
    (new : ∀ i, i < B.length → rd .i64 (s'.bufs.get 0) (2 + L.length + i) = B.getD i 0) : Filled n (L ++ B) s' := by
  refine ⟨by rw [hj, List.length_append]; omega, fun i hi => ?_, (old 1 (by omega)).trans I.cap⟩
  rw [List.length_append] at hi
  by_cases h : i < L.length
  · rw [getD_left h, ← I.slot i h]; exact old _ (by omega)
  · rw [getD_right (by omega), ← new _ (by omega)]
    exact congrArg (rd .i64 _) (by omega)

/-- After `t` slots: some new slots, at most `t`, and those of `made` if the input is `Tagged`. -/
def Sent (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) (n t : Nat) (s : St) : Prop :=
  ∃ L, L.length ≤ t ∧ Filled n L s ∧ (Tagged b n → L = made c g b t)

theorem sent_stays : Stays (Sent c g b n) := fun _ _ _ hb _ h3 ⟨L, h1, I, h2⟩ =>
  ⟨L, h1, ⟨h3.trans I.j, by rw [hb]; exact I.slot, by rw [hb]; exact I.cap⟩, h2⟩

/-- What both loops for one slot do first. -/
theorem loadOne_exec {l : List Stmt} (h2 : rg s 2 = t * 8) (ht : t * 8 + 8 ≤ (inp 0).size) :
    ∃ u, (block (.load .i64 4 (.inp 0) (v64 2) :: slotNum :: l)).exec inp s = (block l).exec inp u ∧ u.bufs = s.bufs ∧ u.ok = s.ok ∧
      (∀ j, j ≠ 4 → rg u j = rg s j) ∧ (newSlot g).eval u.vars = narrow g (rd .i64 (inp 0) t) ∧
      u.vars.get (.i32, 0) = num (rd .i64 (inp 0) t) := by
  obtain ⟨w, ew⟩ : ∃ w, w = rd .i64 (inp 0) t := ⟨_, rfl⟩
  have r1 : (Stmt.load .i64 4 (.inp 0) (v64 2)).exec inp s = s.setVar (.i64, 4) w := by
    rw [ew]; exact exec_load (i := t) (show EvN s.vars (v64 2) (t * 8) from h2) ht
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.i64, 4) w := ⟨_, rfl⟩
  have w1 : s1.vars.get (.i64, 4) = w := by rw [e1]; exact setVar_same _ _ _
  have r2 : slotNum.exec inp s1 = s1.setVar (.i32, 0) (num w) := by
    refine congrArg (s1.setVar (.i32, 0)) ?_
    show ((s1.vars.get (.i64, 4) : BitVec 64) >>> (1#64)).setWidth 32 = _
    rw [w1]; rfl
  have x2 : (s1.setVar (.i32, 0) (num w)).vars.get (.i32, 0) = num w := setVar_same _ _ _
  refine ⟨s1.setVar (.i32, 0) (num w), by rw [exec_cons, exec_cons, r1, ← e1, r2], by rw [e1]; rfl, by rw [e1]; rfl, fun j hj => ?_, ?_, ?_⟩
  · rw [e1]
    exact congrArg BitVec.toNat ((setVar_ne _ _ (by simp)).trans (setVar_ne _ _ (by simpa using hj)))
  · rw [← ew]; exact newSlot_eval ((setVar_ne _ _ (by decide)).trans w1) x2
  · rw [← ew]; exact x2

theorem oneEmit_exec (I : Sent c g (inp 0) n t s) (h2 : rg s 2 = t * 8) (ht : t < n) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((oneEmit c g).exec inp s).ok = s.ok ∧ Sent c g (inp 0) n (t + 1) ((oneEmit c g).exec inp s) := by
  obtain ⟨L, hL, I, hm⟩ := I
  obtain ⟨u, eu, ub, uk, uv, u4, u0⟩ := loadOne_exec (inp := inp) (g := g) (l := [.store .i64 0 (v64 3) (newSlot g),
    Loops.set 3 (v64 3 + .bin .shl (.conv false .i64 (c.exp (w := .i32) (.var 0))) (c64 3))]) h2 (by omega)
  have hw : Tagged (inp 0) n → narrow g (rd .i64 (inp 0) t) = tag (g.den (num (rd .i64 (inp 0) t))) := fun G => narrow_good (G t ht)
  have ma := made_succ (c := c) (g := g) (b := inp 0) t
  generalize rd .i64 (inp 0) t = w at u4 u0 hw ma
  have j2 : rg u 3 = 16 + 8 * L.length := (uv 3 (by decide)).trans I.j
  have z2 : (2 + L.length) * 8 + 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have r3 : (Stmt.store .i64 0 (v64 3) (newSlot g)).exec inp u = u.put .i64 0 (2 + L.length) (narrow g w) := by
    rw [← u4]
    exact exec_store (i := 2 + L.length) (show EvN u.vars (v64 3) ((2 + L.length) * 8) from j2.trans (by omega)) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = u.put .i64 0 (2 + L.length) (narrow g w) := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (s3.bufs.get 0) i = if i = 2 + L.length then narrow g w else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [e3, put_rd (by decide) _ _ z2, ub]
  have v3 : s3.vars = u.vars := by rw [e3]; rfl
  have ex : (oneEmit c g).exec inp s = (next (.conv false .i64 (c.exp (w := .i32) (.var 0)))).exec inp s3 := by
    rw [e3, ← r3]; exact eu.trans ((exec_cons _ _).trans (step_eq _ _ _))
  have hc : EvN s3.vars (.conv false .i64 (c.exp (w := .i32) (.var 0))) (if c.den (num w) then [narrow g w] else []).length := by
    show (((c.exp (w := .i32) (.var 0)).eval s3.vars).setWidth 64).toNat = _
    rw [Term.exp_eval, v3, show (Exp.var 0 : Exp .i32).eval u.vars = num w from u0]
    show ((BitVec.ofBool (c.den (num w))).setWidth 64).toNat = _
    cases c.den (num w) <;> rfl
  have hB : (if c.den (num w) then [narrow g w] else []).length ≤ 1 := by split <;> simp
  have hj := next_exec (inp := inp) (J := 16 + 8 * L.length) (by unfold rg; rw [v3]; exact j2) hc (by omega)
  have hbuf : ((oneEmit c g).exec inp s).bufs = s3.bufs := by rw [ex]; rfl
  refine ⟨by rw [ex, show ((next (.conv false .i64 (c.exp (w := .i32) (.var 0)))).exec inp s3).ok = s3.ok from rfl, e3]; exact uk,
    L ++ if c.den (num w) then [narrow g w] else [], by rw [List.length_append]; omega,
    I.more (by rw [ex]; exact hj) (fun i hi => by rw [hbuf, rb, ite_eq_right (by omega)]) fun i hi => ?_, fun G => ?_⟩
  · have h0 : i = 0 := by omega
    subst h0
    rw [hbuf, rb, ite_eq_left (Nat.add_zero _)]
    split at hi
    · next h => rw [ite_eq_left h]; rfl
    · exact absurd hi (by simp)
  · rw [ma, hm G, hw G]

theorem twoEmit_exec {m : VExp 2 .i1} {r : Pair} (hm : c.lane.vexp 2 cs (w := .i64) nums = some m) (hr : newSlots cs g = some r)
    (I : Sent c g (inp 0) n t s) (hh : Hoisted 2 .i64 cs s.vars) (h2 : rg s 2 = t * 8) (ht : t + 2 ≤ n) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((twoEmit m r (constant 2 .i64 cs 1)).exec inp s).ok = s.ok ∧
      Sent c g (inp 0) n (t + 2) ((twoEmit m r (constant 2 .i64 cs 1)).exec inp s) := by
  obtain ⟨L, hL, I, hk⟩ := I
  obtain ⟨u, eu, ub, uk, uv, uh, u0, u2⟩ := loadTwo_exec (inp := inp) (l := [
    .vset 2 .i1 0 m, .vstore 2 .i64 0 (v64 3) (.compress (.var 0) r), .vset 2 .i64 1 (.compress (.var 0) (constant 2 .i64 cs 1)),
    .vset 2 .i64 1 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))), .lane 2 .i64 4 (.var 1) 0,
    Loops.set 3 (v64 3 + .bin .shl (v64 4) (c64 3))]) hh h2 (by omega)
  have hw : Tagged (inp 0) n → ∀ i, i < 2 → rd .i64 (inp 0) (t + i) = tag (num (rd .i64 (inp 0) (t + i))) := fun G i hi => G _ (by omega)
  have ma := made_add (c := c) (g := g) (b := inp 0) t 2
  obtain ⟨f, ef⟩ : ∃ f : Nat → BitVec 64, f = fun i => rd .i64 (inp 0) (t + i) := ⟨_, rfl⟩
  have ef' : ∀ i, rd .i64 (inp 0) (t + i) = f i := fun i => by rw [ef]
  simp only [ef'] at u0 u2 hw ma
  obtain ⟨k, ek⟩ : ∃ k : Nat → Bool, k = fun i => c.lane.den (f i >>> 1) := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h : Nat → BitVec 64, h = fun i => slotWord g (f i) := ⟨_, rfl⟩
  have em : m.eval u.vars = B2 k := by
    rw [ek]; exact Term.vexp_eval uh (e := nums) (f := fun i : Fin 2 => f i >>> 1) u2 _ hm
  have er : r.eval u.vars = L2 h := by rw [eh]; exact newSlots_eval uh u0 u2 hr
  have eo : (constant 2 .i64 cs 1).eval u.vars = L2 fun _ => 1#64 := constant_eval uh 1
  have eB : Tagged (inp 0) n → block2 k h = ((List.range 2).filter fun i => c.den (num (f i))).map fun i => tag (g.den (num (f i))) := by
    intro G
    have a : ∀ i, i < 2 → k i = c.den (num (f i)) := fun i hi => by rw [ek]; show c.lane.den _ = _; rw [good_shift (hw G i hi), lane_cond]
    have b : ∀ i, i < 2 → h i = tag (g.den (num (f i))) := fun i hi => by rw [eh]; exact slotWord_good (hw G i hi)
    unfold block2
    rw [List.filter_congr fun i hi => a i (List.mem_range.1 hi)]
    exact List.map_congr_left fun i hi => b i (List.mem_range.1 (List.mem_filter.1 hi).1)
  -- the mask
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = u.setVar (.vec 2 .i1, 0) (B2 k) := ⟨_, rfl⟩
  have r2 : (Stmt.vset 2 .i1 0 m).exec inp u = s2 := by rw [e2]; exact congrArg (u.setVar _) em
  have m2 : (VExp.var 0 : VExp 2 .i1).eval s2.vars = B2 k := by rw [e2]; exact setVar_same _ _ _
  have er2 : r.eval s2.vars = L2 h := by
    rw [eh]
    exact newSlots_eval (uh.keep fun i => by rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1)
      (by rw [e2]; exact (setVar_ne _ _ (by decide)).trans u0) (by rw [e2]; exact (setVar_ne _ _ (by decide)).trans u2) hr
  have eo2 : (constant 2 .i64 cs 1).eval s2.vars = L2 fun _ => 1#64 :=
    constant_eval (uh.keep fun i => by rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1) 1
  have j2 : rg s2 3 = (2 + L.length) * 8 := by
    rw [e2]; exact (congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans (((uv 3).trans I.j).trans (by omega))
  have b2 : s2.bufs = s.bufs := by rw [e2]; exact ub
  have z2 : (2 + L.length + 2) * 8 ≤ (s2.bufs.get 0).size := by rw [b2]; omega
  -- the kept slots
  have r3 := vstore2 (inp := inp) (p := 2 + L.length) (show EvN s2.vars (v64 3) ((2 + L.length) * 8) from j2) (compress2 m2 er2) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = put2 s2 0 (2 + L.length) fun i => (block2 k h).getD i 0 := ⟨_, rfl⟩
  rw [← e3] at r3
  have w3 : s3.vars = s2.vars := by rw [e3]; rfl
  -- their number
  have hB := block2_le k h
  obtain ⟨q, eq⟩ : ∃ q, q = (block2 k h).length := ⟨_, rfl⟩
  obtain ⟨o, eo'⟩ : ∃ o : Nat → Nat, o = fun i => if i < q then 1 else 0 := ⟨_, rfl⟩
  have ones : ∀ i, (block2 k fun _ => 1#64).getD i 0 = BitVec.ofNat 64 (o i) := by
    intro i
    have a : block2 k (fun _ => 1#64) = List.replicate q 1#64 := by
      rw [eq, block2, block2, List.length_map]; exact List.map_const' ..
    rw [a, List.getD_eq_getElem?_getD, List.getElem?_replicate, eo']
    show Option.getD (if i < q then _ else _) _ = BitVec.ofNat 64 (if i < q then 1 else 0)
    split <;> rfl
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (o i)) := ⟨_, rfl⟩
  have r4 : (Stmt.vset 2 .i64 1 (.compress (.var 0) (constant 2 .i64 cs 1))).exec inp s3 = s4 := by
    rw [e4]
    exact congrArg (s3.setVar _) ((compress2 (by rw [w3]; exact m2) (by rw [w3]; exact eo2)).trans (L2_congr fun i _ => ones i))
  have v4 : (VExp.var 1 : Pair).eval s4.vars = L2 fun i => BitVec.ofNat 64 (o i) := by rw [e4]; exact setVar_same _ _ _
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = s4.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (o i + o (maskAt [1, 0] 2 i))) := ⟨_, rfl⟩
  have r5 : (Stmt.vset 2 .i64 1 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1)))).exec inp s4 = s5 := by
    rw [e5]
    refine congrArg (s4.setVar _) ((bin2 .add v4 (shuffle2 v4 (by decide))).trans (L2_congr fun i _ => ?_))
    show BitVec.ofNat 64 (o i) + BitVec.ofNat 64 (o (maskAt [1, 0] 2 i)) = _
    rw [BitVec.ofNat_add]
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.lane 2 .i64 4 (.var 1) 0).exec inp s5 := ⟨_, rfl⟩
  have o6 : s6.ok = s.ok := by rw [e6, e5, e4]; show s3.ok = _; rw [e3, e2]; exact uk
  have b6 : s6.bufs = s3.bufs := by rw [e6, e5, e4]; rfl
  have j6 : rg s6 3 = 16 + 8 * L.length := by
    rw [e6, e5, e4]
    refine (congrArg BitVec.toNat ((setVar_ne _ _ (by decide)).trans ((setVar_ne _ _ (by decide)).trans (setVar_ne _ _ (by decide))))).trans ?_
    rw [w3]; exact j2.trans (by omega)
  have v6 : EvN s6.vars (v64 4) (block2 k h).length := by
    rw [e6]
    refine (congrArg BitVec.toNat (setVar_same _ _ _)).trans ?_
    rw [show (VExp.var 1 : Pair).eval s5.vars = _ from (by rw [e5]; exact setVar_same _ _ _ :
      s5.vars.get (.vec 2 .i64, 1) = L2 fun i => BitVec.ofNat 64 (o i + o (maskAt [1, 0] 2 i))), ← eq]
    show (BitVec.ofNat 64 (o 0 + o 1)).toNat = q
    rw [eo']
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with e | e | e <;> subst e <;> rfl
  have ex : (twoEmit m r (constant 2 .i64 cs 1)).exec inp s = (next (v64 4)).exec inp s6 := by
    refine eu.trans ?_
    rw [exec_cons, r2, exec_cons, r3, exec_cons, r4, exec_cons, r5, exec_cons, ← e6]
    exact step_eq _ _ _
  have hj := next_exec (inp := inp) j6 v6 (by omega)
  have rb : ∀ i, rd .i64 (((twoEmit m r (constant 2 .i64 cs 1)).exec inp s).bufs.get 0) i = if i = 2 + L.length then (block2 k h).getD 0 0
      else if i = 2 + L.length + 1 then (block2 k h).getD 1 0 else rd .i64 (s.bufs.get 0) i := by
    intro i
    rw [ex, show ((next (v64 4)).exec inp s6).bufs = s6.bufs from rfl, b6, e3, rd_put2 z2, b2]
  refine ⟨by rw [ex]; exact o6, L ++ block2 k h, by rw [List.length_append]; omega,
    I.more (by rw [ex]; exact hj) (fun i hi => (rb i).trans (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])) fun i hi => ?_,
    fun G => by rw [ma, hk G, eB G]⟩
  refine (rb _).trans ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact ite_eq_left rfl
  · rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem emitPairs_middle {m : Stmt} (h : emitPairs c g cs = some m) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Sent c g (inp 0) n) inp n m := by
  simp only [emitPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨m, hm, r, hr, rfl⟩ := h
  have a : ∀ r one, (twoEmit m r one).assigned = [(.vec 2 .i64, 0), (.vec 2 .i64, 2), (.vec 2 .i1, 0), (.vec 2 .i64, 1),
    (.vec 2 .i64, 1), (.i64, 4), (.i64, 3)] := fun _ _ => rfl
  refine pairs_middle sent_stays hn small (by simp [a]) (by simp [a]) (fun i => by simp [a, first]; omega) fun s t I hh h2 ht hb => ?_
  exact twoEmit_exec hm hr I hh h2 ht hn small hb

/-! ## The map -/

/-- After `t` slots of the map: the new slot of each is behind its place in the input. -/
def Mapped (g : Term 32 .word) (b : ByteArray) (n t : Nat) (s : St) : Prop :=
  rg s 0 = b.size ∧ rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n ∧
    (Tagged b n → ∀ i, i < t → rd .i64 (s.bufs.get 0) (2 + i) = tag (g.den (num (rd .i64 b i))))

theorem mapped_stays : Stays (Mapped g b n) := fun _ _ _ hb h0 _ ⟨a, b, c⟩ => ⟨h0.trans a, by rw [hb]; exact b, by rw [hb]; exact c⟩

theorem oneMap_exec (I : Mapped g (inp 0) n t s) (h2 : rg s 2 = t * 8) (ht : t < n) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((oneMap g).exec inp s).ok = s.ok ∧ Mapped g (inp 0) n (t + 1) ((oneMap g).exec inp s) := by
  obtain ⟨u, eu, ub, uk, uv, u4, -⟩ := loadOne_exec (inp := inp) (g := g) (l := [.store .i64 0 (v64 2 + c64 16) (newSlot g)]) h2 (by omega)
  have z2 : (2 + t) * 8 + 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have ex : (oneMap g).exec inp s = u.put .i64 0 (2 + t) (narrow g (rd .i64 (inp 0) t)) := by
    rw [← u4]
    exact eu.trans (exec_store (i := 2 + t) ((EvN.add (show EvN u.vars (v64 2) (t * 8) from (uv 2 (by decide)).trans h2)
      (EvN.lit 16 (by decide)) (by omega)).to (show t * 8 + 16 = (2 + t) * 8 by omega)) z2)
  have rb : ∀ i, rd .i64 (((oneMap g).exec inp s).bufs.get 0) i =
      if i = 2 + t then narrow g (rd .i64 (inp 0) t) else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z2, ub]
  refine ⟨by rw [ex]; exact uk, by rw [ex]; exact (uv 0 (by decide)).trans I.1, by rw [rb, ite_eq_right (by omega)]; exact I.2.1,
    fun G i hi => ?_⟩
  rw [rb]
  by_cases e : i = t
  · subst e; rw [ite_eq_left rfl]; exact narrow_good (G i ht)
  · rw [ite_eq_right (by omega)]; exact I.2.2 G i (by omega)

theorem twoMap_exec {r : Pair} (hr : newSlots cs g = some r) (I : Mapped g (inp 0) n t s) (hh : Hoisted 2 .i64 cs s.vars)
    (h2 : rg s 2 = t * 8) (ht : t + 2 ≤ n) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((twoMap r).exec inp s).ok = s.ok ∧ Mapped g (inp 0) n (t + 2) ((twoMap r).exec inp s) := by
  obtain ⟨u, eu, ub, uk, uv, uh, u0, u2⟩ := loadTwo_exec (inp := inp) (l := [.vstore 2 .i64 0 (v64 2 + c64 16) r]) hh h2 (by omega)
  have er := newSlots_eval (f := fun i => rd .i64 (inp 0) (t + i)) uh u0 u2 hr
  have z2 : (2 + t + 2) * 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have ex : (twoMap r).exec inp s = put2 u 0 (2 + t) fun i => slotWord g (rd .i64 (inp 0) (t + i)) :=
    eu.trans (vstore2 (p := 2 + t) ((EvN.add (show EvN u.vars (v64 2) (t * 8) from (uv 2).trans h2)
      (EvN.lit 16 (by decide)) (by omega)).to (show t * 8 + 16 = (2 + t) * 8 by omega)) er z2)
  have rb : ∀ i, rd .i64 (((twoMap r).exec inp s).bufs.get 0) i = if i = 2 + t then slotWord g (rd .i64 (inp 0) t)
      else if i = 2 + t + 1 then slotWord g (rd .i64 (inp 0) (t + 1)) else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [ex, rd_put2 z2, ub]; rfl
  refine ⟨by rw [ex]; exact uk, by rw [ex]; exact (uv 0).trans I.1,
    by rw [rb, ite_eq_right (by omega), ite_eq_right (by omega)]; exact I.2.1, fun G i hi => ?_⟩
  rw [rb]
  by_cases e : i = t
  · subst e; rw [ite_eq_left rfl]; exact slotWord_good (G i (by omega))
  by_cases e : i = t + 1
  · subst e; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact slotWord_good (G _ (by omega))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact I.2.2 G i (by omega)

theorem mapPairs_middle {m : Stmt} (h : mapPairs g cs = some m) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Mapped g (inp 0) n) inp n m := by
  simp only [mapPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨r, hr, rfl⟩ := h
  have a : ∀ r, (twoMap r).assigned = [(.vec 2 .i64, 0), (.vec 2 .i64, 2)] := fun _ => rfl
  refine pairs_middle mapped_stays hn small (by simp [a]) (by simp [a]) (fun i => by simp [a, first]; omega) fun s t I hh h2 ht hb => ?_
  exact twoMap_exec hr I hh h2 ht hn small hb

/-! ## The contract -/

/-- What a loop leaves in its buffer. -/
def Leaves (c : Term 32 .cond) (g : Term 32 .word) (inp : Nat → ByteArray) (n : Nat) (u : St) : Prop :=
  rd .i64 (u.bufs.get 0) 1 = BitVec.ofNat 64 n ∧ (Tagged (inp 0) n →
    rd .i64 (u.bufs.get 0) 0 = BitVec.ofNat 64 (made c g (inp 0) n).length ∧
      ∀ i, i < (made c g (inp 0) n).length → rd .i64 (u.bufs.get 0) (2 + i) = (made c g (inp 0) n).getD i 0)

theorem emitLoops_exec {m : Stmt} (hm : Middle (Sent c g (inp 0) n) inp n m) (h0 : rg s 0 = (inp 0).size) (hn : n = (inp 0).size / 8)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : (inp 0).size < 2 ^ 60) (ok : s.ok = true) :
    ((emitLoops c g m).exec inp s).ok = true ∧ Leaves c g inp n ((emitLoops c g m).exec inp s) := by
  obtain ⟨h1, u, ⟨L, hL, I, hk⟩, -, rb⟩ := loops_exec (inp := inp) (size := .bin .udiv (v64 3 - c64 16) (c64 8)) sent_stays hm
    (fun s _ h3 hc => ⟨[], Nat.le_refl _, ⟨h3, fun i hi => absurd hi (Nat.not_lt_zero _), hc⟩, fun _ => rfl⟩)
    (fun s t I h2 ht hb => oneEmit_exec I h2 ht hn small hb) h0 hn hb small ok
  have v7 : EvN u.vars (.bin .udiv (v64 3 - c64 16) (c64 8)) L.length :=
    (evDiv (EvN.sub (show EvN u.vars (v64 3) _ from I.j) (EvN.lit 16 (by decide)) (by omega)) 8 (by decide)).to (by omega)
  refine ⟨h1, (rb 1).trans ((ite_eq_right (by decide)).trans I.cap), fun G => ?_⟩
  rw [← hk G]
  exact ⟨(rb 0).trans ((ite_eq_left rfl).trans (ofNat_eval v7)), fun i hi =>
    (rb _).trans ((ite_eq_right (by omega)).trans (I.slot i hi))⟩

theorem made_true (t : Nat) : made (.bool true) g b t = (List.range t).map fun i => tag (g.den (num (rd .i64 b i))) := by
  have : ((List.range t).map (rd .i64 b)).filter (fun w => (Term.bool true : Term 32 .cond).den (num w)) = (List.range t).map (rd .i64 b) :=
    List.filter_eq_self.2 fun _ _ => rfl
  rw [made, this, List.map_map]; rfl

theorem mapLoops_exec {m : Stmt} (hm : Middle (Mapped g (inp 0) n) inp n m) (h0 : rg s 0 = (inp 0).size) (hn : n = (inp 0).size / 8)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : (inp 0).size < 2 ^ 60) (ok : s.ok = true) :
    ((mapLoops g m).exec inp s).ok = true ∧ Leaves (.bool true) g inp n ((mapLoops g m).exec inp s) := by
  obtain ⟨h1, u, ⟨I0, Ic, I⟩, -, rb⟩ := loops_exec (inp := inp) (size := slotsEnd) mapped_stays hm
    (fun s h0 _ hc => ⟨h0, hc, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun s t I h2 ht hb => oneMap_exec I h2 ht hn small hb) h0 hn hb small ok
  have v7 : EvN u.vars slotsEnd n := by rw [hn]; exact evDiv (show EvN u.vars (v64 0) _ from I0) 8 (by decide)
  refine ⟨h1, (rb 1).trans ((ite_eq_right (by decide)).trans Ic), fun G => ?_⟩
  rw [made_true, List.length_map, List.length_range]
  refine ⟨(rb 0).trans ((ite_eq_left rfl).trans (ofNat_eval v7)), fun i hi =>
    (rb _).trans ((ite_eq_right (by omega)).trans ((I G i hi).trans ?_))⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

end Entry
