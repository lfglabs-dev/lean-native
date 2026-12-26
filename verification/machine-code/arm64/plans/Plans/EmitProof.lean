import Plans.Emit

/-!
# The kernels of `Emit.lean` write what they should, for all terms

`made c g b t` are the new slots for the first `t` slots of `b`. The loop for one slot computes on 32 bits and the blocks on lanes of 64, and
they agree only on slots that Lean writes: `Tagged`. A run stays in bounds for any bytes, and leaves `made c g b n` if they are
`Tagged`: that is `emitTask`. `emit_fits` gives what `call_correct` needs, for every plan of `emitPlan`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

variable {inp : Nat → ByteArray} {s : St} {b : ByteArray} {n t : Nat} {c : Term 32 .cond} {g : Term 32 .word} {cs : List Nat}

theorem exec_cons (a : Stmt) (l : List Stmt) : (block (a :: l)).exec inp s = (block l).exec inp (a.exec inp s) := by cases l <;> rfl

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

/-- What the loop for one slot writes for the slot `w`. -/
def narrow (g : Term 32 .word) (w : BitVec 64) : BitVec 64 := if g = .x then w else tag (g.den (num w))

theorem good_shift {w : BitVec 64} (h : w = tag (num w)) : w >>> 1 = (num w).setWidth 64 :=
  (congrArg (fun v : BitVec 64 => v >>> 1) h).trans (tag_shift _)

theorem narrow_good {w : BitVec 64} (h : w = tag (num w)) : narrow g w = tag (g.den (num w)) := by
  unfold narrow; split
  · next e => rw [e]; exact h
  · rfl

theorem newSlot_eval {env : Env} {w : BitVec 64} (h4 : env.get (.i64, 4) = w) (h0 : env.get (.int .i32, 0) = num w) :
    (newSlot g).eval env = narrow g w := by
  unfold newSlot narrow
  split
  · exact h4
  · show ((g.exp (w := .i32) (.var 0)).eval env).setWidth 64 + ((g.exp (w := .i32) (.var 0)).eval env).setWidth 64 + 1#64 = _
    rw [Term.exp_eval, show (Exp.var 0 : Exp .i32).eval env = num w from h0]; rfl

theorem slot_tag {w : BitVec 64} (h : w = tag (num w)) : IsSlot w :=
  ⟨(num w).toNat, (num w).isLt, BitVec.eq_of_toNat_eq (by
    have := (num w).isLt
    have e := congrArg BitVec.toNat h
    rw [tag_toNat] at e
    rw [BitVec.toNat_ofNat]; omega)⟩

theorem Cut.keeps_right {k : Cut} (h : k.fitsKeep c = true) {w : BitVec 64} (hw : w = tag (num w)) : k.keeps w = c.den (num w) := by
  have h : k.keep.after (joinedSteps k.all) = c.lane.onSlot := of_decide_eq_true h
  rw [Cut.keeps, chain_eq, ← Term.after_den, h, Term.onSlot_den (slot_tag hw), good_shift hw, lane_cond]

theorem Cut.word_right {k : Cut} (h : k.fitsWord g = true) {w : BitVec 64} (hw : w = tag (num w)) : k.word w = tag (g.den (num w)) := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
  have e : k.word w = g.lane.toSlot.den w := by
    rw [← h, Cut.word]
    split
    · rfl
    · rw [chain_eq, ← Term.after_den]
  rw [e, Term.toSlot_den (slot_tag hw), good_shift hw, lane_word]; rfl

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
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact set_bufs _ _ _
  change rg ((Loops.set 5 (slotsEnd * c64 8)).exec inp s) 5 = _ at a2
  change ∀ j, j ≠ 5 → rg ((Loops.set 5 (slotsEnd * c64 8)).exec inp s) j = _ at a2'
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h0
  have v3 : EvN s2.vars slotsEnd n := by rw [hn]; exact evDiv (show EvN s2.vars (v64 0) z from h2) 8 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c64 8) slotsEnd).exec inp s2 = putWord s2 .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [← ofNat_eval v3]; exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = putWord s2 .i64 0 1 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 8 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 n := by rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c64 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c64 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact set_bufs _ _ _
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
  have r7 : (Stmt.store .i64 0 (c64 0) size).exec inp s6 = putWord s6 .i64 0 0 (size.eval s6.vars) :=
    exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (slotLoops m one size).exec inp s = putWord s6 .i64 0 0 (size.eval s6.vars) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  exact ⟨by rw [ex]; exact o6, s6, I6, b6, fun i => by rw [ex, put_rd (by decide) _ _ z7]⟩

/-! ## The blocks of two slots -/

theorem Hoisted.keep {env env' : Env} (h : Hoisted 2 .i64 cs env)
    (k : ∀ i, env'.get (.vec 2 .i64, first + i) = env.get (.vec 2 .i64, first + i)) : Hoisted 2 .i64 cs env' :=
  fun i v hv => (k i).trans (h i v hv)

theorem hoist_assigned : ∀ (vs : List Nat) (i j : Nat), (Ty.i64, j) ∉ (hoist 2 .i64 i vs).assigned
  | [], _, _ => by simp [hoist, Stmt.assigned]
  | _ :: vs, i, j => by simp [hoist, Stmt.assigned, hoist_assigned vs (i + 1) j]

/-- What a block may change. -/
def InBlock (v : Var) : Prop := v = vec 0 ∨ v = vec 1 ∨ v = vec 2 ∨ v = (.vec 2 .i1, 0) ∨ v = (.i64, 3) ∨ v = (.i64, 4)

theorem InBlock.not_const (i : Nat) : ¬ InBlock (.vec 2 .i64, first + i) := by simp [InBlock, first]; omega

theorem inRow_assigned {f : Nat → Stmt} (hf : ∀ j, ∀ v ∈ (f j).assigned, InBlock v) : ∀ n, ∀ v ∈ (inRow f n).assigned, InBlock v
  | 0, _, h => absurd h (by simp [inRow, Stmt.assigned])
  | n + 1, v, h => by
    rw [inRow, Stmt.assigned, List.mem_append] at h
    exact h.elim (inRow_assigned hf n v) (hf n v)

/-- After the constants `pre` holds `Q`, which does not speak of what a round changes. -/
structure Ready (pre : Stmt) (Q : Env → Prop) : Prop where
  run : ∀ inp s, (pre.exec inp s).ok = s.ok ∧ (pre.exec inp s).bufs = s.bufs ∧ rg (pre.exec inp s) 0 = rg s 0 ∧ rg (pre.exec inp s) 3 = rg s 3 ∧
    Q (pre.exec inp s).vars
  free : (.i64, 5) ∉ pre.assigned
  keep : ∀ {env env' : Env}, Q env → (∀ v, ¬ InBlock v → v ≠ (.i64, 1) → v ≠ (.i64, 2) → env'.get v = env.get v) → Q env'

theorem hoist_ready (cs : List Nat) : Ready (hoist 2 .i64 first cs) (Hoisted 2 .i64 cs) where
  run inp s := by
    obtain ⟨a1, a2, a3, a4⟩ := hoist_exec (inp := inp) (n := 2) (w := .i64) cs first s
    exact ⟨a1, a2, congrArg BitVec.toNat (a3 _ fun _ e => by cases (Prod.mk.inj e).1),
      congrArg BitVec.toNat (a3 _ fun _ e => by cases (Prod.mk.inj e).1), a4⟩
  free := hoist_assigned _ _ _
  keep h k := h.keep fun i => k _ (InBlock.not_const i) (by simp) (by simp)

theorem holdAll_ready (cs : List Nat) : Ready (holdAll 0 cs) (Held cs) where
  run inp s := by
    obtain ⟨a1, a2, a3, a4⟩ := holdAll_exec (inp := inp) cs 0 s
    refine ⟨a1, a2, congrArg BitVec.toNat (a3 _ fun _ e => ?_), congrArg BitVec.toNat (a3 _ fun _ e => ?_), fun i v h => ?_⟩
    · have := (Prod.mk.inj e).2; unfold held at this; omega
    · have := (Prod.mk.inj e).2; unfold held at this; omega
    · have := a4 i v h; rwa [Nat.zero_add] at this
  free := holdAll_assigned (by decide) _ _
  keep h k := fun i v hv => (k _ (by simp [InBlock, held]; omega) (by simp [held]; omega) (by simp [held]; omega)).trans (h i v hv)

variable {pre : Stmt} {Q : Env → Prop}

theorem inRow_exec {P : Nat → St → Prop} {f : Nat → Stmt} {o : Nat} (hq : Ready pre Q) (hf : ∀ j, ∀ v ∈ (f j).assigned, InBlock v)
    (hh : Q s.vars) (h2 : rg s 2 = o * 8) (hb : (s.bufs.get 0).size = 16 + 8 * n) (h : P o s)
    (step : ∀ s j, P (o + 2 * j) s → Q s.vars → rg s 2 = o * 8 → o + 2 * j + 2 ≤ n → (s.bufs.get 0).size = 16 + 8 * n →
      ((f j).exec inp s).ok = s.ok ∧ P (o + 2 * j + 2) ((f j).exec inp s)) :
    ∀ m, o + 2 * m ≤ n → ((inRow f m).exec inp s).ok = s.ok ∧ P (o + 2 * m) ((inRow f m).exec inp s)
  | 0, _ => ⟨rfl, h⟩
  | m + 1, hm => by
    obtain ⟨h1, h3⟩ := inRow_exec hq hf hh h2 hb h step m (by omega)
    have keep : ∀ v, ¬ InBlock v → ((inRow f m).exec inp s).vars.get v = s.vars.get v := fun v hv =>
      exec_vars inp _ (fun e => hv (inRow_assigned hf m v e)) s
    obtain ⟨k1, k3⟩ := step _ m h3 (hq.keep hh fun v h _ _ => keep v h)
      ((congrArg BitVec.toNat (keep (.i64, 2) (by simp [InBlock]))).trans h2) (by omega) ((exec_size inp _ s 0).trans hb)
    exact ⟨k1.trans h1, k3⟩

theorem rounds_middle {P : Nat → St → Prop} {f : Nat → Stmt} {e : Nat} (ready : Ready pre Q) (he : e ≤ 3) (stay : Stays P) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hf : ∀ j, ∀ v ∈ (f j).assigned, InBlock v)
    (step : ∀ s o j, P (o + 2 * j) s → Q s.vars → rg s 2 = o * 8 → o + 2 * j + 2 ≤ n → (s.bufs.get 0).size = 16 + 8 * n →
      ((f j).exec inp s).ok = s.ok ∧ P (o + 2 * j + 2) ((f j).exec inp s)) : Middle P inp n (rounds pre (2 ^ e) f) := by
  have ha := inRow_assigned hf (2 ^ e)
  have h1 : (.i64, 1) ∉ (inRow f (2 ^ e)).assigned := fun h => absurd (ha _ h) (by simp [InBlock])
  have h5 : (.i64, 5) ∉ (inRow f (2 ^ e)).assigned := fun h => absurd (ha _ h) (by simp [InBlock])
  have hc : ∀ v, ¬ InBlock v → v ∉ (inRow f (2 ^ e)).assigned := fun v hv h => hv (ha _ h)
  refine ⟨?_, fun s h0 hb ok I => ?_⟩
  · simp [rounds, block, Loops.set, Stmt.assigned, ready.free, h5]
  obtain ⟨z, hz⟩ : ∃ z, z = (inp 0).size := ⟨_, rfl⟩
  rw [← hz] at h0 hn small
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ e := ⟨_, rfl⟩
  have same : inRow f (2 ^ e) = inRow f q := by rw [hq]
  unfold rounds
  rw [same] at h1 h5 hc
  rw [← hq]
  have hq : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 := by
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> simp [hq]
  have hq0 : 0 < 16 * q ∧ 16 * q ≤ 128 := by omega
  have row := fun s o (I : P o s) hh h2 ho hb => inRow_exec (P := P) (inp := inp) (n := n) (o := o) ready hf hh h2 hb I (fun s j => step s o j) q ho
  clear same
  generalize inRow f q = two at *
  have dq := Nat.div_mul_le_self z (16 * q)
  obtain ⟨a1, a2, r0, r3, a4⟩ := ready.run inp s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = pre.exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 r0 r3 a4
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / (16 * q) * (16 * q)) (e := .bin .udiv (v64 0) (c64 (16 * q)) * c64 (16 * q))
    (EvN.mul (evDiv (show EvN s1.vars (v64 0) z from r0.trans h0) (16 * q) (by omega)) (EvN.lit (16 * q) (by omega)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .udiv (v64 0) (c64 (16 * q)) * c64 (16 * q))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact set_bufs _ _ _
  have H2 : Q s2.vars := ready.keep a4 fun v _ h _ => by rw [e2]; exact setVar_ne _ _ h
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, a2, hb]
  have I2 : P (0 * (2 * q)) s2 := by
    rw [Nat.zero_mul]
    exact stay 0 s s2 (x2.1.trans a2) ((b2 0 (by decide)).trans r0) ((b2 3 (by decide)).trans r3) I
  have ends : ∀ k, k < z / (16 * q) → k * (2 * q) + 2 * q ≤ n := fun k hk => by
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := v64 1) (step := c64 (16 * q)) (body := two) (s := s2)
    (fun k t => P (k * (2 * q)) t ∧ Q t.vars) (EvN.lit 0 (by decide)) (show EvN s2.vars (v64 1) _ from b1)
    (EvN.lit (16 * q) (by omega)) (by omega) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨stay.set _ (by decide) (by decide) I.1, ready.keep I.2 fun v _ _ h => setVar_ne _ _ h⟩) ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      have hk : k < z / (16 * q) := by
        rcases hq with rfl | rfl | rfl | rfl <;> omega
      obtain ⟨y1, y2⟩ := row t (k * (2 * q)) I.1 I.2 (h2.trans (by rcases hq with rfl | rfl | rfl | rfl <;> omega)) (ends k hk) ((ar.size 0).trans B2)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, ready.keep I.2 fun v h _ _ => exec_vars inp _ (hc v h) t⟩)
  have count := trip_mul 0 (z / (16 * q)) (d := 16 * q) (by omega)
  rw [Nat.zero_add] at count
  rw [count] at J3
  have ex : (block [pre, Loops.set 1 (.bin .udiv (v64 0) (c64 (16 * q)) * c64 (16 * q)),
      .for_ 2 (c64 0) (v64 1) (c64 (16 * q)) two]).exec inp s = (Stmt.for_ 2 (c64 0) (v64 1) (c64 (16 * q)) two).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / (16 * q) * (2 * q), by rcases hq with rfl | rfl | rfl | rfl <;> omega, o3, J3, Eq.trans ?_ (b1.trans ?_)⟩
  · exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, h1]) s2)
  · rcases hq with rfl | rfl | rfl | rfl <;> omega

/-! ## The start of a block -/

theorem behind_eval {k m : Nat} (h2 : rg s 2 = m * 8) (h : m * 8 + 8 * k < 2 ^ 64) : EvN s.vars (behind (8 * k)) ((m + k) * 8) := by
  unfold behind
  split
  · exact (show EvN s.vars (v64 2) (m * 8) from h2).to (by omega)
  · exact (EvN.add (show EvN s.vars (v64 2) (m * 8) from h2) (EvN.lit (8 * k) (by omega)) h).to (by omega)

theorem stepOn_frame {x : Nat} : ∀ {ps : List (Term 64 .word)} {a : Stmt}, stepOn cs x ps = some a →
    (∀ v ∈ a.assigned, v = vec x) ∧ ∀ s, (a.exec inp s).bufs = s.bufs ∧ (a.exec inp s).ok = s.ok
  | [], a, h => by cases h; exact ⟨fun _ h => absurd h (by simp [Stmt.assigned]), fun _ => ⟨rfl, rfl⟩⟩
  | p :: ps, a, h => by
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := stepOn_frame ha
    refine ⟨fun v hv => ?_, fun s => h2 _⟩
    simp only [Stmt.assigned, List.singleton_append, List.mem_cons] at hv
    exact hv.elim id (h1 v)

theorem Cut.prepare_frame {k : Cut} {a : Stmt} (h : k.prepare = some a) :
    (∀ v ∈ a.assigned, v = vec 0 ∨ v = vec 2) ∧ ∀ s, (a.exec inp s).bufs = s.bufs ∧ (a.exec inp s).ok = s.ok := by
  unfold Cut.prepare at h
  split at h
  · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := stepOn_frame (inp := inp) ha
    refine ⟨fun v hv => ?_, fun s => h2 _⟩
    simp only [Stmt.assigned, List.singleton_append, List.mem_cons] at hv
    exact .inr (hv.elim id (h1 v))
  · obtain ⟨h1, h2⟩ := stepOn_frame (inp := inp) h
    exact ⟨fun v hv => .inl (h1 v hv), h2⟩

/-- After the load and the steps: what the mask and the new slots are made of, and nothing else is new. -/
theorem blockStart_exec {k : Cut} {a : Stmt} {l : List Stmt} (ha : k.prepare = some a) (hh : Hoisted 2 .i64 k.cs s.vars) {o j : Nat}
    (h2 : rg s 2 = o * 8) (ht : (o + 2 * j + 2) * 8 ≤ (inp 0).size) (small : (inp 0).size < 2 ^ 60) :
    ∃ u, (block (.vload 2 .i64 0 (.inp 0) (behind (16 * j)) :: a :: l)).exec inp s = (block l).exec inp u ∧ u.bufs = s.bufs ∧ u.ok = s.ok ∧
      (∀ i, rg u i = rg s i) ∧ Hoisted 2 .i64 k.cs u.vars ∧
      u.vars.get (vec k.last) = L2 (fun i => chain k.all (rd .i64 (inp 0) (o + 2 * j + i))) ∧
      ∀ {r : Pair}, k.value.vexp 2 k.cs (w := .i64) (.var 0) = some r → ∀ {t : St}, (∀ x, t.vars.get (vec x) = u.vars.get (vec x)) →
        r.eval t.vars = L2 fun i => k.word (rd .i64 (inp 0) (o + 2 * j + i)) := by
  obtain ⟨f, ef⟩ : ∃ f : Nat → BitVec 64, f = fun i => rd .i64 (inp 0) (o + 2 * j + i) := ⟨_, rfl⟩
  have r1 : (Stmt.vload 2 .i64 0 (.inp 0) (behind (16 * j))).exec inp s = s.setVar (vec 0) (L2 f) := by
    rw [ef, show 16 * j = 8 * (2 * j) by omega]
    exact vload2 (src := .inp 0) (p := o + 2 * j) (behind_eval h2 (by omega)) ht
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (vec 0) (L2 f) := ⟨_, rfl⟩
  have v1 : s1.vars.get (vec 0) = L2 f := by rw [e1]; exact setVar_same _ _ _
  have H1 : Hoisted 2 .i64 k.cs s1.vars := hh.keep fun i => by
    rw [e1]; exact setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; simp [first] at this
  obtain ⟨fr1, fr2⟩ := Cut.prepare_frame (inp := inp) ha
  have keep : ∀ v, v ≠ vec 0 → v ≠ vec 2 → (a.exec inp s1).vars.get v = s1.vars.get v := fun v n0 n2 =>
    exec_vars inp _ (fun h => (fr1 v h).elim n0 n2) s1
  have H : Hoisted 2 .i64 k.cs (a.exec inp s1).vars := H1.keep fun i => keep _ (by simp [first]) (by simp [first]; omega)
  have vals : (∀ x, x = k.last → (a.exec inp s1).vars.get (vec x) = L2 (fun i => chain k.all (f i))) ∧
      (a.exec inp s1).vars.get (vec 0) = L2 fun i => if k.apart.isSome then f i else chain k.steps (f i) := by
    have hx : ∀ x, x < 4 → ∀ j, j < k.cs.length → x ≠ first + j := fun x hx j _ => by unfold first; omega
    unfold Cut.prepare at ha
    unfold Cut.last Cut.all
    split at ha
    · next p hp =>
      obtain ⟨r, hr, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.1 ha
      have e : r.eval s1.vars = Vector.ofFn fun l : Fin 2 => p.den (f l) := p.vexp_eval H1 (e := .var 0) v1 hr
      obtain ⟨h1, h3⟩ := stepOn_exec (inp := inp) (hx 2 (by decide)) (s := (Stmt.vset 2 .i64 2 r).exec inp s1) (f := fun l => p.den (f l)) ha'
        (H1.only (w := (· = vec 2)) (.set _ _ rfl) fun j hj => (vec_ne (hx 2 (by decide) j hj)).symm) ((get_setVar _ _ _).trans e)
      simp only [hp, Option.isSome_some, ite_true]
      exact ⟨fun x hx => by subst hx; exact h3, (h1.same _ (vec_ne (by decide))).trans ((setVar_ne _ _ (vec_ne (by decide))).trans v1)⟩
    · next hp =>
      obtain ⟨h1, h3⟩ := stepOn_exec (inp := inp) (hx 0 (by decide)) ha H1 v1
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact ⟨fun x hx => by subst hx; exact h3, h3⟩
  refine ⟨a.exec inp s1, ?_, ?_, ?_, fun i => ?_, H, ?_, fun {r} hr {t} ht => ?_⟩
  · rw [exec_cons, exec_cons, r1, ← e1]
  · rw [(fr2 s1).1, e1]; rfl
  · rw [(fr2 s1).2, e1]; rfl
  · exact congrArg BitVec.toNat ((keep _ (by simp) (by simp)).trans (by rw [e1]; exact setVar_ne _ _ (by simp)))
  · rw [vals.1 _ rfl, ef]
  · have := Term.vexp_eval (H.keep (env' := t.vars) fun i => ht _) (e := (.var 0 : Pair)) (f := fun i : Fin 2 => if k.apart.isSome then f i else chain k.steps (f i))
      ((ht 0).trans vals.2) _ hr
    rw [this]
    refine L2_congr (f := fun i => k.value.den (if k.apart.isSome then f i else chain k.steps (f i))) fun i _ => ?_
    rw [ef]; unfold Cut.word; split <;> rfl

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
      u.vars.get (.int .i32, 0) = num (rd .i64 (inp 0) t) := by
  obtain ⟨w, ew⟩ : ∃ w, w = rd .i64 (inp 0) t := ⟨_, rfl⟩
  have r1 : (Stmt.load .i64 4 (.inp 0) (v64 2)).exec inp s = s.setVar (.i64, 4) w := by
    rw [ew]; exact exec_load (i := t) (show EvN s.vars (v64 2) (t * 8) from h2) ht
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.i64, 4) w := ⟨_, rfl⟩
  have w1 : s1.vars.get (.i64, 4) = w := by rw [e1]; exact setVar_same _ _ _
  have r2 : slotNum.exec inp s1 = s1.setVar (.int .i32, 0) (num w) := by
    refine congrArg (s1.setVar (.int .i32, 0)) ?_
    show ((s1.vars.get (.i64, 4) : BitVec 64) >>> (1#64)).setWidth 32 = _
    rw [w1]; rfl
  have x2 : (s1.setVar (.int .i32, 0) (num w)).vars.get (.int .i32, 0) = num w := setVar_same _ _ _
  refine ⟨s1.setVar (.int .i32, 0) (num w), by rw [exec_cons, exec_cons, r1, ← e1, r2], by rw [e1]; rfl, by rw [e1]; rfl, fun j hj => ?_, ?_, ?_⟩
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
  have r3 : (Stmt.store .i64 0 (v64 3) (newSlot g)).exec inp u = putWord u .i64 0 (2 + L.length) (narrow g w) := by
    rw [← u4]
    exact exec_store (i := 2 + L.length) (show EvN u.vars (v64 3) ((2 + L.length) * 8) from j2.trans (by omega)) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = putWord u .i64 0 (2 + L.length) (narrow g w) := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (s3.bufs.get 0) i = if i = 2 + L.length then narrow g w else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [e3, put_rd (by decide) _ _ z2, ub]
  have v3 : s3.vars = u.vars := by rw [e3]; rfl
  have ex : (oneEmit c g).exec inp s = (next (.conv false .i64 (c.exp (w := .i32) (.var 0)))).exec inp s3 := by
    rw [e3, ← r3]; exact eu.trans ((exec_cons _ _).trans (rfl))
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

theorem keptBlock_exec {k : Cut} {a : Stmt} {m : Mask} {r : Pair} (hc : k.fitsKeep c = true) (hg : k.fitsWord g = true) (ha : k.prepare = some a)
    (hm : k.keep.vexp 2 k.cs (w := .i64) (.var k.last) = some m) (hr : k.value.vexp 2 k.cs (w := .i64) (.var 0) = some r) {o j : Nat}
    (I : Sent c g (inp 0) n (o + 2 * j) s) (hh : Hoisted 2 .i64 k.cs s.vars) (h2 : rg s 2 = o * 8) (ht : o + 2 * j + 2 ≤ n)
    (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((keptBlock a m r (constant 2 .i64 k.cs 8) j).exec inp s).ok = s.ok ∧
      Sent c g (inp 0) n (o + 2 * j + 2) ((keptBlock a m r (constant 2 .i64 k.cs 8) j).exec inp s) := by
  obtain ⟨L, hL, I, hk⟩ := I
  obtain ⟨u, eu, ub, uk, uv, uh, u0, ur⟩ := blockStart_exec (inp := inp) (j := j) (l := [
    .vset 2 .i1 0 m, .vstore 2 .i64 0 (v64 3) (.compress (.var 0) r), .vset 2 .i64 1 (.compress (.var 0) (constant 2 .i64 k.cs 8)),
    .lane 2 .i64 4 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))) 0, Loops.set 3 (v64 3 + v64 4)]) ha hh h2 (by omega) small
  obtain ⟨t, et⟩ : ∃ t, t = o + 2 * j := ⟨_, rfl⟩
  rw [← et] at u0 ur ht hL hk ⊢
  have hw : Tagged (inp 0) n → ∀ i, i < 2 → rd .i64 (inp 0) (t + i) = tag (num (rd .i64 (inp 0) (t + i))) := fun G i hi => G _ (by omega)
  have ma := made_add (c := c) (g := g) (b := inp 0) t 2
  obtain ⟨f, ef⟩ : ∃ f : Nat → BitVec 64, f = fun i => rd .i64 (inp 0) (t + i) := ⟨_, rfl⟩
  have ef' : ∀ i, rd .i64 (inp 0) (t + i) = f i := fun i => by rw [ef]
  simp only [ef'] at u0 ur hw ma
  obtain ⟨p, ep⟩ : ∃ p : Nat → Bool, p = fun i => k.keeps (f i) := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h : Nat → BitVec 64, h = fun i => k.word (f i) := ⟨_, rfl⟩
  have em : m.eval u.vars = B2 p := by
    rw [ep]; exact Term.vexp_eval uh (e := (.var k.last : Pair)) (f := fun i : Fin 2 => chain k.all (f i)) u0 _ hm
  have eB : Tagged (inp 0) n → block2 p h = ((List.range 2).filter fun i => c.den (num (f i))).map fun i => tag (g.den (num (f i))) := by
    intro G
    have a : ∀ i, i < 2 → p i = c.den (num (f i)) := fun i hi => by rw [ep]; exact Cut.keeps_right hc (hw G i hi)
    have b : ∀ i, i < 2 → h i = tag (g.den (num (f i))) := fun i hi => by rw [eh]; exact Cut.word_right hg (hw G i hi)
    unfold block2
    rw [List.filter_congr fun i hi => a i (List.mem_range.1 hi)]
    exact List.map_congr_left fun i hi => b i (List.mem_range.1 (List.mem_filter.1 hi).1)
  -- the mask
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = u.setVar (.vec 2 .i1, 0) (B2 p) := ⟨_, rfl⟩
  have r2 : (Stmt.vset 2 .i1 0 m).exec inp u = s2 := by rw [e2]; exact congrArg (u.setVar _) em
  have m2 : (VExp.var 0 : VExp 2 .i1).eval s2.vars = B2 p := by rw [e2]; exact setVar_same _ _ _
  have er2 : r.eval s2.vars = L2 h := by
    rw [eh]; exact ur hr fun x => by rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
  have eo2 : (constant 2 .i64 k.cs 8).eval s2.vars = L2 fun _ => 8#64 :=
    constant_eval (uh.keep fun i => by rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1) 8
  have j2 : rg s2 3 = (2 + L.length) * 8 := by
    rw [e2]; exact (congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans (((uv 3).trans I.j).trans (by omega))
  have b2 : s2.bufs = s.bufs := by rw [e2]; exact ub
  have z2 : (2 + L.length + 2) * 8 ≤ (s2.bufs.get 0).size := by rw [b2]; omega
  -- the kept slots
  have r3 := vstore2 (inp := inp) (p := 2 + L.length) (show EvN s2.vars (v64 3) ((2 + L.length) * 8) from j2) (compress2 m2 er2) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = put2 s2 0 (2 + L.length) fun i => (block2 p h).getD i 0 := ⟨_, rfl⟩
  rw [← e3] at r3
  have w3 : s3.vars = s2.vars := by rw [e3]; rfl
  -- their number
  have hB := block2_le p h
  obtain ⟨q, eq⟩ : ∃ q, q = (block2 p h).length := ⟨_, rfl⟩
  obtain ⟨o8, eo'⟩ : ∃ o8 : Nat → Nat, o8 = fun i => if i < q then 8 else 0 := ⟨_, rfl⟩
  have ones : ∀ i, (block2 p fun _ => 8#64).getD i 0 = BitVec.ofNat 64 (o8 i) := by
    intro i
    have a : block2 p (fun _ => 8#64) = List.replicate q 8#64 := by
      rw [eq, block2, block2, List.length_map]; exact List.map_const' ..
    rw [a, List.getD_eq_getElem?_getD, List.getElem?_replicate, eo']
    show Option.getD (if i < q then _ else _) _ = BitVec.ofNat 64 (if i < q then 8 else 0)
    split <;> rfl
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (o8 i)) := ⟨_, rfl⟩
  have r4 : (Stmt.vset 2 .i64 1 (.compress (.var 0) (constant 2 .i64 k.cs 8))).exec inp s3 = s4 := by
    rw [e4]
    exact congrArg (s3.setVar _) ((compress2 (by rw [w3]; exact m2) (by rw [w3]; exact eo2)).trans (L2_congr fun i _ => ones i))
  have v4 : (VExp.var 1 : Pair).eval s4.vars = L2 fun i => BitVec.ofNat 64 (o8 i) := by rw [e4]; exact setVar_same _ _ _
  have v5 : (VExp.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))).eval s4.vars =
      L2 fun i => BitVec.ofNat 64 (o8 i + o8 (maskAt [1, 0] 2 i)) := by
    refine (bin2 .add v4 (shuffle2 v4 (by decide))).trans (L2_congr fun i _ => ?_)
    show BitVec.ofNat 64 (o8 i) + BitVec.ofNat 64 (o8 (maskAt [1, 0] 2 i)) = _
    rw [BitVec.ofNat_add]
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.lane 2 .i64 4 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))) 0).exec inp s4 := ⟨_, rfl⟩
  have o6 : s6.ok = s.ok := by rw [e6, e4]; show s3.ok = _; rw [e3, e2]; exact uk
  have b6 : s6.bufs = s3.bufs := by rw [e6, e4]; rfl
  have j6 : rg s6 3 = 16 + 8 * L.length := by
    rw [e6, e4]
    refine (congrArg BitVec.toNat ((setVar_ne _ _ (by decide)).trans (setVar_ne _ _ (by decide)))).trans ?_
    rw [w3]; exact j2.trans (by omega)
  have v6 : EvN s6.vars (v64 4) ((block2 p h).length * 8) := by
    rw [e6]
    refine (congrArg BitVec.toNat (setVar_same _ _ _)).trans ?_
    rw [v5, ← eq]
    show (BitVec.ofNat 64 (o8 0 + o8 1)).toNat = q * 8
    rw [eo']
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with e | e | e <;> subst e <;> rfl
  have ex : (keptBlock a m r (constant 2 .i64 k.cs 8) j).exec inp s = (Loops.set 3 (v64 3 + v64 4)).exec inp s6 := by
    refine eu.trans ?_
    rw [exec_cons, r2, exec_cons, r3, exec_cons, r4, exec_cons, ← e6]
    exact rfl
  have hj := (set_ok (inp := inp) (s := s6) (i := 3) (EvN.add (show EvN s6.vars (v64 3) _ from j6) v6 (by omega))).1
  have rb : ∀ i, rd .i64 (((keptBlock a m r (constant 2 .i64 k.cs 8) j).exec inp s).bufs.get 0) i = if i = 2 + L.length then (block2 p h).getD 0 0
      else if i = 2 + L.length + 1 then (block2 p h).getD 1 0 else rd .i64 (s.bufs.get 0) i := by
    intro i
    rw [ex, show ((Loops.set 3 (v64 3 + v64 4)).exec inp s6).bufs = s6.bufs from rfl, b6, e3, rd_put2 z2, b2]
  refine ⟨by rw [ex]; exact o6, L ++ block2 p h, by rw [List.length_append]; omega,
    I.more (by rw [ex]; exact hj) (fun i hi => (rb i).trans (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])) fun i hi => ?_,
    fun G => by rw [ma, hk G, eB G]⟩
  refine (rb _).trans ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact ite_eq_left rfl
  · rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem emitRounds_middle {k : Cut} {m : Stmt} (h : emitRounds c g k = some m) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Sent c g (inp 0) n) inp n m := by
  unfold emitRounds at h
  split at h
  case isFalse => cases h
  rename_i fits
  obtain ⟨hc, hg⟩ := Bool.and_eq_true_iff.1 fits
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, m, hm, r, hr, rfl⟩ := h
  refine rounds_middle (hoist_ready _) (of_decide_eq_true (Bool.and_eq_true_iff.1 hg).1) sent_stays hn small (fun j v hv => ?_) fun s o j I hh h2 ht hb =>
    keptBlock_exec hc hg ha hm hr I hh h2 ht hn small hb
  simp only [keptBlock, block, Loops.set, Stmt.assigned, List.singleton_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  have := (Cut.prepare_frame (inp := inp) ha).1 v
  unfold InBlock; grind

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
  have ex : (oneMap g).exec inp s = putWord u .i64 0 (2 + t) (narrow g (rd .i64 (inp 0) t)) := by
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

theorem mapBlock_exec {k : Cut} {a : Stmt} {r : Pair} (hg : k.fitsWord g = true) (ha : k.prepare = some a)
    (hr : k.value.vexp 2 k.cs (w := .i64) (.var 0) = some r) {o j : Nat} (I : Mapped g (inp 0) n (o + 2 * j) s)
    (hh : Hoisted 2 .i64 k.cs s.vars) (h2 : rg s 2 = o * 8) (ht : o + 2 * j + 2 ≤ n) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((mapBlock a r j).exec inp s).ok = s.ok ∧ Mapped g (inp 0) n (o + 2 * j + 2) ((mapBlock a r j).exec inp s) := by
  obtain ⟨u, eu, ub, uk, uv, uh, u0, ur⟩ := blockStart_exec (inp := inp) (j := j) (l := [.vstore 2 .i64 0 (behind (16 * j + 16)) r]) ha hh h2 (by omega) small
  have er := ur hr (t := u) fun _ => rfl
  have st := behind_eval (s := u) (k := 2 * j + 2) ((uv 2).trans h2) (by omega)
  rw [show 8 * (2 * j + 2) = 16 * j + 16 by omega, show o + (2 * j + 2) = 2 + (o + 2 * j) by omega] at st
  obtain ⟨t, et⟩ : ∃ t, t = o + 2 * j := ⟨_, rfl⟩
  rw [← et] at er st I ht ⊢
  have z2 : (2 + t + 2) * 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have ex : (mapBlock a r j).exec inp s = put2 u 0 (2 + t) fun i => k.word (rd .i64 (inp 0) (t + i)) := eu.trans (vstore2 (p := 2 + t) st er z2)
  have rb : ∀ i, rd .i64 (((mapBlock a r j).exec inp s).bufs.get 0) i = if i = 2 + t then k.word (rd .i64 (inp 0) t)
      else if i = 2 + t + 1 then k.word (rd .i64 (inp 0) (t + 1)) else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [ex, rd_put2 z2, ub]; rfl
  refine ⟨by rw [ex]; exact uk, by rw [ex]; exact (uv 0).trans I.1,
    by rw [rb, ite_eq_right (by omega), ite_eq_right (by omega)]; exact I.2.1, fun G i hi => ?_⟩
  rw [rb]
  by_cases e : i = t
  · subst e; rw [ite_eq_left rfl]; exact Cut.word_right hg (G i (by omega))
  by_cases e : i = t + 1
  · subst e; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact Cut.word_right hg (G _ (by omega))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact I.2.2 G i (by omega)

theorem mapRounds_middle {k : Cut} {m : Stmt} (h : mapRounds g k = some m) (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Mapped g (inp 0) n) inp n m := by
  unfold mapRounds at h
  split at h
  case isFalse => cases h
  rename_i hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, r, hr, rfl⟩ := h
  refine rounds_middle (hoist_ready _) (of_decide_eq_true (Bool.and_eq_true_iff.1 hg).1) mapped_stays hn small (fun j v hv => ?_) fun s o j I hh h2 ht hb =>
    mapBlock_exec hg ha hr I hh h2 ht hn small hb
  simp only [mapBlock, block, Stmt.assigned, List.singleton_append, List.mem_cons, List.append_nil] at hv
  have := (Cut.prepare_frame (inp := inp) ha).1 v
  unfold InBlock; grind

/-! ## One word after the other -/

theorem small_num (y : BitVec 32) : (y.setWidth 64).toNat < 2 ^ 32 := by
  have := y.isLt; rw [BitVec.toNat_setWidth]; omega

theorem slotCond_right (c : Term 32 .cond) {w : BitVec 64} (hw : w = tag (num w)) : (slotCond c).den w = c.den (num w) := by
  rw [slotCond, Term.once_den, Term.upper_den, Term.onSlot_den (slot_tag hw), good_shift hw, Term.quick_den (small_num _), Term.simp_den, widen_cond (by decide) (by decide)]

theorem slotWord_right (g : Term 32 .word) {w : BitVec 64} (hw : w = tag (num w)) : (slotWord g).den w = tag (g.den (num w)) := by
  rw [slotWord, Term.once_den, Term.upper_den, Term.toSlot_den (slot_tag hw), good_shift hw, Term.quick_den (small_num _), Term.simp_den, widen_word (by decide) (by decide)]; rfl

theorem held_value (hh : Held cs s.vars) {w : BitVec 64} (h4 : s.vars.get (.i64, 4) = w) {k : Kind} (t : Term 64 k) :
    (t.held cs (v64 4)).eval s.vars = k.bv .i64 (t.den w) := by
  rw [Term.held_eval hh, Term.exp_eval, show (v64 4).eval s.vars = w from h4]

/-- The load of a slot. -/
theorem loadWord_exec {o i : Nat} (hh : Held cs s.vars) (h2 : rg s 2 = o * 8) (ht : (o + i) * 8 + 8 ≤ (inp 0).size)
    (small : (inp 0).size < 2 ^ 60) {l : List Stmt} :
    ∃ u, (block (.load .i64 4 (.inp 0) (behind (8 * i)) :: l)).exec inp s = (block l).exec inp u ∧ u.bufs = s.bufs ∧ u.ok = s.ok ∧
      (∀ j, j ≠ 4 → rg u j = rg s j) ∧ Held cs u.vars ∧ u.vars.get (.i64, 4) = rd .i64 (inp 0) (o + i) := by
  refine ⟨s.setVar (.i64, 4) (rd .i64 (inp 0) (o + i)), ?_, rfl, rfl, fun j hj => ?_, fun i v h => ?_, setVar_same _ _ _⟩
  · rw [exec_cons]
    exact congrArg _ (exec_load (i := o + i) (behind_eval h2 (by omega)) ht)
  · exact congrArg BitVec.toNat (setVar_ne _ _ (by simpa using hj))
  · exact (setVar_ne _ _ (by simp [held]; omega)).trans (hh i v h)

theorem keptWord_exec {o i : Nat} (I : Sent c g (inp 0) n (o + i) s) (hh : Held cs s.vars) (h2 : rg s 2 = o * 8) (ht : o + i < n)
    (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((keptWord c g cs i).exec inp s).ok = s.ok ∧ Sent c g (inp 0) n (o + i + 1) ((keptWord c g cs i).exec inp s) := by
  obtain ⟨L, hL, I, hm⟩ := I
  obtain ⟨u, eu, ub, uk, uv, uh, u4⟩ := loadWord_exec (inp := inp) (i := i) (l := [
    .store .i64 0 (v64 3) ((slotWord g).held cs (v64 4)),
    Loops.set 3 (.sel (w := .i64) ((slotCond c).held cs (v64 4)) (v64 3 + c64 8) (v64 3))]) hh h2 (by omega) small
  obtain ⟨t, et⟩ : ∃ t, t = o + i := ⟨_, rfl⟩
  rw [← et] at u4 ht hL hm ⊢
  have hw : Tagged (inp 0) n → rd .i64 (inp 0) t = tag (num (rd .i64 (inp 0) t)) := fun G => G t ht
  have ma := made_succ (c := c) (g := g) (b := inp 0) t
  generalize rd .i64 (inp 0) t = w at u4 hw ma
  obtain ⟨r, er⟩ : ∃ r, r = (slotWord g).den w := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = (slotCond c).den w := ⟨_, rfl⟩
  have j2 : rg u 3 = 16 + 8 * L.length := (uv 3 (by decide)).trans I.j
  have z2 : (2 + L.length) * 8 + 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have r3 : (Stmt.store .i64 0 (v64 3) ((slotWord g).held cs (v64 4))).exec inp u = putWord u .i64 0 (2 + L.length) r := by
    rw [er, ← show ((slotWord g).held cs (v64 4)).eval u.vars = (slotWord g).den w from held_value uh u4 _]
    exact exec_store (i := 2 + L.length) (show EvN u.vars (v64 3) ((2 + L.length) * 8) from j2.trans (by omega)) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = putWord u .i64 0 (2 + L.length) r := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (s3.bufs.get 0) i = if i = 2 + L.length then r else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [e3, put_rd (by decide) _ _ z2, ub]
  have v3 : s3.vars = u.vars := by rw [e3]; rfl
  have ex : (keptWord c g cs i).exec inp s =
      (Loops.set 3 (.sel (w := .i64) ((slotCond c).held cs (v64 4)) (v64 3 + c64 8) (v64 3))).exec inp s3 := by
    rw [e3, ← r3]; exact eu.trans ((exec_cons _ _).trans rfl)
  have a3 : EvN s3.vars (v64 3) (16 + 8 * L.length) := by rw [v3]; exact j2
  have hj : EvN s3.vars (.sel (w := .i64) ((slotCond c).held cs (v64 4)) (v64 3 + c64 8) (v64 3))
      (16 + 8 * L.length + (if p then [r] else []).length * 8) := by
    unfold EvN
    rw [sel_eval (t := p) (by rw [v3, ep]; exact held_value uh u4 _)]
    cases p
    · exact a3
    · exact EvN.add a3 (EvN.lit 8 (by decide)) (show 16 + 8 * L.length + 8 < 2 ^ 64 by omega)
  have hj := (set_ok (inp := inp) (s := s3) (i := 3) hj).1
  have hB : (if p then [r] else []).length ≤ 1 := by split <;> simp
  have hbuf : ((keptWord c g cs i).exec inp s).bufs = s3.bufs := by rw [ex]; rfl
  have hok : ((keptWord c g cs i).exec inp s).ok = s3.ok := by rw [ex]; rfl
  refine ⟨by rw [hok, e3]; exact uk,
    L ++ if p then [r] else [], by rw [List.length_append]; omega,
    I.more (by rw [ex]; exact hj) (fun i hi => by rw [hbuf, rb, ite_eq_right (by omega)]) fun i hi => ?_, fun G => ?_⟩
  · have h0 : i = 0 := by omega
    subst h0
    rw [hbuf, rb, ite_eq_left (Nat.add_zero _)]
    split at hi
    · next h => rw [ite_eq_left h]; rfl
    · exact absurd hi (by simp)
  · rw [ma, hm G, ep, er, slotCond_right c (hw G), slotWord_right g (hw G)]

theorem mapWord_exec {o i : Nat} (I : Mapped g (inp 0) n (o + i) s) (hh : Held cs s.vars) (h2 : rg s 2 = o * 8) (ht : o + i < n)
    (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) (hb : (s.bufs.get 0).size = 16 + 8 * n) :
    ((mapWord g cs i).exec inp s).ok = s.ok ∧ Mapped g (inp 0) n (o + i + 1) ((mapWord g cs i).exec inp s) := by
  obtain ⟨u, eu, ub, uk, uv, uh, u4⟩ := loadWord_exec (inp := inp) (i := i) (l := [
    .store .i64 0 (behind (8 * (i + 2))) ((slotWord g).held cs (v64 4))]) hh h2 (by omega) small
  have st := behind_eval (s := u) (k := i + 2) ((uv 2 (by decide)).trans h2) (by omega)
  rw [show o + (i + 2) = 2 + (o + i) by omega] at st
  obtain ⟨t, et⟩ : ∃ t, t = o + i := ⟨_, rfl⟩
  rw [← et] at u4 st ht I ⊢
  have z2 : (2 + t) * 8 + 8 ≤ (u.bufs.get 0).size := by rw [ub]; omega
  have ex : (mapWord g cs i).exec inp s = putWord u .i64 0 (2 + t) ((slotWord g).den (rd .i64 (inp 0) t)) := by
    rw [← show ((slotWord g).held cs (v64 4)).eval u.vars = (slotWord g).den (rd .i64 (inp 0) t) from held_value uh u4 _]
    exact eu.trans (exec_store (i := 2 + t) st z2)
  have rb : ∀ i', rd .i64 (((mapWord g cs i).exec inp s).bufs.get 0) i' =
      if i' = 2 + t then (slotWord g).den (rd .i64 (inp 0) t) else rd .i64 (s.bufs.get 0) i' := by
    intro i'; rw [ex, put_rd (by decide) _ _ z2, ub]
  refine ⟨by rw [ex]; exact uk, by rw [ex]; exact (uv 0 (by decide)).trans I.1, by rw [rb, ite_eq_right (by omega)]; exact I.2.1,
    fun G i' hi => ?_⟩
  rw [rb]
  by_cases e : i' = t
  · subst e; rw [ite_eq_left rfl]; exact slotWord_right g (G i' ht)
  · rw [ite_eq_right (by omega)]; exact I.2.2 G i' (by omega)

/-- Rounds from a proof for one slot. -/
theorem wordRounds_middle {P : Nat → St → Prop} {f : List Nat → Nat → Stmt} {w : Option Words} (stay : Stays P) (hn : n = (inp 0).size / 8)
    (small : (inp 0).size < 2 ^ 60) (hf : ∀ cs i, ∀ v ∈ (f cs i).assigned, v = (.i64, 3) ∨ v = (.i64, 4))
    (one : ∀ cs s o i, P (o + i) s → Held cs s.vars → rg s 2 = o * 8 → o + i < n → (s.bufs.get 0).size = 16 + 8 * n →
      ((f cs i).exec inp s).ok = s.ok ∧ P (o + i + 1) ((f cs i).exec inp s)) : Middle P inp n (wordRounds f w) := by
  cases w with
  | none => exact none_middle stay
  | some w =>
    refine rounds_middle (holdAll_ready w.cs) (Nat.min_le_right _ _) stay hn small (fun j v hv => ?_) fun s o j I hh h2 ht hb => ?_
    · rw [pair, Stmt.assigned, List.mem_append] at hv
      have := hv.elim (hf _ _ v) (hf _ _ v)
      unfold InBlock; grind
    · obtain ⟨k1, I1⟩ := one w.cs s o (2 * j) I hh h2 (by omega) hb
      have keep : ∀ v, v ≠ (.i64, 3) → v ≠ (.i64, 4) → ((f w.cs (2 * j)).exec inp s).vars.get v = s.vars.get v := fun v h3 h4 =>
        exec_vars inp _ (fun e => (hf _ _ v e).elim h3 h4) s
      obtain ⟨k2, I2⟩ := one w.cs _ o (2 * j + 1) I1 (fun i v h => (keep _ (by simp [held]; omega) (by simp [held]; omega)).trans (hh i v h))
        ((congrArg BitVec.toNat (keep (.i64, 2) (by decide) (by decide))).trans h2) (by omega) ((exec_size inp _ s 0).trans hb)
      exact ⟨k2.trans k1, I2⟩

theorem made_simp : made c.simp g.simp = made c g := by
  funext b t; simp only [made, Term.simp_den]

theorem keptWords_middle {w : Option Words} (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Sent c.simp g.simp (inp 0) n) inp n (wordRounds (keptWord c g) w) := by
  have e : Sent c.simp g.simp (inp 0) n = Sent c g (inp 0) n := by unfold Sent; rw [made_simp]
  rw [e]
  exact wordRounds_middle sent_stays hn small (fun cs i v hv => by
      simp only [keptWord, block, Loops.set, Stmt.assigned, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false,
        List.nil_append] at hv
      exact hv.symm)
    fun _ _ _ _ I hh h2 ht hb => keptWord_exec I hh h2 ht hn small hb

theorem mapWords_middle {w : Option Words} (hn : n = (inp 0).size / 8) (small : (inp 0).size < 2 ^ 60) :
    Middle (Mapped g.simp (inp 0) n) inp n (wordRounds (mapWord g) w) := by
  have e : Mapped g.simp (inp 0) n = Mapped g (inp 0) n := by unfold Mapped; simp only [Term.simp_den]
  rw [e]
  exact wordRounds_middle mapped_stays hn small (fun cs i v hv => by
      simp only [mapWord, block, Stmt.assigned, List.mem_cons, List.append_nil, List.not_mem_nil, or_false] at hv
      exact .inr hv)
    fun _ _ _ _ I hh h2 ht hb => mapWord_exec I hh h2 ht hn small hb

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
