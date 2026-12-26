import LeanNative.Roadmap.Loop.CompactProof4

/-!
# A filter from the elements of one Lean `Array UInt32` to those of another

An element `v` has a slot of 8 bytes with the word `2 * v + 1`. The programs here read slots and otherwise do what those of
`CompactK4` do: only the load and the constants of the loops differ. `slotK_exec` says so: the buffer is the one for the numbers
`nums b`, with one number of 4 bytes for each slot of `b`. The lowest bit of a slot and those above the number are not read.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

def loadSlot : Stmt :=
  .seq (.load .i64 4 (.inp 0) (q 2)) (.set .i32 0 (.conv false .i32 (.bin .lshr (q 4) (c 1))))

/-- 4 slots: the low and the high words apart, then the numbers in vector variable 0. The product is a shift to the left by 31,
which the lowering for ARM64 does not have for vectors. -/
def loadSlots : List Stmt :=
  [.vload 4 .i32 5 (.inp 0) (q 2),
   .vload 4 .i32 6 (.inp 0) (q 2 + c 16),
   .vset 4 .i32 7 (.shuffle [0, 4, 1, 5] (w4 5) (w4 6)),
   .vset 4 .i32 5 (.shuffle [2, 6, 3, 7] (w4 5) (w4 6)),
   .vset 4 .i32 6 (.shuffle [0, 4, 1, 5] (w4 7) (w4 5)),
   .vset 4 .i32 5 (.shuffle [2, 6, 3, 7] (w4 7) (w4 5)),
   .vset 4 .i32 0 (.bin .or_ (.bin .lshr (w4 6) (.splat (.lit 1#32))) (.bin .mul (w4 5) (.splat (.lit 0x80000000#32))))]

def oneSlot (p : Pred) : Stmt := .seq loadSlot (wordRest p)
def fourSlots (p : Pred) : Stmt := .seq (block loadSlots) (fourRest p)

def slotFrame (p : Pred) (m : Stmt) : Stmt :=
  .seq (.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 8)) (c 8)))
  (.seq (.store .i64 0 (c 8) (.bin .udiv (q 0) (c 8)))
  (.seq (.set .i64 3 (c 16))
  (.seq m
  (.seq (.for_ 2 (q 1) (q 5) (c 8) (oneSlot p))
    (.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8)))))))

def slotBlocks (p : Pred) : Stmt :=
  .seq (hold 0 p.pool)
  (.seq (.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 32)) (c 32)))
    (.for_ 2 (c 0) (q 1) (c 32) (fourSlots p)))

/-- The program with this frame, for a buffer of `16 + 8 * (size / 8)` bytes. -/
def slotK (name : String) (p : Pred) (m : Stmt) : K where
  name := name
  params := [.bytes]
  body := slotFrame p m
  out := .into (c 16 + c 8 * .bin .udiv (q 0) (c 8))

def slotArmK (name : String) (p : Pred) : K := slotK name p (slotBlocks p)
def slotWordK (name : String) (p : Pred) : K := slotK name p (.set .i64 1 (c 0))

section
set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-- The number in slot `i`. -/
def num (b : ByteArray) (i : Nat) : W32 := (rd .i64 b i >>> 1).setWidth 32

/-- The numbers of the slots of `b`, 4 bytes for each. -/
def nums (b : ByteArray) : ByteArray :=
  writeWords (zeros (b.size / 8 * 4)) (0 * 4) 4 ((List.range (b.size / 8)).map fun i => (num b i).toNat)

theorem size_nums (b : ByteArray) : (nums b).size = b.size / 8 * 4 := by rw [nums, size_writeWords, size_zeros]

theorem rd_nums {b : ByteArray} {i : Nat} (h : i < b.size / 8) : rd .i32 (nums b) i = num b i := by
  rw [nums, rd_writeWords (by rw [size_zeros]; omega), ite_eq_left (by omega)]; rfl

/-- The number of a slot from its two words. -/
theorem num_words (b : ByteArray) (i : Nat) :
    (rd .i32 b (2 * i) >>> 1 ||| rd .i32 b (2 * i + 1) <<< 31 : BitVec 32) = num b i := by
  have e := rd_nat b i
  unfold num
  generalize rd .i64 b i = x at e
  generalize rd .i32 b (2 * i) = l at e
  generalize rd .i32 b (2 * i + 1) = h at e
  change BitVec 64 at x
  change BitVec 32 at l h
  show (l >>> 1 ||| h <<< 31 : BitVec 32) = (x >>> 1).setWidth 32
  have ho : (l >>> 1 ||| h <<< 31) = l >>> 1 + h <<< 31 := by
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h31 : i < 31
    · simp [h31]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_and]
  apply BitVec.eq_of_toNat_eq
  have h1 := l.isLt
  have h2 := h.isLt
  rw [ho]
  change x.toNat = l.toNat + 2 ^ 32 * h.toNat at e
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem oneSlot_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (nums (inp 0)) n t s)
    (h2 : rg s 2 = t * 8) (ht : t < n) (hn : n = (inp 0).size / 8) (hb : (s.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((oneSlot p).exec inp s).ok = s.ok ∧ Inv p (nums (inp 0)) n (t + 1) ((oneSlot p).exec inp s) := by
  have r1 : (Stmt.load .i64 4 (.inp 0) (q 2)).exec inp s = s.setVar (.i64, 4) (rd .i64 (inp 0) t) :=
    exec_load (i := t) (show EvN s.vars (q 2) (t * 8) from h2) (by show t * 8 + 8 ≤ (inp 0).size; omega)
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.i64, 4) (rd .i64 (inp 0) t) := ⟨_, rfl⟩
  have w1 : s1.vars.get (.i64, 4) = rd .i64 (inp 0) t := by rw [e1]; exact setVar_same _ _ _
  have r2 : loadSlot.exec inp s = s1.setVar (.i32, 0) (num (inp 0) t) := by
    refine Eq.trans (congrArg (Stmt.exec inp (.set .i32 0 (.conv false .i32 (.bin .lshr (q 4) (c 1))))) (r1.trans e1.symm)) ?_
    refine congrArg (s1.setVar (.i32, 0)) ?_
    show ((s1.vars.get (.i64, 4) : BitVec 64) >>> (1#64)).setWidth 32 = _
    rw [w1]; rfl
  have ex : (oneSlot p).exec inp s = (oneRest p).exec inp (s1.setVar (.i32, 0) (num (inp 0) t)) := by
    rw [← r2]; exact step_eq (.conv false .i64 (p.scalar (.var 0))) inp _
  have I1 : Inv p (nums (inp 0)) n t s1 := by rw [e1]; exact I.set (.i64, 4) _ (by decide)
  rw [ex]
  have := rest_exec (inp := inp) p (I1.set (.i32, 0) (num (inp 0) t) (by decide))
    ((setVar_same _ _ _).trans (rd_nums (by omega)).symm) ht (by rw [e1]; exact hb) hs
  exact ⟨this.1.trans (by rw [e1]; rfl), this.2⟩

theorem loadSlots_exec {inp : Nat → ByteArray} {s : St} {t : Nat} (h2 : rg s 2 = t * 8)
    (hn : t + 4 ≤ (inp 0).size / 8) (small : (inp 0).size < 2 ^ 63) :
    ((block loadSlots).exec inp s).ok = s.ok ∧ ((block loadSlots).exec inp s).bufs = s.bufs ∧
    (w4 0).eval ((block loadSlots).exec inp s).vars = L4 fun i => rd .i32 (nums (inp 0)) (t + i) := by
  unfold loadSlots
  simp only [exec_block_cons]
  rw [vload4 (src := .inp 0) (p := 2 * t) (EvN.to (show EvN s.vars (q 2) (t * 8) from h2) (by omega))
    (show (2 * t + 4) * 4 ≤ (inp 0).size by omega), show (Src.inp 0).get inp s = inp 0 from rfl]
  obtain ⟨A, eA⟩ : ∃ A : Nat → W32, A = fun l => rd .i32 (inp 0) (2 * t + l) := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B : Nat → W32, B = fun l => rd .i32 (inp 0) (2 * t + 4 + l) := ⟨_, rfl⟩
  rw [← eA]
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 4 .i32, 5) (L4 A) := ⟨_, rfl⟩
  rw [← e1]
  have g1 : rg s1 2 = t * 8 := by rw [e1]; exact (congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans h2
  have x1 : (w4 5).eval s1.vars = L4 A := by rw [e1]; exact setVar_same _ _ _
  rw [vload4 (src := .inp 0) (off := q 2 + c 16) (p := 2 * t + 4) ((EvN.add (show EvN s1.vars (q 2) (t * 8) from g1)
      (EvN.lit 16 (by decide)) (by omega)).to (by omega))
    (show (2 * t + 4 + 4) * 4 ≤ (inp 0).size by omega), show (Src.inp 0).get inp s1 = inp 0 from rfl, ← eB]
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.vec 4 .i32, 6) (L4 B) := ⟨_, rfl⟩
  rw [← e2]
  have x2 : (w4 5).eval s2.vars = L4 A := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans x1
  have y2 : (w4 6).eval s2.vars = L4 B := by rw [e2]; exact setVar_same _ _ _
  obtain ⟨C, eC⟩ : ∃ C : Nat → W32, C = fun i => if i % 2 = 0 then A (i / 2) else B (i / 2) := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D : Nat → W32, D = fun i => if i % 2 = 0 then A (2 + i / 2) else B (2 + i / 2) := ⟨_, rfl⟩
  -- the two shuffles for any two vectors
  have lo : ∀ {env : Env} {a b : V4} {f g : Nat → W32}, a.eval env = L4 f → b.eval env = L4 g →
      (VExp.shuffle (n := 4) [0, 4, 1, 5] a b).eval env = L4 fun i => if i % 2 = 0 then f (i / 2) else g (i / 2) := by
    intro env a b f g ha hb
    refine (shuffle4 ha hb).trans (L4_congr fun i hi => ?_)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with e | e | e | e <;> subst e <;> rfl
  have hi : ∀ {env : Env} {a b : V4} {f g : Nat → W32}, a.eval env = L4 f → b.eval env = L4 g →
      (VExp.shuffle (n := 4) [2, 6, 3, 7] a b).eval env =
        L4 fun i => if i % 2 = 0 then f (2 + i / 2) else g (2 + i / 2) := by
    intro env a b f g ha hb
    refine (shuffle4 ha hb).trans (L4_congr fun i hi => ?_)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with e | e | e | e <;> subst e <;> rfl
  have set : ∀ (t : St) (x : Nat) (e : V4) (f : Nat → W32), e.eval t.vars = L4 f →
      (Stmt.vset 4 .i32 x e).exec inp t = t.setVar (.vec 4 .i32, x) (L4 f) := fun t x e f h => congrArg (t.setVar _) h
  rw [set s2 7 _ C ((lo x2 y2).trans (by rw [eC]))]
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.setVar (.vec 4 .i32, 7) (L4 C) := ⟨_, rfl⟩
  rw [← e3]
  have x3 : (w4 5).eval s3.vars = L4 A := by rw [e3]; exact (setVar_ne _ _ (by decide)).trans x2
  have y3 : (w4 6).eval s3.vars = L4 B := by rw [e3]; exact (setVar_ne _ _ (by decide)).trans y2
  have z3 : (w4 7).eval s3.vars = L4 C := by rw [e3]; exact setVar_same _ _ _
  rw [set s3 5 _ D ((hi x3 y3).trans (by rw [eD]))]
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 4 .i32, 5) (L4 D) := ⟨_, rfl⟩
  rw [← e4]
  have x4 : (w4 5).eval s4.vars = L4 D := by rw [e4]; exact setVar_same _ _ _
  have z4 : (w4 7).eval s4.vars = L4 C := by rw [e4]; exact (setVar_ne _ _ (by decide)).trans z3
  rw [set s4 6 _ _ (lo z4 x4)]
  obtain ⟨L, eL⟩ : ∃ L : Nat → W32, L = fun i => if i % 2 = 0 then C (i / 2) else D (i / 2) := ⟨_, rfl⟩
  obtain ⟨H, eH⟩ : ∃ H : Nat → W32, H = fun i => if i % 2 = 0 then C (2 + i / 2) else D (2 + i / 2) := ⟨_, rfl⟩
  rw [← eL]
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = s4.setVar (.vec 4 .i32, 6) (L4 L) := ⟨_, rfl⟩
  rw [← e5]
  have x5 : (w4 5).eval s5.vars = L4 D := by rw [e5]; exact (setVar_ne _ _ (by decide)).trans x4
  have z5 : (w4 7).eval s5.vars = L4 C := by rw [e5]; exact (setVar_ne _ _ (by decide)).trans z4
  have y5 : (w4 6).eval s5.vars = L4 L := by rw [e5]; exact setVar_same _ _ _
  rw [set s5 5 _ H ((hi z5 x5).trans (by rw [eH]))]
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = s5.setVar (.vec 4 .i32, 5) (L4 H) := ⟨_, rfl⟩
  rw [← e6]
  have x6 : (w4 5).eval s6.vars = L4 H := by rw [e6]; exact setVar_same _ _ _
  have y6 : (w4 6).eval s6.vars = L4 L := by rw [e6]; exact (setVar_ne _ _ (by decide)).trans y5
  rw [set s6 0 _ (fun i => rd .i32 (nums (inp 0)) (t + i)) ?_]
  · refine ⟨?_, ?_, setVar_same _ _ _⟩
    · show s6.ok = s.ok; rw [e6, e5, e4, e3, e2, e1]; rfl
    · show s6.bufs = s.bufs; rw [e6, e5, e4, e3, e2, e1]; rfl
  · refine (bin4 .or_ (bin4 .lshr y6 (g := fun _ => 1#32) rfl) (bin4 .mul x6 (g := fun _ => 0x80000000#32) rfl)).trans ?_
    refine L4_congr fun i hi => ?_
    show (L i >>> 1 ||| H i * 0x80000000#32 : BitVec 32) = _
    rw [rd_nums (by omega), ← num_words, show H i * 0x80000000#32 = H i <<< 31 from (BitVec.shiftLeft_eq_mul_twoPow _ 31).symm]
    have hL : L i = rd .i32 (inp 0) (2 * (t + i)) := by
      rw [eL, eC, eD, eA, eB]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with e | e | e | e <;> subst e <;>
        exact congrArg (rd .i32 (inp 0)) (by omega)
    have hH : H i = rd .i32 (inp 0) (2 * (t + i) + 1) := by
      rw [eH, eC, eD, eA, eB]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with e | e | e | e <;> subst e <;>
        exact congrArg (rd .i32 (inp 0)) (by omega)
    rw [hL, hH]

theorem fourSlots_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (nums (inp 0)) n t s)
    (hh : Held p.pool s.vars) (h2 : rg s 2 = t * 8) (ht : t + 4 ≤ n) (hn : n = (inp 0).size / 8)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (hs : n < 2 ^ 60) :
    ((fourSlots p).exec inp s).ok = s.ok ∧ Inv p (nums (inp 0)) n (t + 4) ((fourSlots p).exec inp s) := by
  obtain ⟨a1, a2, a3⟩ := loadSlots_exec (inp := inp) h2 (by omega) (by omega)
  have a4 : rg ((block loadSlots).exec inp s) 3 = rg s 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [loadSlots, block, Stmt.assigned]) s)
  have a5 : Held p.pool ((block loadSlots).exec inp s).vars :=
    hh.keep fun i => exec_vars inp _ (by simp [loadSlots, block, Stmt.assigned]; omega) s
  have := fourRest_exec (inp := inp) p ⟨a4.trans I.j, by rw [a2]; exact I.slot, by rw [a2]; exact I.cap⟩ a5 a3 ht
    (by rw [a2]; exact hb) hs
  exact ⟨this.1.trans a1, this.2⟩

/-- `m` treats the first `t` slots, for some `t`, and leaves `8 * t` in variable 1. -/
def SlotMiddle (p : Pred) (m : Stmt) : Prop :=
  (.i64, 5) ∉ m.assigned ∧ ∀ (inp : Nat → ByteArray) (s : St) (z n : Nat), rg s 0 = z → z = (inp 0).size → n = z / 8 →
    (s.bufs.get 0).size = 16 + 8 * n → z < 2 ^ 60 → s.ok = true → Inv p (nums (inp 0)) n 0 s →
    ∃ t, t ≤ n ∧ (m.exec inp s).ok = true ∧ Inv p (nums (inp 0)) n t (m.exec inp s) ∧ rg (m.exec inp s) 1 = t * 8

theorem none_slotMiddle (p : Pred) : SlotMiddle p (.set .i64 1 (c 0)) :=
  ⟨by simp [Stmt.assigned], fun inp s z n _ _ _ _ _ ok I =>
    ⟨0, Nat.zero_le _, ok, ⟨(congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans I.j, I.slot, I.cap⟩,
      (set_ok (inp := inp) (EvN.lit 0 (by decide))).1⟩⟩

theorem fourSlots_assigned (p : Pred) : (fourSlots p).assigned = [(.vec 4 .i32, 5), (.vec 4 .i32, 6), (.vec 4 .i32, 7),
    (.vec 4 .i32, 5), (.vec 4 .i32, 6), (.vec 4 .i32, 5), (.vec 4 .i32, 0), (.vec 4 .i1, 0), (.vec 4 .i32, 1),
    (.vec 4 .i32, 2), (.vec 4 .i32, 3), (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.i32, 0), (.i64, 3)] := rfl

theorem slotBlocks_middle (p : Pred) : SlotMiddle p (slotBlocks p) := by
  refine ⟨?_, fun inp s z n h0 hz hn hb small ok I => ?_⟩
  · simp [slotBlocks, Stmt.assigned, hold_assigned, fourSlots_assigned]
  have d32 := Nat.div_mul_le_self z 32
  obtain ⟨a1, a2, a3, a4⟩ := hold_exec (inp := inp) p.pool 0 s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (hold 0 p.pool).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  have r1 : ∀ j, rg s1 j = rg s j := fun j => congrArg BitVec.toNat (a4 _ fun _ e => by cases (Prod.mk.inj e).1)
  have H1 : Held p.pool s1.vars := held_iff fun i v h => by have := a3 i v h; rwa [Nat.zero_add] at this
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / 32 * 32)
    (e := .bin .mul (.bin .udiv (q 0) (c 32)) (c 32))
    (EvN.mul (evDiv (show EvN s1.vars (q 0) z from (r1 0).trans h0) 32 (by decide)) (EvN.lit 32 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 32)) (c 32))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  have H2 : Held p.pool s2.vars := by
    intro v; rw [← H1 v, e2]; unfold held
    split
    · exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
    · rfl
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, a2, hb]
  have I2 : Inv p (nums (inp 0)) n (0 * 4) s2 :=
    ⟨(b2 3 (by decide)).trans ((r1 3).trans I.j), by rw [x2.1, a2]; exact I.slot, by rw [x2.1, a2]; exact I.cap⟩
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c 0) (hi := q 1) (step := c 32) (body := fourSlots p) (s := s2)
    (fun k t => Inv p (nums (inp 0)) n (k * 4) t ∧ Held p.pool t.vars) (EvN.lit 0 (by decide)) (show EvN s2.vars (q 1) _ from b1)
    (EvN.lit 32 (by decide)) (by decide) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨I.1.setVar a, I.2.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1⟩) ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := fourSlots_exec (inp := inp) p I.1 I.2 (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans B2) (by omega)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, I.2.keep fun i =>
        exec_vars inp _ (by rw [fourSlots_assigned]; simp; omega) t⟩)
  rw [trip_mul (by decide)] at J3
  have ex : (slotBlocks p).exec inp s = (Stmt.for_ 2 (c 0) (q 1) (c 32) (fourSlots p)).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / 32 * 4, by omega, o3, J3, Eq.trans ?_ (b1.trans (by omega))⟩
  exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, fourSlots_assigned]) s2)

theorem slotFrame_exec {p : Pred} {m : Stmt} (hm : SlotMiddle p m) {inp : Nat → ByteArray} {s : St} {n z : Nat}
    (h0 : rg s 0 = z) (hz : z = (inp 0).size)
    (hn : n = z / 8) (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : z < 2 ^ 60) (ok : s.ok = true) :
    ((slotFrame p m).exec inp s).ok = true ∧
      rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) 0 = BitVec.ofNat 64 (kept p (nums (inp 0)) n).length ∧
      rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) 1 = BitVec.ofNat 64 n ∧
      ∀ i, i < (kept p (nums (inp 0)) n).length →
        rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) (2 + i) = box32 ((kept p (nums (inp 0)) n).getD i 0) := by
  have d8 := Nat.div_mul_le_self z 8
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s) (i := 5) (x := z / 8 * 8)
    (e := .bin .mul (.bin .udiv (q 0) (c 8)) (c 8)) (EvN.mul (evDiv (show EvN s.vars (q 0) z from h0) 8 (by decide)) (EvN.lit 8 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 8)) (c 8))).exec inp s := ⟨_, rfl⟩
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact setVar_bufs _ _ _
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h0
  have v3 : EvN s2.vars (.bin .udiv (q 0) (c 8)) n := by rw [hn]; exact evDiv (show EvN s2.vars (q 0) z from h2) 8 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c 8) (.bin .udiv (q 0) (c 8))).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [show BitVec.ofNat 64 n = Exp.eval s2.vars (.bin .udiv (q 0) (c 8)) from
      (congrArg (BitVec.ofNat 64) v3).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 8 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 n := by
    rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact setVar_bufs _ _ _
  rw [← e4] at a4 a4'
  have g0 : rg s4 0 = z := by
    rw [a4' 0 (by decide)]; unfold rg; rw [w3.1]; exact h2
  have g5 : rg s4 5 = z / 8 * 8 := by
    rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 8 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, ok]
  have I4 : Inv p (nums (inp 0)) n 0 s4 := ⟨a4, fun i hi => absurd hi (by simp [kept]), by rw [x4.1, c3]⟩
  obtain ⟨t, ht, o5, I5, g1'⟩ := hm.2 inp s4 z n g0 hz hn b4 small ok4 I4
  have g5' : rg (m.exec inp s4) 5 = z / 8 * 8 := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ hm.1 s4)
  have b5 := (exec_size inp m s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = m.exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  -- the rest
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := q 1) (hi := q 5) (step := c 8) (body := oneSlot p) (s := s5)
    (fun k u => Inv p (nums (inp 0)) n (t + k) u) (show EvN s5.vars (q 1) _ from g1') (show EvN s5.vars (q 5) _ from g5')
    (EvN.lit 8 (by decide)) (by decide) (by omega) o5 (fun k t a I => I.setVar a) I5
    (fun k u hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := oneSlot_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b5) (by omega)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (q 1) (q 5) (c 8) (oneSlot p)) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (q 1) (q 5) (c 8) (oneSlot p)).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  have et : t + trip (t * 8) (z / 8 * 8) 8 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  rw [et] at I6
  -- the size
  have hm := kept_le p (nums (inp 0)) n
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (nums (inp 0)) n := ⟨_, rfl⟩
  have I1 := I6.j; have I2 := I6.slot; have I3 := I6.cap
  rw [← eK] at hm I1 I2 ⊢
  have v7 : EvN s6.vars (.bin .udiv (q 3 - c 16) (c 8)) K.length :=
    (evDiv (EvN.sub (show EvN s6.vars (q 3) _ from I1) (EvN.lit 16 (by decide)) (by omega)) 8 (by decide)).to (by omega)
  have z7 : 0 * 8 + 8 ≤ (s6.bufs.get 0).size := by omega
  have r7 : (Stmt.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8))).exec inp s6 =
      s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [show BitVec.ofNat 64 K.length = Exp.eval s6.vars (.bin .udiv (q 3 - c 16) (c 8)) from
      (congrArg (BitVec.ofNat 64) v7).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (slotFrame p m).exec inp s = s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  have rb : ∀ i, rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) i =
      if i = 0 then BitVec.ofNat 64 K.length else rd .i64 (s6.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z7]
  refine ⟨by rw [ex]; exact o6, (rb 0).trans (ite_eq_left rfl), (rb 1).trans ((ite_eq_right (by decide)).trans I3), fun i hi => ?_⟩
  rw [rb, ite_eq_right (by omega)]; exact I2 i hi

end
end LeanNative.Loop.Compact
