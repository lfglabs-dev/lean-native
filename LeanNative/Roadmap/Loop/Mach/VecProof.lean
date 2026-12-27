import LeanNative.Roadmap.Loop.Mach.ExpProof

/-! # The code of a vector expression computes its value -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

variable {W : Nat}

/-! ## Shapes -/

/-- Lanes of 32 or 64 bits fill the register. -/
abbrev Full (W n : Nat) : Prop := full W n = true

theorem lanes_full {n : Nat} (h : Full W n) : n * (W / n) = W := by
  simp only [Full, full, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem lanes_count {n : Nat} (h : Full W n) : W / (W / n) = n := by
  have h1 := lanes_full h
  have h2 : 0 < W / n := by
    simp only [Full, full, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
  exact Nat.div_eq_of_eq_mul_left h2 h1.symm

theorem lane_bits {n : Nat} (h : Full W n) : W / n = 32 ∨ W / n = 64 := by
  simp only [Full, full, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h.2

/-- A lane of `k` bits holds a word of width `w`, or a mask bit. -/
def Fits (k : Nat) (w : IntWidth) : Prop := (k = 32 ∨ k = 64) ∧ (k = w.bits ∨ w = .i1)

theorem shape_lanes {n : Nat} {w : IntWidth} (h : shape W n w = true) : Full W n := by
  simp only [shape, Bool.and_eq_true] at h; exact h.1

theorem shape_fits {n : Nat} {w : IntWidth} (h : shape W n w = true) : Fits (W / n) w := by
  refine ⟨lane_bits (shape_lanes h), ?_⟩
  simp only [shape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.2.imp Eq.symm id

theorem wide_shape {n : Nat} {w : IntWidth} (h : wide W n w = true) : shape W n w = true := by
  simp only [wide, Bool.and_eq_true] at h
  simp [shape, h]

theorem wide_width {n : Nat} {w : IntWidth} (h : wide W n w = true) : W / n = w.bits := by
  simp only [wide, Bool.and_eq_true, beq_iff_eq] at h; exact h.2.symm

theorem rep_lane {n : Nat} {w : IntWidth} (hn : Full W n) (a : Vector (BitVec w.bits) n) {i : Nat}
    (hi : i < n) : laneAt (W / n) (rep a : BitVec W) i = (a[i]).signExtend (W / n) := by
  rw [rep, laneAt_vec]
  · simp [Array.getD_eq_getD_getElem?, hi]
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

/-- A vector register is known by its lanes. -/
theorem eq_rep {n : Nat} {w : IntWidth} (hn : Full W n) {v : BitVec W} {a : Vector (BitVec w.bits) n}
    (h : ∀ i (hi : i < n), laneAt (W / n) v i = (a[i]).signExtend (W / n)) : v = rep a :=
  lanes_ext (lanes_full hn) fun i hi => (h i hi).trans (rep_lane hn a hi).symm

theorem vec_rep {n : Nat} {w : IntWidth} (hn : Full W n) {f : Nat → BitVec (W / n)}
    {a : Vector (BitVec w.bits) n} (h : ∀ i (hi : i < n), f i = (a[i]).signExtend (W / n)) :
    (vec (W / n) f : BitVec W) = rep a :=
  eq_rep hn fun i hi => by
    rw [laneAt_vec, h i hi]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

/-! ## Lanes -/

theorem laneAt_and (k : Nat) (a b : BitVec W) (i : Nat) :
    laneAt k (a &&& b) i = laneAt k a i &&& laneAt k b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [laneAt, hj]

theorem laneAt_or (k : Nat) (a b : BitVec W) (i : Nat) :
    laneAt k (a ||| b) i = laneAt k a i ||| laneAt k b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [laneAt, hj]

theorem laneAt_not {k i : Nat} (a : BitVec W) (h : (i + 1) * k ≤ W) :
    laneAt k (~~~a) i = ~~~laneAt k a i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Nat.add_mul] at h
  simp [laneAt, hj, show i * k + j < W by omega]

theorem blend_lane {k i : Nat} (h : (i + 1) * k ≤ W) (a b c : BitVec W) {p : Bool}
    (hc : laneAt k c i = mask k p) :
    laneAt k ((a &&& c) ||| (b &&& ~~~c)) i = if p then laneAt k a i else laneAt k b i := by
  rw [laneAt_or, laneAt_and, laneAt_and, laneAt_not _ h, hc]
  cases p <;> simp [mask]

/-- Lanes of the window from lane `s` on. -/
theorem ext_lane {k n s i : Nat} (hn : n * k = W) (hk : 8 ∣ k) (hi : i < n)
    (a b : BitVec W) : laneAt k (((b ++ a) >>> (8 * (s * k / 8))).setWidth W) i =
      if s + i < n then laneAt k a (s + i) else laneAt k b (s + i - n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (i + 1) * k ≤ W := hn ▸ Nat.mul_le_mul_right k hi
  rw [Nat.add_mul] at h1
  have h2 : 8 * (s * k / 8) = s * k := Nat.mul_div_cancel' (Nat.dvd_trans hk (Nat.dvd_mul_left k s))
  rw [laneAt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h2,
    BitVec.getLsbD_append]
  have h3 : s * k + (i * k + j) = (s + i) * k + j := by rw [Nat.add_mul]; omega
  rw [h3]
  by_cases h : s + i < n
  · have h4 := Nat.mul_le_mul_right k h
    rw [hn, Nat.succ_mul] at h4
    simp [laneAt, hj, h, show i * k + j < W by omega, show (s + i) * k + j < W by omega]
  · have h4 := Nat.mul_le_mul_right k (Nat.le_of_not_lt h)
    rw [hn] at h4
    have h5 : (s + i - n) * k = (s + i) * k - W := by rw [Nat.sub_mul, hn]
    simp [laneAt, hj, h, show i * k + j < W by omega, show ¬ (s + i) * k + j < W by omega, h5,
      show (s + i) * k + j - W = (s + i) * k - W + j by omega]

/-! ## Operations on extended lanes -/

theorem cmp_fits {k : Nat} {w : IntWidth} (h : Fits k w) (op : CmpOp) (x y : BitVec w.bits) :
    op.eval (x.signExtend k) (y.signExtend k) = op.eval x y := by
  obtain ⟨hk, rfl | rfl⟩ := h
  · exact congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)
  · rcases hk with rfl | rfl <;> revert x y <;> cases op <;> decide

theorem cmp_lane {n : Nat} {w : IntWidth} (h : shape W n w = true) (op : CmpOp) (x y : BitVec w.bits) :
    op.eval (x.signExtend (W / n)) (y.signExtend (W / n)) = op.eval x y := cmp_fits (shape_fits h) op x y

theorem bin_fits {k : Nat} {w : IntWidth} (h : Fits k w) {op : VBin}
    (ho : k = w.bits ∨ (op == .and_ || op == .or_ || op == .xor) = true) (x y : BitVec w.bits) :
    op.eval (x.signExtend k) (y.signExtend k) = (op.eval x y).signExtend k := by
  by_cases e : k = w.bits
  · subst e
    exact (congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)).trans (BitVec.signExtend_eq _).symm
  · obtain rfl := h.2.resolve_left e
    have ho := ho.resolve_left e
    rcases h.1 with rfl | rfl <;> revert x y ho <;> cases op <;> decide

theorem bin_lane {n : Nat} {w : IntWidth} (h : shape W n w = true) {op : VBin}
    {p : Bool} (ho : (op == .and_ || op == .or_ || op == .xor || p && wide W n w) = true)
    (x y : BitVec w.bits) :
    op.eval (x.signExtend (W / n)) (y.signExtend (W / n)) = (op.eval x y).signExtend (W / n) := by
  refine bin_fits (shape_fits h) ?_ x y
  rcases (Bool.or_eq_true _ _).mp ho with ho | ho
  · exact .inr ho
  · exact .inl (wide_width ((Bool.and_eq_true _ _).mp ho).2)

/-- A shift by a constant takes the amount modulo the width. -/
theorem shiftBy_eval {n : Nat} {w : IntWidth} {op : VBin} {b : VExp n w} {c : Nat} (h : shiftBy op b = some c)
    (env : Env) {i : Nat} (hi : i < n) (x : BitVec w.bits) :
    op.eval x (b.eval env)[i] = op.eval x (BitVec.ofNat w.bits c) := by
  have e : ∀ v : BitVec w.bits, v.toNat % w.bits % 2 ^ w.bits % w.bits = v.toNat % w.bits := fun v => by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt), Nat.mod_mod]
  unfold shiftBy at h
  split at h <;> cases h <;>
    simp only [VExp.eval, Exp.eval, Vector.getElem_replicate, VBin.eval, BitVec.toNat_ofNat, e]

theorem mask_lane {n : Nat} (hn : Full W n) (p : Bool) :
    mask (W / n) p = (if p then 1#1 else 0#1).signExtend (W / n) := by
  have h := lane_bits hn
  generalize W / n = k at h
  rcases h with rfl | rfl <;> cases p <;> decide

theorem mask_zero {n : Nat} (hn : Full W n) (c : BitVec 1) :
    c.signExtend (W / n) = 0 ↔ ¬ (c == 1#1) = true := by
  have h := lane_bits hn
  generalize W / n = k at h
  rcases h with rfl | rfl <;> revert c <;> decide

theorem splat_fits {k : Nat} {w : IntWidth} (h : Fits k w) (x : BitVec w.bits) :
    (if w = .i1 then 0 - x.setWidth 64 else x.setWidth 64).setWidth k = x.signExtend k := by
  by_cases e : w = .i1
  · subst e
    rcases h.1 with rfl | rfl <;> revert x <;> decide
  · obtain rfl := h.2.resolve_right e
    rw [ite_eq_right e]
    have : w.bits ≤ 64 := by rcases h.1 with h | h <;> omega
    exact (BitVec.setWidth_setWidth_of_le x this).trans ((BitVec.setWidth_eq x).trans (BitVec.signExtend_eq x).symm)

theorem splat_lane {n : Nat} {w : IntWidth} (h : shape W n w = true) (x : BitVec w.bits) :
    (if w = .i1 then 0 - x.setWidth 64 else x.setWidth 64).setWidth (W / n) = x.signExtend (W / n) :=
  splat_fits (shape_fits h) x

theorem kept_rep {n : Nat} {w : IntWidth} (hn : Full W n) (c : Vector (BitVec 1) n)
    (a : Vector (BitVec w.bits) n) : kept (W / n) (rep (w := .i1) c : BitVec W) (rep a) =
      (keptLanes c a).map (·.signExtend (W / n)) := by
  have h1 := lanes_count hn
  have h2 : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) (by simp)
  unfold keptLanes
  rw [kept, h1, h2, List.filterMap_map,
    List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun i => ?_)
  have hc : laneAt (W / n) (rep (w := .i1) c : BitVec W) i = (c[i]).signExtend (W / n) := rep_lane hn (w := .i1) c i.isLt
  simp only [Function.comp, rep_lane hn a i.isLt, hc]
  by_cases h : (c[i] == 1#1) = true
  · refine (ite_eq_right ((not_congr (mask_zero hn _)).2 fun h' => h' h)).trans ?_
    rw [ite_eq_left h]; rfl
  · refine (ite_eq_left ((mask_zero hn _).2 h)).trans ?_
    rw [ite_eq_right h]; rfl

theorem count_rep {n : Nat} (hn : Full W n) (c : Vector (BitVec 1) n) :
    ((List.range (W / (W / n))).countP fun i => laneAt (W / n) (rep (w := .i1) c : BitVec W) i != 0) = lanesSet c := by
  have h2 : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) (by simp)
  rw [lanesSet, lanes_count hn, h2, List.countP_map]
  refine congrArg (List.countP · _) (funext fun i => ?_)
  have hc : laneAt (W / n) (rep (w := .i1) c : BitVec W) i = (c[i]).signExtend (W / n) := rep_lane hn (w := .i1) c i.isLt
  have hz := mask_zero hn c[i]
  simp only [Function.comp, hc]
  cases h : c[i] == 1#1
  · exact bne_eq_false_iff_eq.2 (hz.2 (by simp only [h]; exact Bool.false_ne_true))
  · exact bne_iff_ne.2 fun e => hz.1 e h

/-! ## The effect of the code -/

/-- Code that sets any `tmp`, and `vtmp k` or later ones, and does not load. -/
inductive VPure (k : Nat) : VInstr → Prop
  | word {i : VInstr} (h : Pure 0 i) : VPure k i
  | vec {j : Nat} {r : VRhs VR} (h : k ≤ j) (hr : ∀ {W : Nat} rd wr (s : VSt W), r.Ok rd wr s) : VPure k (.vset (.vtmp j) r)

theorem VPure.mono {n m : Nat} {i : VInstr} (h : VPure m i) (hn : n ≤ m) : VPure n i := by
  cases h with
  | word h => exact .word h
  | vec h hr => exact .vec (Nat.le_trans hn h) hr

structure VTmp (k : Nat) (s t : VSt W) : Prop where
  x : ∀ r, (∀ j, r ≠ .tmp j) → t.x r = s.x r
  v : ∀ r, (∀ j, k ≤ j → r ≠ .vtmp j) → t.v r = s.v r
  m : t.m = s.m

theorem VTmp.refl (k : Nat) (s : VSt W) : VTmp k s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem VTmp.trans {k : Nat} {s t u : VSt W} (h : VTmp k s t) (h' : VTmp k t u) : VTmp k s u :=
  ⟨fun r hr => (h'.x r hr).trans (h.x r hr), fun r hr => (h'.v r hr).trans (h.v r hr), h'.m.trans h.m⟩

theorem vpure_tmp {k : Nat} : ∀ (is : List VInstr) (s : VSt W), (∀ i ∈ is, VPure k i) →
    VTmp k s (execL s is)
  | [], s, _ => .refl k s
  | i :: is, s, h => by
    refine VTmp.trans ?_ (vpure_tmp is (i.exec s) fun j hj => h j (by simp [hj]))
    cases h i (by simp) with
    | word h =>
      obtain ⟨_, _⟩ := h
      exact ⟨fun r hr => upd_ne _ _ (hr _), fun _ _ => rfl, rfl⟩
    | vec h' _ => exact ⟨fun _ _ => rfl, fun r hr => upd_ne _ _ (hr _ h'), rfl⟩

theorem vpure_runs {k : Nat} {rd wr : BitVec 64 → Prop} : ∀ (is : List VInstr) (s : VSt W),
    (∀ i ∈ is, VPure k i) → Runs rd wr (block is) s (execL s is)
  | [], _, _ => .skip
  | i :: is, s, h => by
    refine .seq (.ins ?_) (vpure_runs is (i.exec s) fun j hj => h j (by simp [hj]))
    cases h i (by simp) with
    | word h => obtain ⟨_, hr⟩ := h; exact hr _ _ _
    | vec _ hr => exact hr _ _ _

theorem Rel.vtmp {lv : Lv} {env : Env} {k : Nat} {s t : VSt W} (h : Rel lv env s) (ht : VTmp k s t) :
    Rel lv env t :=
  ⟨fun w i hw => (ht.x _ (by intro j; simp [nm])).trans (h.x w i hw),
    fun n w i => (ht.v _ (by simp)).trans (h.v n w i)⟩

/-- What is known of the code `is` for the vector `v` in register `r`: a variable or `vtmp k`. -/
structure VGood (k : Nat) (s : VSt W) (is : List VInstr) (r : VR) (v : BitVec W) : Prop where
  pure : ∀ i ∈ is, VPure k i
  val : (execL s is).v r = v
  low : ∀ j, r = .vtmp j → j = k

theorem VGood.tmp {k : Nat} {s : VSt W} {is : List VInstr} {r : VR} {v : BitVec W} (h : VGood k s is r v) :
    VTmp k s (execL s is) := vpure_tmp is s h.pure

/-- Code for one operand, then for a second one with later temporaries. -/
theorem VGood.pair {k m : Nat} {s : VSt W} {is js : List VInstr} {o p : VR} {x y : BitVec W}
    (h : VGood k s is o x) (hm : k < m) (h' : VGood m (execL s is) js p y) :
    (∀ i ∈ is ++ js, VPure k i) ∧ (execL s (is ++ js)).v o = x ∧ (execL s (is ++ js)).v p = y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_append]
    rintro i (hi | hi)
    · exact h.pure i hi
    · exact (h'.pure i hi).mono (by omega)
  · rw [execL_append, h'.tmp.v o (fun j hj e => absurd (h.low j e) (by omega)), h.val]
  · rw [execL_append, h'.val]

/-- One more instruction, which sets `vtmp k`. -/
theorem VGood.last {k : Nat} {s : VSt W} {is : List VInstr} {r : VRhs VR} {v : BitVec W}
    (hp : ∀ i ∈ is, VPure k i) (hr : ∀ {W : Nat} rd wr (s : VSt W), r.Ok rd wr s) (hv : r.eval (execL s is) = v) :
    VGood k s (is ++ [.vset (.vtmp k) r]) (.vtmp k) v := by
  refine ⟨?_, ?_, fun j h => by simpa using h.symm⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro i (hi | rfl)
    · exact hp i hi
    · exact .vec (Nat.le_refl k) hr
  · rw [execL_append]
    simp only [execL, Instr.exec, upd_same, hv]

theorem vexpSup_shape : {n : Nat} → {w : IntWidth} → (e : VExp n w) → vexpSup W e = true → shape W n w = true
  | _, _, .splat _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact h.1
  | _, _, .var _, h => h
  | _, _, .bin _ a _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape a h.1.1
  | _, _, .sel _ _ _ t _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape t h.1.2
  | n, _, .shuffle (m := m) _ a _, h => by
    simp only [vexpSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h⟩, _⟩, _⟩ := h
    exact vexpSup_shape a h
  | _, _, .compress _ v, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape v h.2

theorem lane_fits {n i : Nat} (hn : Full W n) (hi : i < n) : (i + 1) * (W / n) ≤ W :=
  Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

theorem rotation_spec {n s : Nat} {idx : List Nat} (h : rotation n idx = some s) (hn : 0 < n) :
    s < n ∧ ∀ i, i < n → maskAt idx n i = (s + i) % n := by
  unfold rotation at h
  split at h
  · next ha =>
    cases h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at ha
    refine ⟨?_, ha⟩
    rw [ha 0 hn]; exact Nat.mod_lt _ hn
  · cases h

theorem window_spec {n s : Nat} {idx : List Nat} (h : window n idx = some s) (hn : 0 < n) :
    ∀ i, i < n → maskAt idx n i = s + i ∧ s + i < 2 * n := by
  unfold window at h
  split at h
  · next ha =>
    cases h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at ha
    refine fun i hi => ⟨ha i hi, ?_⟩
    rw [← ha i hi]; exact Nat.mod_lt _ (by omega)
  · cases h

theorem zipOf_spec {n : Nat} {idx : List Nat} {hi : Bool} (h : zipOf n idx = some hi) :
    ∀ i, i < n → maskAt idx n i = i / 2 + (if hi then n / 2 else 0) + if i % 2 = 0 then 0 else n := by
  have := List.find?_some h
  simpa only [List.all_eq_true, List.mem_range, beq_iff_eq] using this

/-- Lane `j` of two vectors, one after the other. -/
theorem append_getD {α : Type} {n : Nat} (a b : Vector α n) (z : α) {j : Nat} (hj : j < 2 * n) :
    (a ++ b).toArray.getD j z = if h : j < n then a[j] else b[j - n]'(by omega) := by
  have : j < n + n := by omega
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem this,
    Option.getD_some, Vector.getElem_append]

theorem isMask_spec {n : Nat} {w : IntWidth} {t e : VExp n w} (h : isMask t e = true) (env : Env) :
    w = .i1 ∧ ∀ i (hi : i < n), ((t.eval env)[i]).toNat = 1 ∧ ((e.eval env)[i]).toNat = 0 := by
  unfold isMask at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, fun i hi => by simp [VExp.eval, Exp.eval, IntWidth.bits]⟩
  · cases h

theorem compVExp_spec (lv : Lv) (env : Env) : {n : Nat} → {w : IntWidth} → (e : VExp n w) →
    vexpSup W e = true → ∀ (k : Nat) (s : VSt W), Rel lv env s →
      VGood k s (compVExp W lv e k).1 (compVExp W lv e k).2 (rep (e.eval env))
  | n, w, .splat e, h, k, s, hr => by
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes h.1
    obtain ⟨g, _⟩ := compOpd_spec lv env e h.2 0 s hr
    have hp : ∀ i ∈ (compOpd lv e 0).1, VPure k i := fun i hi => .word (g.pure i hi)
    have hl := splat_lane h.1 (e.eval env)
    simp only [compVExp]
    split
    · next hw =>
      rw [ite_eq_left hw] at hl
      rw [show ∀ a b : VInstr, (compOpd lv e 0).1 ++ [a, b] = ((compOpd lv e 0).1 ++ [a]) ++ [b] by simp]
      refine VGood.last ?_ (fun _ _ _ => trivial) ?_
      · simp only [List.mem_append, List.mem_singleton]
        rintro i (hi | rfl)
        · exact hp i hi
        · exact .word ⟨Nat.le_refl 0, fun _ _ _ => trivial⟩
      · rw [execL_append]
        simp only [execL, Instr.exec, VRhs.eval, Opd.eval_reg, upd_same, Rhs.eval, BinOp.eval, g.val]
        exact vec_rep hn fun i hi => by simpa [VExp.eval, Opd.eval] using hl
    · next hw =>
      rw [ite_eq_right hw] at hl
      refine VGood.last hp (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, g.val]
      exact vec_rep hn fun i hi => by simpa [VExp.eval] using hl
  | n, w, .var i, h, k, s, hr => ⟨by simp [compVExp], hr.v n w i, by simp [compVExp]⟩
  | n, w, .bin op a b, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env a h.1.1 k s hr
    simp only [compVExp]
    split
    · next c hc =>
      refine VGood.last ga.pure (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, ga.val]
      refine vec_rep hn fun i hi => ?_
      have hw : W / n = w.bits := by
        have h2 := h.2
        unfold shiftBy at hc
        split at hc <;> first
          | (cases hc; done)
          | cases e : wide W n w
            · rw [e, Bool.and_false] at h2; exact absurd h2 (by decide)
            · exact wide_width e
      rw [rep_lane hn _ hi]
      simp only [VExp.eval, Vector.getElem_zipWith, shiftBy_eval hc env hi]
      generalize W / n = q at hw
      subst hw
      exact (congrArg (op.eval · _) (BitVec.signExtend_eq _)).trans (BitVec.signExtend_eq _).symm
    · have gb := compVExp_spec lv env b h.1.2 (k + 1) _ (hr.vtmp ga.tmp)
      obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
      rw [← List.append_assoc]
      refine VGood.last hp (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, ea, eb]
      refine vec_rep hn fun i hi => ?_
      rw [rep_lane hn _ hi, rep_lane hn _ hi, bin_lane hs h.2]
      simp [VExp.eval]
  | n, w, .sel (w' := w') op a b t e, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hs' := vexpSup_shape a h1
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env a h1 k s hr
    have gb := compVExp_spec lv env b h2 (k + 1) _ (hr.vtmp ga.tmp)
    obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
    have gc := VGood.last (s := s) (r := .cmp (W / n) op (compVExp W lv a k).2 (compVExp W lv b (k + 1)).2) hp
      (fun _ _ _ => trivial) rfl
    simp only [VRhs.eval, ea, eb] at gc
    have lane : ∀ i (hi : i < n), laneAt (W / n) (vec (W / n) fun i => mask (W / n)
        (op.eval (laneAt (W / n) (rep (a.eval env) : BitVec W) i) (laneAt (W / n) (rep (b.eval env) : BitVec W) i)) :
          BitVec W) i =
        mask (W / n) (op.eval (a.eval env)[i] (b.eval env)[i]) := by
      intro i hi
      rw [laneAt_vec _ (lane_fits hn hi), rep_lane hn _ hi, rep_lane hn _ hi, cmp_lane hs']
    simp only [compVExp]
    split
    · next hm =>
      obtain ⟨rfl, ho⟩ := isMask_spec hm env
      rw [← List.append_assoc]
      rw [show (rep (VExp.eval env (.sel op a b t e)) : BitVec W) = _ from (eq_rep hn fun i hi => ?_).symm]
      · exact gc
      · rw [lane i hi, mask_lane hn]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [VExp.eval, Vector.getElem_ofFn, Fin.getElem_fin]
        cases op.eval (a.eval env)[i] (b.eval env)[i]
        · exact (ho i hi).2.symm
        · exact (ho i hi).1.symm
    · have hrc := hr.vtmp gc.tmp
      have up := lt_above W k
      have gt := compVExp_spec lv env t h3 (above W k) _ hrc
      have ge := compVExp_spec lv env e h4 (above W k + 1) _ (hrc.vtmp gt.tmp)
      obtain ⟨hq, et, ee⟩ := gt.pair (Nat.lt_succ_self _) ge
      have ec : ∀ q : VSt W, (execL q ((compVExp W lv t (above W k)).1 ++ (compVExp W lv e (above W k + 1)).1)).v (.vtmp k) =
          q.v (.vtmp k) := fun q => (vpure_tmp _ q hq).v _ fun j hj => by
        simp only [ne_eq, VR.vtmp.injEq]; omega
      have hv := gc.val
      rw [show ∀ (c : VInstr) (z : List VInstr), (compVExp W lv a k).1 ++ ((compVExp W lv b (k + 1)).1 ++ c ::
          ((compVExp W lv t (above W k)).1 ++ ((compVExp W lv e (above W k + 1)).1 ++ z))) =
          (((compVExp W lv a k).1 ++ (compVExp W lv b (k + 1)).1 ++ [c]) ++
            ((compVExp W lv t (above W k)).1 ++ (compVExp W lv e (above W k + 1)).1)) ++ z by simp]
      refine VGood.last ?_ (fun _ _ _ => trivial) ?_
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · exact gc.pure i hi
        · exact (hq i hi).mono (by omega)
      · rw [execL_append]
        simp only [VRhs.eval, et, ee, ec, hv]
        refine eq_rep hn fun i hi => ?_
        rw [blend_lane (lane_fits hn hi) _ _ _ (lane i hi), rep_lane hn _ hi, rep_lane hn _ hi]
        simp only [VExp.eval, Vector.getElem_ofFn, Fin.getElem_fin]
        cases op.eval (a.eval env)[i] (b.eval env)[i] <;> rfl
  | n, w, .shuffle (m := m) idx a b, h, k, s, hr => by
    simp only [vexpSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    have hn := shape_lanes (vexpSup_shape a h1)
    have hpos : 0 < m := by
      refine Nat.pos_of_ne_zero fun e => ?_
      have := lane_bits hn
      rw [e, Nat.div_zero] at this
      omega
    have h8 : 8 ∣ W / m := by rcases lane_bits hn with h | h <;> rw [h] <;> decide
    have ga := compVExp_spec lv env a h1 k s hr
    simp only [compVExp]
    split
    · next s0 hrot =>
      obtain ⟨hlt, hi0⟩ := rotation_spec hrot hpos
      refine VGood.last ga.pure (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, ga.val]
      refine eq_rep hn fun i hi => ?_
      rw [ext_lane (lanes_full hn) h8 hi]
      simp only [VExp.eval, Vector.getElem_ofFn]
      have hy : (s0 + i) % m < m := Nat.mod_lt _ hpos
      rw [hi0 i hi, append_getD _ _ _ (by omega)]
      simp only [hy, dite_true]
      split
      · next hh => rw [rep_lane hn _ hh]; simp only [Nat.mod_eq_of_lt hh]
      · next hh =>
        rw [rep_lane hn _ (by omega)]
        simp only [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hh), Nat.mod_eq_of_lt (show s0 + i - m < m by omega)]
    · next hrot =>
      rw [hrot] at h3
      simp only [Option.isSome_none, Bool.false_or, Bool.or_eq_true, Option.isSome_iff_exists] at h3
      have gb := compVExp_spec lv env b h2 (k + 1) _ (hr.vtmp ga.tmp)
      obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
      rw [← List.append_assoc]
      refine VGood.last hp (fun _ _ _ => by unfold merge; split <;> trivial) ?_
      cases hw : window m idx with
      | none =>
        obtain ⟨hz, h3⟩ : ∃ hz, zipOf m idx = some hz := by simpa [hw] using h3
        have hi0 := zipOf_spec h3
        simp only [merge, hw, h3, VRhs.eval, ea, eb]
        refine vec_rep hn fun i hi => ?_
        have hm : W / (W / m) = m := lanes_count hn
        have hl : i / 2 + (if hz = true then m / 2 else 0) < m := by split <;> omega
        simp only [VExp.eval, Vector.getElem_ofFn, hm, hi0 i hi]
        by_cases h0 : i % 2 = 0
        · rw [ite_eq_left h0, ite_eq_left h0, rep_lane hn _ hl, append_getD _ _ _ (by omega)]
          simp only [Nat.add_zero, hl, dite_true]
        · rw [ite_eq_right h0, ite_eq_right h0, rep_lane hn _ hl, append_getD _ _ _ (by omega)]
          simp only [show ¬ i / 2 + (if hz = true then m / 2 else 0) + m < m by omega, dite_false, Nat.add_sub_cancel]
      | some s0 =>
      have hi0 := window_spec hw hpos
      simp only [merge, hw, VRhs.eval, ea, eb, Option.getD_some]
      refine eq_rep hn fun i hi => ?_
      obtain ⟨hx, hy⟩ := hi0 i hi
      rw [ext_lane (lanes_full hn) h8 hi]
      simp only [VExp.eval, Vector.getElem_ofFn]
      rw [hx, append_getD _ _ _ hy]
      split
      · next hh => rw [rep_lane hn _ hh]
      · next hh => rw [rep_lane hn _ (by omega)]
  | n, w, .compress c v, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env c h.1 k s hr
    have gb := compVExp_spec lv env v h.2 (k + 1) _ (hr.vtmp ga.tmp)
    obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
    simp only [compVExp]
    rw [← List.append_assoc]
    refine VGood.last hp (fun _ _ _ => trivial) ?_
    simp only [VRhs.eval, ea, eb]
    have hk : kept (W / n) (rep (c.eval env) : BitVec W) (rep (v.eval env)) = _ := kept_rep hn (c.eval env) (v.eval env)
    rw [hk]
    refine vec_rep hn fun i hi => ?_
    simp only [VExp.eval, pack, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (keptLanes (c.eval env) (v.eval env))[i]?
    · simp [BitVec.signExtend]
    · rfl

end LeanNative.Loop.Mach
