import X86Lower.OpProof

/-!
# What the vector instructions do
-/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {s t u : St} {P Q : St → Prop} {is js : Items} {L : Length} {d a b : VReg} {k n : Nat} {W : Nat}

/-! ## Lanes of the model and of `Mach` -/

theorem lane_eq (k : Nat) (v : Bits W) (i : Nat) : Bits.lane v k i = Mach.laneAt k v i := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [getLsbD_lane]
  show _ = (BitVec.extractLsb' _ _ _).getLsbD j
  rw [BitVec.getLsbD_extractLsb', Nat.mul_comm]

theorem len_lanes (h : k = 32 ∨ k = 64) : 0 < k ∧ L.bits / k * k = L.bits ∧ L.bits / k ≤ 16 := by
  rcases h with rfl | rfl <;> cases L <;> decide

theorem ofLanes_eq (h : k = 32 ∨ k = 64) (f : Nat → Bits k) : Bits.ofLanes L.bits k f = vec k f := by
  have ⟨pos, whole, _⟩ := len_lanes (L := L) h
  refine Mach.lanes_ext whole fun i hi => ?_
  rw [← lane_eq, lane_ofLanes pos hi]
  refine (laneAt_vec f ?_).symm
  exact Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)

theorem filter_map {α β : Type} (p : α → Bool) (f : α → β) (l : List α) :
    (l.filter p).map f = l.filterMap fun i => if p i then some (f i) else none := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih]

theorem compress_eq (h : k = 32 ∨ k = 64) (c v : Bits L.bits) (p : Nat → Bool)
    (hp : ∀ i, i < L.bits / k → p i = !(Mach.laneAt k c i == 0)) :
    compressLanes k ((List.range (L.bits / k)).filter p) (0#L.bits) v = vec k fun i => (kept k c v).getD i 0 := by
  have ⟨pos, _, _⟩ := len_lanes (L := L) h
  have e : ((List.range (L.bits / k)).filter p).map (v.lane k) = kept k c v := by
    rw [filter_map, kept]
    have go : ∀ l : List Nat, (∀ i ∈ l, i < L.bits / k) → (l.filterMap fun i => if p i then some (v.lane k i) else none) =
        l.filterMap fun i => if Mach.laneAt k c i = 0 then none else some (Mach.laneAt k v i) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.filterMap_cons, List.filterMap_cons, ih fun j m => hl j (.tail _ m), hp i (hl i (.head _)), lane_eq]
        by_cases z : Mach.laneAt k c i = 0 <;> simp [z]
    exact go _ fun i => List.mem_range.1
  rw [compressLanes_zero pos, e]
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [getLsbD_ofList pos lt, vec_bit]
  simp only [lt, decide_true, Bool.true_and]; rfl

/-- What the instructions leave in the low bits. -/
theorem low_zext (y : BitVec L.bits) : (Bits.zext 512 y).setWidth L.bits = y := by
  have := (Vec.length_bits (length := L) (lane := .b32)).1
  exact (BitVec.setWidth_setWidth_of_le _ this).trans (BitVec.setWidth_eq _)

/-! ## Rules -/

/-- An instruction that puts `y` into `d`. -/
theorem vec_ex {i : X86.Instr} {y : Bits 512} (avx : Avx512 C.h) (g : C.Good s.mem)
    (h : ∀ (e : WpEnv) x a Q, Avx512 e.config → a.int.gpr = s.gpr → a.vec = s.vec → a.mask = s.mask →
      Q (Vec.Registers.setVec a d y) x.mem → Vec.Computes e i a x Q) :
    Ex C i s fun t => t = { s with vec := s.vec.set d y } := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ g, ?_⟩
  rintro next m rfl onFault env saved e _ _
  exact h e _ _ _ avx rfl rfl rfl ⟨{ s with vec := s.vec.set d y }, rfl, rfl, g, rfl⟩

theorem vmov_ex (avx : Avx512 C.h) (g : C.Good s.mem) : Ex C (vmovI L d a) s fun t =>
    t = { s with vec := s.vec.set d (Bits.zext 512 ((s.vec.get a).setWidth L.bits)) } := by
  refine vec_ex avx g fun e x a' Q avx _ h2 _ k => ?_
  rw [← h2] at k
  rintro r o rfl
  exact .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (Vec.writes avx o rfl k))))

theorem vsplat_ex {g : Gpr} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vsplatI L k d g) s fun t =>
      t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun _ => (s.gpr.get g).setWidth k : BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx h1 _ _ q => ?_
  refine Vec.broadcastGpr_rule avx ?_
  rw [h1]
  refine Eq.mpr ?_ q
  congr 3
  rcases hk with rfl | rfl
  · exact ofLanes_eq (.inl rfl) _
  · exact ofLanes_eq (.inr rfl) _

theorem vbin_ex {op : PackedOp} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vbinI L op k d a b) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i =>
      op.apply (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) (Mach.laneAt k ((s.vec.get b).setWidth L.bits) i) :
        BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ h2 _ q => ?_
  refine Vec.binary_rule avx ?_
  rw [h2]
  refine Eq.mpr ?_ q
  congr 3
  simp only [← lane_eq]
  rcases hk with rfl | rfl
  · exact ofLanes_eq (.inl rfl) _
  · exact ofLanes_eq (.inr rfl) _

theorem vshift_ex {op : ShiftOp} (hk : k = 32 ∨ k = 64) (hn : n < k) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vshiftI L op k d a n) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i =>
      op.apply (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) n : BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ h2 _ q => ?_
  rw [← h2] at q
  rintro r o rfl
  have en : (BitVec.ofNat 8 n).toNat = n := Nat.mod_eq_of_lt (by rcases hk with rfl | rfl <;> omega)
  rcases hk with rfl | rfl
  all_goals
    refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
      (.bind (.done rfl (Vec.writes avx o rfl (Eq.mpr ?_ q)))))))))))
    congr 3
    simp only [← lane_eq]
    refine Eq.trans ?_ (ofLanes_eq (by simp) _)
    simp only [mapLanes, en]
    show Bits.ofLanes L.bits _ (fun i => ShiftOp.apply (Bits.lane
      (Bits.zext L.bits (Bits.zext L.bits ((Vec.registers r.user).vec.get a))) _ i) n op) = _
    rw [zext_self]
    rfl

theorem vfill_ex (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vfillI L k d) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i =>
      Mach.mask k ((s.mask.get ⟨1#3⟩).getLsbD i) : BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ _ h3 q => ?_
  rw [← h3] at q
  rintro r o rfl
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl
    (.done (writeVec_eq nofun (avx.wide o))
      ⟨rfl, (Vec.registers r.user).setVec d (Bits.zext 512 (Bits.ofLanes L.bits (sizeK k).bits fun i =>
        filled (sizeK k).bits ((r.mask.get ⟨1#3⟩).getLsbD i))), rfl, Eq.mpr ?_ q⟩))))
  congr 3
  rcases hk with rfl | rfl
  · exact ofLanes_eq (.inl rfl) _
  · exact ofLanes_eq (.inr rfl) _

theorem align_eq (n : Nat) (u v : BitVec W) : alignRight n u v = ((u ++ v) >>> n).setWidth W := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [alignRight, getLsbD_slice]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

theorem valign_ex (hn : n % 4 = 0) (hl : n < L.bits / 8) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (valignI L d a b (n / 4)) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512
      ((((s.vec.get b).setWidth L.bits ++ (s.vec.get a).setWidth L.bits) >>> (8 * n)).setWidth L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ h2 _ q => ?_
  rw [← h2] at q
  rintro r o rfl
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (Vec.writes avx o rfl (Eq.mpr ?_ q)))))))))
  have e : 32 * (n / 4 % 2 ^ 8) % L.bits = 8 * n := by
    cases L <;> simp only [Length.bits] at hl ⊢ <;> omega
  congr 3
  refine Eq.trans (b := alignRight (32 * (n / 4 % 2 ^ 8) % L.bits) (Bits.zext L.bits ((Vec.registers r.user).vec.get b))
    (Bits.zext L.bits (Bits.zext L.bits ((Vec.registers r.user).vec.get a)))) rfl ?_
  rw [e, zext_self]; exact align_eq _ _ _

theorem vcompress_ex (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) {c : BitVec L.bits}
    (hc : ∀ i, i < L.bits / k → (s.mask.get ⟨1#3⟩).getLsbD i = !(Mach.laneAt k c i == 0)) :
    Ex C (vcompressI L k d a) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i =>
      (kept k c ((s.vec.get a).setWidth L.bits)).getD i 0 : BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ h2 h3 q => ?_
  refine Vec.compress_rule avx ?_
  rw [h2, h3]
  refine Eq.mpr ?_ q
  congr 3
  rcases hk with rfl | rfl
  · exact compress_eq (.inl rfl) _ _ _ hc
  · exact compress_eq (.inr rfl) _ _ _ hc

/-- A masked write: the lanes with a one in the mask are those of `y`, the others stay. -/
theorem merge_eq {r : Regs} {env} {lane : Size} {m : Writemask} {y : Bits L.bits} (hk : lane.bits = 32 ∨ lane.bits = 64)
    (wide : r.xcr0.zmmHi256 = true) :
    writeLanes ⟨.evex, L, lane, .merge m⟩ d y env r = .ret ((), setVReg r d (Bits.zext 512 (vec lane.bits fun i =>
      if (r.mask.get m.reg).bit i then Mach.laneAt lane.bits y i else Mach.laneAt lane.bits ((r.vec.get d).setWidth L.bits) i : BitVec L.bits))) := by
  have ⟨pos, whole, _⟩ := len_lanes (L := L) hk
  have big : max L.bits 128 = L.bits := by cases L <;> rfl
  have e : Bits.zext (max L.bits 128) (setLanes (Bits.zext L.bits (r.vec.get d)) (((List.range (L.bits / lane.bits)).filter (r.mask.get m.reg).bit).map
      fun i => (i, y.lane lane.bits i))) = Bits.zext (max L.bits 128) (vec lane.bits fun i =>
      if (r.mask.get m.reg).bit i then Mach.laneAt lane.bits y i else Mach.laneAt lane.bits ((r.vec.get d).setWidth L.bits) i : BitVec L.bits) := by
    congr 1
    refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
    have hi : i / lane.bits < L.bits / lane.bits := Nat.div_lt_div_of_lt_of_dvd ⟨_, (Nat.mul_comm .. ▸ whole).symm⟩ lt
    rw [getLsbD_setLanes _ _ pos, vec_bit]
    simp only [List.mem_filter, List.mem_range, hi, true_and, lt, decide_true, Bool.true_and]
    split
    · exact (laneAt_bit _ y i pos).symm
    · exact (laneAt_bit _ ((r.vec.get d).setWidth L.bits) i pos).symm
  show writeVec .evex d (Bits.zext (max L.bits 128) (setLanes (Bits.zext L.bits (r.vec.get d))
    (((List.range (L.bits / lane.bits)).filter (r.mask.get m.reg).bit).map fun i => (i, y.lane lane.bits i)))) env r = _
  rw [e, writeVec_eq (encoding := .evex) nofun wide]
  congr 3
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  simp only [Bits.zext, BitVec.getLsbD_setWidth]
  by_cases inside : i < L.bits
  · simp [show i < max L.bits 128 by omega]
  · simp [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt inside)]

theorem vbinm_ex {op : PackedOp} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) {p : Nat → Bool}
    (hp : ∀ i, i < L.bits / k → (s.mask.get ⟨1#3⟩).getLsbD i = p i) :
    Ex C (vbinmI L op k d a b) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i => if p i then
      op.apply (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) (Mach.laneAt k ((s.vec.get b).setWidth L.bits) i)
        else Mach.laneAt k ((s.vec.get d).setWidth L.bits) i : BitVec L.bits)) } := by
  have sz : (sizeK k).bits = k := by rcases hk with rfl | rfl <;> rfl
  have ⟨_, whole, _⟩ := len_lanes (L := L) hk
  have key : (vec k fun i => if (s.mask.get Writemask.k1.reg).bit i then
      Mach.laneAt k (Bits.ofLanes L.bits k fun i => op.apply (Bits.lane ((s.vec.get a).setWidth L.bits) k i) (Bits.lane ((s.vec.get b).setWidth L.bits) k i)) i
        else Mach.laneAt k ((s.vec.get d).setWidth L.bits) i : BitVec L.bits) = (vec k fun i => if p i then
      op.apply (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) (Mach.laneAt k ((s.vec.get b).setWidth L.bits) i)
        else Mach.laneAt k ((s.vec.get d).setWidth L.bits) i : BitVec L.bits) := by
    refine vec_congr whole fun i hi => ?_
    have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
    rw [show (s.mask.get Writemask.k1.reg).bit i = p i from hp i hi, ofLanes_eq hk, laneAt_vec _ fits, lane_eq, lane_eq]
  refine vec_ex avx gd fun e x a' Q avx _ h2 h3 q => ?_
  rw [← key, ← h2, ← h3] at q
  rintro r o rfl
  have m := fun env => merge_eq (env := env) (L := L) (d := d) (r := r) (lane := sizeK k) (m := .k1)
    (y := zipLanes (sizeK k).bits (fun a b => op.apply a b) (Bits.zext L.bits ((Vec.registers r.user).vec.get a))
      (Bits.zext L.bits (Bits.zext L.bits ((Vec.registers r.user).vec.get b)))) (by rw [sz]; exact hk) (avx.wide o)
  generalize hy : (Bits.zext 512 (vec (sizeK k).bits _ : BitVec L.bits)) = y at m
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (.done (a := ()) (r' := setVReg r d y) ?_ ⟨rfl, (Vec.registers r.user).setVec d y, rfl, Eq.mpr ?_ q⟩))))))))
  · exact m _
  rw [← hy, zext_self]
  congr 3
  rcases hk with rfl | rfl <;> rfl

/-- VPBLENDMD and VPBLENDMQ. -/
theorem blend_rule {e : WpEnv} {x : InstrState} {r : Vec.Registers} {Q : Vec.Registers → Contents → Prop}
    (avx : Avx512 e.config) {lane : Lane} {m : Writemask}
    (q : Q (r.setVec d (Bits.zext 512 (blendLanes lane.bits
      ((List.range (L.bits / lane.bits)).filter (r.mask.get m.reg).bit).contains
      (Bits.zext L.bits (r.vec.get a)) (Bits.zext L.bits (r.vec.get b))))) x.mem) :
    Vec.Computes e (.simdShuffle (.vblendm lane (.evex L (.merge m) d a (.reg b)))) r x Q := by
  rintro r o rfl
  exact .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (.done (writeVec_eq nofun (avx.wide o)) ⟨rfl, _, rfl, q⟩))))))))

theorem vblend_ex (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) {p : Nat → Bool}
    (hp : ∀ i, i < L.bits / k → (s.mask.get ⟨1#3⟩).getLsbD i = p i) :
    Ex C (vblendI L k d a b) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512 (vec k fun i =>
      if p i then Mach.laneAt k ((s.vec.get b).setWidth L.bits) i else Mach.laneAt k ((s.vec.get a).setWidth L.bits) i :
        BitVec L.bits)) } := by
  refine vec_ex avx gd fun e x a' Q avx _ h2 h3 q => ?_
  refine blend_rule avx ?_
  rw [h2, h3]
  refine Eq.mpr ?_ q
  congr 3
  have ⟨_, whole, _⟩ := len_lanes (L := L) hk
  have sz : (laneK k).bits = k := by rcases hk with rfl | rfl <;> rfl
  rw [sz, blendLanes, ofLanes_eq hk]
  refine Mach.lanes_ext whole fun i hi => ?_
  have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
  rw [laneAt_vec _ fits, laneAt_vec _ fits, lane_eq]
  have c : ((List.range (L.bits / k)).filter (s.mask.get Writemask.k1.reg).bit).contains i = p i := by
    rw [← hp i hi, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_range]
    exact ⟨(·.2), (⟨hi, ·⟩)⟩
  rw [c]
  cases p i <;> rfl

theorem pred_holds (op : Test) (x y : BitVec k) : IntPredicate.holds x y (pred op) = op.eval x y := by
  rcases op with (_ | _ | _ | _ | _ | _) | _ | _ <;> rfl

/-- The whole mask of a comparison: there is nothing above the lanes. -/
theorem vcmp_all {p : IntPredicate} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vcmpI L p k a b) s fun t => ∃ m, t = { s with mask := m } ∧ ∀ i, (m.get ⟨1#3⟩).getLsbD i = (decide (i < L.bits / k) &&
      p.holds (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) (Mach.laneAt k ((s.vec.get b).setWidth L.bits) i)) := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ gd, ?_⟩
  rintro next m rfl onFault env saved e _ _
  refine Vec.compare_rule avx ⟨{ s with mask := s.mask.set ⟨1#3⟩ (Bits.ofFlags 64
    ((List.range (L.bits / (sizeK k).bits)).map fun i => (i, p.holds ((Bits.zext L.bits (s.vec.get a)).lane (sizeK k).bits i)
      ((Bits.zext L.bits (s.vec.get b)).lane (sizeK k).bits i)))) }, rfl, rfl, gd, _, rfl, fun i => ?_⟩
  have ⟨_, _, small⟩ := len_lanes (L := L) hk
  have sz : (sizeK k).bits = k := by rcases hk with rfl | rfl <;> rfl
  rw [Table.get_set', ite_eq_left rfl, getLsbD_ofFlags fun i => p.holds _ _]
  simp only [sz, List.mem_range]
  by_cases hi : i < L.bits / k
  · simp only [hi, show i < 64 by omega, decide_true, Bool.true_and]
    rcases hk with rfl | rfl <;> simp only [← lane_eq] <;> rfl
  · simp only [hi, decide_false, Bool.and_false, Bool.false_and]

theorem vcmp_ex {p : IntPredicate} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vcmpI L p k a b) s fun t => ∃ m, t = { s with mask := m } ∧ ∀ i, i < L.bits / k → (m.get ⟨1#3⟩).getLsbD i =
      p.holds (Mach.laneAt k ((s.vec.get a).setWidth L.bits) i) (Mach.laneAt k ((s.vec.get b).setWidth L.bits) i) :=
  (vcmp_all hk avx gd).mono fun _ ⟨m, e, h⟩ => ⟨m, e, fun i hi => by rw [h i, decide_eq_true hi, Bool.true_and]⟩

theorem kmov_ex {g : Gpr} (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (kmovI g) s fun t => t = s.set g (((s.mask.get ⟨1#3⟩).setWidth 16).setWidth 64) := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ gd, ?_⟩
  rintro next m rfl onFault env saved e _ _ r o h
  have h2 : r.mask = s.mask := congrArg Vec.Registers.mask h
  have q : ∀ y, y = ((s.mask.get ⟨1#3⟩).setWidth 16).setWidth 64 →
    ∃ t : St, { Vec.registers r.user with int := (Vec.registers r.user).int.set g y } = t.at next ∧ s.mem = t.mem ∧
      C.Good t.mem ∧ t = s.set g (((s.mask.get ⟨1#3⟩).setWidth 16).setWidth 64) := by
    rw [h]; exact fun y e => ⟨s.set g y, rfl, rfl, gd, by rw [e]⟩
  exact .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.done rfl
    ⟨rfl, _, rfl, q (Bits.zext 64 (Bits.zext 16 (r.mask.get ⟨1#3⟩))) (by rw [h2]; rfl)⟩))))

theorem vlow_ex {g : Gpr} (hk : k = 32 ∨ k = 64) (avx : Avx512 C.h) (gd : C.Good s.mem) :
    Ex C (vlowI k g a) s fun t => t = s.set g ((Mach.laneAt k ((s.vec.get a).setWidth L.bits) 0).setWidth 64) := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ gd, ?_⟩
  rintro next m rfl onFault env saved e _ _ r o h
  have q : ∀ y, y = (Mach.laneAt k ((s.vec.get a).setWidth L.bits) 0).setWidth 64 →
    ∃ t : St, { Vec.registers r.user with int := (Vec.registers r.user).int.set g y } = t.at next ∧ s.mem = t.mem ∧
      C.Good t.mem ∧ t = s.set g ((Mach.laneAt k ((s.vec.get a).setWidth L.bits) 0).setWidth 64) := by
    rw [h]; exact fun y e => ⟨s.set g y, rfl, rfl, gd, by rw [e]⟩
  have h2 : r.vec = s.vec := congrArg Vec.Registers.vec h
  have low : ∀ {n}, n = 32 ∨ n = 64 → Bits.zext n (r.vec.get a) = Mach.laneAt n ((s.vec.get a).setWidth L.bits) 0 := by
    intro n hn
    have : n ≤ L.bits := by rcases hn with rfl | rfl <;> cases L <;> decide
    rw [h2]
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    show (BitVec.setWidth _ _).getLsbD _ = (BitVec.extractLsb' _ _ _).getLsbD _
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_mul,
      Nat.zero_add, show j < L.bits by omega]
  rcases hk with rfl | rfl
  · refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl ?_)))
    exact ⟨rfl, _, rfl, q (Bits.zext 64 (Bits.zext 32 (r.vec.get a))) (by rw [low (.inl rfl)]; rfl)⟩
  · refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl ?_)))
    exact ⟨rfl, _, rfl, q (Bits.zext 64 (Bits.zext 64 (r.vec.get a))) (by rw [low (.inr rfl)]; rfl)⟩

/-! ## Memory -/

theorem vload_ex {b : Gpr} {x : Option (Gpr × Scale)} {c : U64} (avx : Avx512 C.h)
    (ok : Span (fun p => C.rd p ∨ C.wr p) (adrOf s.gpr b x c) (L.bits / 8)) (g : C.Good s.mem) :
    Ex C (vloadI L d (adr b x c)) s fun t => t = { s with vec := s.vec.set d (Bits.zext 512
      (BitVec.ofNat L.bits (rdN (C.flat s.mem) (adrOf s.gpr b x c) (L.bits / 8)))) } := by
  have ⟨pos, whole⟩ : 0 < L.bits / 8 ∧ 8 * (L.bits / 8) = L.bits := by cases L <;> decide
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ g, ?_⟩
  rintro next m rfl onFault env saved e plain rs
  have low : (adrOf s.gpr b x c).toNat + L.bits / 8 ≤ 2 ^ 47 := by
    obtain ⟨k, e⟩ : ∃ k, L.bits / 8 = k + 1 := ⟨L.bits / 8 - 1, by omega⟩
    rw [e] at ok ⊢
    exact span_low C.user ok
  have lt := rdN_lt (C.flat s.mem) (L.bits / 8) (adrOf s.gpr b x c)
  refine Vec.load_rule avx (v := BitVec.ofNat L.bits (rdN (C.flat s.mem) (adrOf s.gpr b x c) (L.bits / 8))) plain
    (fun y h1 h2 => rs y h1 h2) (fun r h => adr_starts r (congrArg (·.int.gpr) h)) low ?_
    ⟨{ s with vec := s.vec.set d _ }, rfl, rfl, g, rfl⟩
  rw [toBytes_eq]
  show PointsTo _ _ _ _ _ (bytesOf _ (BitVec.ofNat _ _).toNat)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rwa [whole] at lt)]
  exact C.readable _ _ _ ok

theorem vstore_ex {b : Gpr} {x : Option (Gpr × Scale)} {c : U64} (avx : Avx512 C.h)
    (ok : Span C.wr (adrOf s.gpr b x c) (L.bits / 8)) (gd : C.Good s.mem) :
    Ex C (vstoreI L (adr b x c) d) s
      (Stored C s (adrOf s.gpr b x c) (L.bits / 8) ((s.vec.get d).setWidth L.bits).toNat) := by
  have pos : 0 < L.bits / 8 := by cases L <;> decide
  refine store_any pos ok (fun e y b' old Q hb hv hc _ plain apart low room size part rs k => ?_) gd
  have same : bytesOf (L.bits / 8) ((s.vec.get d).setWidth L.bits).toNat =
      Bits.toBytes (Bits.zext L.bits (b'.vec.get d)) := by
    rw [toBytes_eq, hv]; rfl
  rw [same] at part rs k
  exact Vec.store_rule (hc ▸ avx) plain apart _ rfl (fun r h => adr_starts r (by rw [← hb, ← h]; rfl)) low room size part rs k

end X86Lower
