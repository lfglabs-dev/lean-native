import X86Lower.Sim
import X86Lower.VecOp

/-!
# One operation on vectors

`vset L d r` puts the value of `r` into `V d`, and `lane` a lane into a word register.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {L : Length} {t : MSt L.bits Nat} {s u v : St} {is js : Items} {k n d a b : Nat}

theorem okK_or (h : okK k = true) : k = 32 ∨ k = 64 := by simpa [okK] using h

theorem packed_eval {op : VBin} (h : (packed op).isSome = true) (x y : BitVec k) :
    ((packed op).getD .pand).apply x y = op.eval x y := by
  cases op <;> first | rfl | cases h | skip
  all_goals
    show (if (_ : Bool) then _ else _) = if (_ : Bool) then _ else _
    congr 2
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def]
    show decide ((x.toNat : Int) < y.toNat) = true ↔ _
    rw [decide_eq_true_eq, Int.ofNat_lt]

theorem shift_eval {op : VBin} (h : (shiftOp op).isSome = true) (x : BitVec k) {c : Nat} (hc : c < k) :
    ((shiftOp op).getD .shl).apply x c = op.eval x (BitVec.ofNat k c) := by
  have e : c % 2 ^ k % k = c := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hc Nat.lt_two_pow_self), Nat.mod_eq_of_lt hc]
  cases op <;> first
    | (cases h; done)
    | (simp only [shiftOp, Option.getD_some, ShiftOp.apply, VBin.eval, BitVec.toNat_ofNat, e, Bits.sshiftRight]
       try rw [Nat.min_eq_left (Nat.le_of_lt hc)])

/-- Operations on bits need no lanes. -/
theorem vec_bits (f : (n : Nat) → BitVec n → BitVec n → BitVec n) (x y : BitVec L.bits)
    (hf : ∀ i, (i + 1) * 64 ≤ L.bits → (f L.bits x y).extractLsb' (i * 64) 64 = f 64 (x.extractLsb' (i * 64) 64) (y.extractLsb' (i * 64) 64)) :
    (vec 64 fun i => f 64 (Mach.laneAt 64 x i) (Mach.laneAt 64 y i) : BitVec L.bits) = f L.bits x y := by
  have ⟨_, whole, _⟩ := len_lanes (L := L) (k := 64) (.inr rfl)
  refine Mach.lanes_ext whole fun i hi => ?_
  have h := Nat.le_trans (Nat.mul_le_mul_right 64 hi) (Nat.le_of_eq whole)
  rw [laneAt_vec _ h]
  exact (hf i h).symm

theorem vec_and (x y : BitVec L.bits) :
    (vec 64 fun i => PackedOp.apply (Mach.laneAt 64 x i) (Mach.laneAt 64 y i) .pand : BitVec L.bits) = x &&& y :=
  vec_bits (fun _ a b => a &&& b) x y fun _ _ => BitVec.extractLsb'_and

theorem vec_or (x y : BitVec L.bits) :
    (vec 64 fun i => PackedOp.apply (Mach.laneAt 64 x i) (Mach.laneAt 64 y i) .por : BitVec L.bits) = x ||| y :=
  vec_bits (fun _ a b => a ||| b) x y fun _ _ => BitVec.extractLsb'_or

theorem vec_xor (x y : BitVec L.bits) :
    (vec 64 fun i => PackedOp.apply (Mach.laneAt 64 x i) (Mach.laneAt 64 y i) .pxor : BitVec L.bits) = x ^^^ y :=
  vec_bits (fun _ a b => a ^^^ b) x y fun _ _ => BitVec.extractLsb'_xor

theorem vec_andn (x y : BitVec L.bits) :
    (vec 64 fun i => PackedOp.apply (Mach.laneAt 64 x i) (Mach.laneAt 64 y i) .pandn : BitVec L.bits) = ~~~x &&& y :=
  vec_bits (fun _ a b => ~~~a &&& b) x y fun i h => by
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    simp [hj, show i * 64 + j < L.bits by omega]

theorem get_same (s : St) (d : VReg) (y : Bits 512) : (s.vec.set d y).get d = y := by simp [Table.get_set']

theorem get_other (s : St) {d e : VReg} (h : e ≠ d) (y : Bits 512) : (s.vec.set d y).get e = s.vec.get e := by
  simp [Table.get_set', h]

theorem put_vec (gs : List Gpr) (s : St) (d : VReg) (y : Bits 512) : Keep gs [d] s { s with vec := s.vec.set d y } :=
  ⟨fun _ _ => rfl, fun v m => get_other s (by simpa using m) y, rfl, rfl⟩

/-- The end of an operation: `y` is written. -/
theorem put_end {m : Table KReg U64} {y z : BitVec L.bits} (e : y = z) :
    Keep scr [V d, T] s { s with vec := s.vec.set (V d) (Bits.zext 512 y), mask := m } ∧
      ((s.vec.set (V d) (Bits.zext 512 y)).get (V d)).setWidth L.bits = z :=
  ⟨⟨fun _ _ => rfl, fun v h => get_other s (by simp at h; exact h.1) _, rfl, rfl⟩, by rw [get_same, low_zext, e]⟩

theorem vset_do {r : VRhs Nat} (avx : Avx512 C.h) (hd : d < 15) (hr : okVR L r = true) (hs : Sim C t s)
    (ho : r.Ok C.rd C.wr t) :
    Do C (vset L d r) s fun u => Keep scr [V d, T] s u ∧ (u.vec.get (V d)).setWidth L.bits = r.eval t := by
  cases r with
  | mov a =>
    simp only [okVR, okV, decide_eq_true_eq] at hr
    by_cases e : d = a
    · subst e
      rw [vset, ite_eq_left rfl]
      exact .nil ⟨.refl s, hs.v d hr⟩
    rw [vset, ite_eq_right e]
    refine Do.one fun g => (vmov_ex avx g).mono ?_
    rintro _ rfl
    exact put_end (hs.v a hr)
  | splat k a =>
    simp only [okVR, Bool.and_eq_true] at hr
    by_cases e : a = .imm 0
    · subst e
      rw [vset, ite_eq_left rfl]
      refine Do.one fun g => (vbin_ex (.inr rfl) avx g).mono ?_
      rintro _ rfl
      refine put_end ?_
      rw [vec_xor, BitVec.xor_self, VRhs.eval]
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      rw [vec_bit]
      simp [Opd.eval]
    rw [vset, ite_eq_right e]
    refine Do.append (reg_sets (g := .rcx) a) fun u ⟨ku, _, hu⟩ => Do.one fun g => (vsplat_ex (okK_or hr.1) avx g).mono ?_
    rintro _ rfl
    have h := put_end (d := d) (m := u.mask) (s := u) (L := L) (y := vec k fun _ => (u.gpr.get (reg .rcx a).2).setWidth k) rfl
    refine ⟨(ku.weaken (by simp) (by simp)).trans h.1, h.2.trans ?_⟩
    rw [hu, hs.ov hr.2]; rfl
  | bin k op a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine Do.one fun g => (vbin_ex (okK_or hr.1.1.1) avx g).mono ?_
    rintro _ rfl
    refine put_end ?_
    simp only [hs.v a hr.1.2, hs.v b hr.2, packed_eval hr.1.1.2]; rfl
  | shift k op a c =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine Do.one fun g => (vshift_ex (okK_or hr.1.1.1) hr.1.2 avx g).mono ?_
    rintro _ rfl
    refine put_end ?_
    simp only [hs.v a hr.2, shift_eval hr.1.1.2 _ hr.1.2]; rfl
  | cmp k op a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hk := okK_or hr.1.1
    refine Do.cons (fun g => vcmp_ex hk avx g) ?_
    rintro _ ⟨m, rfl, hm⟩
    refine Do.one fun g => (vfill_ex hk avx g).mono ?_
    rintro _ rfl
    refine put_end ?_
    rw [VRhs.eval]
    refine vec_congr (len_lanes hk).2.1 fun i hi => ?_
    rw [hm i hi, pred_holds, hs.v a hr.1.2, hs.v b hr.2]
    rfl
  | blend c a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine Do.cons (fun g => vbin_ex (.inr rfl) avx g) ?_
    rintro _ rfl
    refine Do.cons (fun g => vbin_ex (.inr rfl) avx g) ?_
    rintro _ rfl
    refine Do.one fun g => (vbin_ex (.inr rfl) avx g).mono ?_
    rintro _ rfl
    have nT : ∀ n, n < 15 → V n ≠ T := fun n h => V_ne (by omega) (by omega) (by omega)
    simp only [vec_and, vec_andn, vec_or]
    refine ⟨⟨fun _ _ => rfl, fun v h => ?_, rfl, rfl⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp [Table.get_set', h.1, h.2]
    · simp only [Table.get_set', nT d hd, nT b hr.2, nT c hr.1.1, Ne.symm (nT d hd), ite_true, ite_false, low_zext,
        hs.v a hr.1.2, hs.v b hr.2, hs.v c hr.1.1]
      show t.v a &&& t.v c ||| ~~~t.v c &&& t.v b = t.v a &&& t.v c ||| t.v b &&& ~~~t.v c
      rw [BitVec.and_comm (~~~_)]
  | sel k op x y a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hk := okK_or hr.1.1.1.1
    have one {o : VBin} (ho : (packed o).isSome = true) (e : ∀ i, (laneAt k (t.v x) i |> o.eval <| laneAt k (t.v y) i) =
        if op.eval (laneAt k (t.v x) i) (laneAt k (t.v y) i) then laneAt k (t.v a) i else laneAt k (t.v b) i) :
        Do C [vi L (vbinI L ((packed o).getD .pand) k (V d) (V x) (V y))] s fun u =>
          Keep scr [V d, T] s u ∧ (u.vec.get (V d)).setWidth L.bits = (VRhs.sel k op x y a b).eval t := by
      refine Do.one fun g => (vbin_ex hk avx g).mono ?_
      rintro _ rfl
      refine put_end ?_
      have ⟨_, whole, _⟩ := len_lanes (L := L) hk
      refine Mach.lanes_ext whole fun i hi => ?_
      have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
      simp only [hs.v x hr.1.1.1.2, hs.v y hr.1.1.2, packed_eval ho]
      rw [laneAt_vec _ fits, VRhs.eval, blend_lane fits _ _ _ (laneAt_vec _ fits)]
      exact e i
    rw [vset]
    split
    · next h => obtain ⟨rfl, rfl, rfl⟩ := h; exact one (o := .umax) rfl fun i => rfl
    split
    · next h => obtain ⟨rfl, rfl, rfl⟩ := h; exact one (o := .umin) rfl fun i => rfl
    refine Do.cons (fun g => vcmp_ex hk avx g) ?_
    rintro _ ⟨m, rfl, hm⟩
    refine Do.one fun g => (vblend_ex hk avx g hm).mono ?_
    rintro _ rfl
    refine put_end ?_
    have ⟨_, whole, _⟩ := len_lanes (L := L) hk
    refine Mach.lanes_ext whole fun i hi => ?_
    have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
    rw [laneAt_vec _ fits, VRhs.eval, blend_lane fits _ _ _ (laneAt_vec _ fits), pred_holds, hs.v x hr.1.1.1.2,
      hs.v y hr.1.1.2, hs.v a hr.1.2, hs.v b hr.2]
  | gate k op x y o a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hk, hop⟩, hx⟩, hy⟩, ha⟩, hb⟩ := hr
    have hk := okK_or hk
    have ⟨_, whole, _⟩ := len_lanes (L := L) hk
    rw [vset]
    refine Do.cons (fun g => vcmp_ex hk avx g) ?_
    rintro _ ⟨m, rfl, hm⟩
    split
    · next e =>
      subst e
      refine Do.one fun g => (vbinm_ex hk avx g hm).mono ?_
      rintro _ rfl
      refine put_end ?_
      rw [VRhs.eval]
      refine vec_congr whole fun i hi => ?_
      rw [pred_holds, packed_eval hop, hs.v x hx, hs.v y hy, hs.v d ha, hs.v b hb]
    · refine Do.cons (fun g => vbin_ex hk avx g) ?_
      rintro _ rfl
      refine Do.one fun g => (vblend_ex hk avx g hm).mono ?_
      rintro _ rfl
      have nT : ∀ n, n < 15 → V n ≠ T := fun n h => V_ne (by omega) (by omega) (by omega)
      refine ⟨⟨fun _ _ => rfl, fun v h => ?_, rfl, rfl⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        simp [Table.get_set', h.1, h.2]
      · simp only [Table.get_set', ite_true, low_zext, VRhs.eval]
        refine vec_congr whole fun i hi => ?_
        have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
        rw [laneAt_vec _ fits, ite_eq_right (nT a ha), pred_holds, packed_eval hop, hs.v x hx, hs.v y hy, hs.v a ha, hs.v b hb]
  | ext n a b =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine Do.one fun g => (valign_ex hr.1.1.1 hr.1.1.2 avx g).mono ?_
    rintro _ rfl
    refine put_end ?_
    rw [hs.v a hr.1.2, hs.v b hr.2]; rfl
  | compress k c a =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hk := okK_or hr.1.1
    refine Do.cons (fun g => vcmp_ex hk avx g) ?_
    rintro _ ⟨m, rfl, hm⟩
    refine Do.one fun g => (vcompress_ex (c := t.v c) hk avx g fun i hi => ?_).mono ?_
    · rw [hm i hi, hs.v c hr.1.2]
      show (_ &&& _ != 0#k) = _
      rw [BitVec.and_self]; rfl
    rintro _ rfl
    refine put_end ?_
    rw [VRhs.eval, hs.v a hr.2]
  | pack k op x y a =>
    simp only [okVR, okV, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hk := okK_or hr.1.1.1
    have ⟨_, whole, _⟩ := len_lanes (L := L) hk
    refine Do.cons (fun g => vcmp_ex hk avx g) ?_
    rintro _ ⟨m, rfl, hm⟩
    refine Do.one fun g => (vcompress_ex (c := vec k fun i => mask k (op.eval (laneAt k (t.v x) i) (laneAt k (t.v y) i)))
      hk avx g fun i hi => ?_).mono ?_
    · have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq whole)
      rw [hm i hi, hs.v x hr.1.1.2, hs.v y hr.1.2, pred_holds]
      refine Eq.trans ?_ (congrArg (· != 0#k) (laneAt_vec _ fits).symm)
      cases op.eval _ _ <;> rcases hk with rfl | rfl <;> rfl
    rintro _ rfl
    refine put_end ?_
    rw [VRhs.eval, hs.v a hr.2]
  | load b o =>
    simp only [okVR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine Do.append (address_sets o hr.2) fun u ⟨ku, b', x, d', e, hu⟩ => ?_
    have ha : rg s b + X86Lower.off s o = t.x b + o.eval t := by rw [hs.x b hr.1, hs.off hr.2]
    rw [ha] at hu
    rw [e]
    refine Do.one fun g => (vload_ex avx (by rw [hu]; exact ho) g).mono ?_
    rintro _ rfl
    have h := put_end (d := d) (m := u.mask) (s := u) (L := L)
      (y := BitVec.ofNat L.bits (rdN (C.flat u.mem) (adrOf u.gpr b' x d') (L.bits / 8))) rfl
    refine ⟨(ku.weaken (by simp) (by simp)).trans h.1, h.2.trans ?_⟩
    rw [hu, ku.mem, ← hs.m]; rfl

/-- Shifting a vector that is repeated brings lane `i` to the front. -/
theorem lane_shift {i n : Nat} (x : BitVec L.bits) (e : 8 * n = i * k) (hi : (i + 1) * k ≤ L.bits) :
    Mach.laneAt k (((x ++ x) >>> (8 * n)).setWidth L.bits) 0 = Mach.laneAt k x i := by
  have h : (i + 1) * k = i * k + k := Nat.succ_mul i k
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [Mach.laneAt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, e, Nat.zero_mul, Nat.zero_add]
  rw [ite_eq_left (by omega)]
  simp [hj, show j < L.bits by omega]

theorem lane_do {i : Nat} (avx : Avx512 C.h) (hk : okK k = true) (ha : okV a = true) (hi : (i + 1) * k ≤ L.bits)
    (hs : Sim C t s) : Do C (lane L k i (R d) a) s fun u =>
      Keep (may d) [T] s u ∧ rg u d = (Mach.laneAt k (t.v a) i).setWidth 64 := by
  have hk := okK_or hk
  simp only [okV, decide_eq_true_eq] at ha
  unfold lane
  split
  · rename_i z
    subst z
    refine Do.one fun g => (vlow_ex (L := L) hk avx g).mono ?_
    rintro _ rfl
    rw [hs.v a ha]
    exact ⟨(upd_keep (f := s.flags) rfl).weaken (by simp) (by simp), upd_get (f := s.flags)⟩
  · have h32 : i * k / 8 % 4 = 0 ∧ i * k / 8 < L.bits / 8 ∧ 8 * (i * k / 8) = i * k := by
      have e : (i + 1) * k = i * k + k := Nat.succ_mul i k
      have := (len_lanes (L := L) (k := 64) (.inr rfl)).2.1
      rcases hk with rfl | rfl <;> omega
    refine Do.cons (fun g => valign_ex h32.1 h32.2.1 avx g) ?_
    rintro _ rfl
    refine Do.one fun g => (vlow_ex (L := L) hk avx g).mono ?_
    rintro _ rfl
    simp only [get_same, low_zext, hs.v a ha, lane_shift _ h32.2.2 hi]
    refine ⟨⟨fun g m => ?_, fun v m => get_other s (by simpa using m) _, rfl, rfl⟩, upd_get (f := s.flags)⟩
    exact (upd_keep (s := s) (f := s.flags) rfl).gpr g (by simp at m; simpa using m.1)

theorem countP_below {p : Nat → Bool} {n m : Nat} (h : n ≤ m) :
    (List.range m).countP (fun i => decide (i < n) && p i) = (List.range n).countP p := by
  obtain ⟨j, rfl⟩ := Nat.le.dest h
  rw [List.range_add, List.countP_append, List.countP_map]
  refine (congr (congrArg (· + ·) (List.countP_congr fun i hi => ?_)) (List.countP_eq_zero.2 fun i _ => ?_)).trans (Nat.add_zero _)
  · simp [List.mem_range.1 hi]
  · simp only [Function.comp_apply, decide_eq_false (show ¬ n + i < n by omega), Bool.false_and]; exact Bool.false_ne_true

/-- The number of the lanes in a mask. -/
theorem mask_count {q : Nat → Bool} (avx : Avx512 C.h) (hk : k = 32 ∨ k = 64)
    (hm : ∀ i, (s.mask.get ⟨1#3⟩).getLsbD i = (decide (i < L.bits / k) && q i)) :
    Do C [enc [.avx512f] (kmovI .rcx), enc [.popcnt] (popcnt (R d) .rcx)] s fun u => Keep (may d) [] s u ∧
      rg u d = BitVec.ofNat 64 ((List.range (L.bits / k)).countP q) := by
  have small := (len_lanes (L := L) hk).2.2
  let y := ((s.mask.get ⟨1#3⟩).setWidth 16).setWidth 64
  refine Do.cons (fun g => kmov_ex avx g) ?_
  rintro _ rfl
  refine (Sets.wr1 (K := may d) popcnt_wr (by simp) fun u _ hu _ => hu).mono fun u ⟨ku, hu⟩ => ⟨?_, hu.trans ?_⟩
  · refine Keep.trans (t := St.set s .rcx y) ?_ (ku.weaken (fun _ h => h) (by simp))
    have h := upd_keep (s := s) (g := .rcx) (v := y) (f := s.flags) rfl
    exact ⟨fun g n => h.gpr g fun q => n (by simp at q; simp [q]), fun _ _ => rfl, rfl, rfl⟩
  · rw [show (St.set s .rcx y).gpr.get .rcx = y from upd_get (s := s) (f := s.flags), ones_eq]
    refine congrArg (BitVec.ofNat 64) (Eq.trans (List.countP_congr fun i hi => ?_) (countP_below (Nat.le_trans small (by decide : 16 ≤ 64))))
    have hi := List.mem_range.1 hi
    have e : y.getLsbD i = (decide (i < L.bits / k) && q i) := by
      show (((s.mask.get ⟨1#3⟩).setWidth 16).setWidth 64).getLsbD i = _
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, hm i]
      by_cases z : i < L.bits / k
      · rw [decide_eq_true z, decide_eq_true hi, decide_eq_true (show i < 16 by omega)]; rfl
      · simp [z]
    rw [e]

theorem holding_do {p : IntPredicate} {b : Nat} (avx : Avx512 C.h) (hk : okK k = true) (ha : okV a = true) (hb : okV b = true) (hs : Sim C t s)
    {q : Nat → Bool} (hq : ∀ i, i < L.bits / k → p.holds (Mach.laneAt k (t.v a) i) (Mach.laneAt k (t.v b) i) = q i) :
    Do C (holding L k p (R d) a b) s fun u => Keep (may d) [T] s u ∧ rg u d = BitVec.ofNat 64 ((List.range (L.bits / k)).countP q) := by
  have hk := okK_or hk
  simp only [okV, decide_eq_true_eq] at ha hb
  refine Do.cons (fun g => vcmp_all hk avx g) ?_
  rintro _ ⟨m, rfl, hm⟩
  refine (mask_count (s := { s with mask := m }) (d := d) (q := q) avx hk fun i => ?_).mono fun u ⟨ku, hu⟩ =>
    ⟨Keep.trans (t := { s with mask := m }) ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ (ku.weaken (fun _ h => h) (by simp)), hu⟩
  rw [hm i, hs.v a ha, hs.v b hb]
  by_cases z : i < L.bits / k
  · rw [hq i z]
  · simp [z]

/-- The lane of a comparison is not 0 if and only if it holds. -/
theorem holds_lane {op : Test} {x y : BitVec L.bits} {i : Nat} (hk : k = 32 ∨ k = 64) (hi : i < L.bits / k) :
    (pred op).holds (Mach.laneAt k x i) (Mach.laneAt k y i) =
      (Mach.laneAt k (vec k fun i => mask k (op.eval (laneAt k x i) (laneAt k y i)) : BitVec L.bits) i != 0) := by
  have fits := Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq (len_lanes (L := L) hk).2.1)
  rw [pred_holds]
  refine Eq.trans ?_ (congrArg (· != 0) (laneAt_vec _ fits).symm)
  cases op.eval _ _ <;> rcases hk with rfl | rfl <;> rfl

theorem count_do (avx : Avx512 C.h) (hk : okK k = true) (ha : okV a = true) (hs : Sim C t s) :
    Do C (holding L k .overlap (R d) a a) s fun u => Keep (may d) [T] s u ∧ rg u d = (Rhs.count k a).eval t :=
  holding_do avx hk ha ha hs fun i _ => by
    show (_ &&& _ != 0#k) = _
    rw [BitVec.and_self]; rfl

theorem tally_do {op : Test} {b : Nat} (avx : Avx512 C.h) (hk : okK k = true) (ha : okV a = true) (hb : okV b = true) (hs : Sim C t s) :
    Do C (holding L k (pred op) (R d) a b) s fun u => Keep (may d) [T] s u ∧ rg u d = (Rhs.tally k op a b).eval t :=
  holding_do avx hk ha hb hs fun _ hi => holds_lane (okK_or hk) hi

/-- A count and a compression with one comparison. -/
theorem both_do {op : Test} {x y c : Nat} (avx : Avx512 C.h) (hk : okK k = true) (hx : okV x = true) (hy : okV y = true) (hc : okV c = true)
    (hs : Sim C t s) :
    Do C [vi L (vcmpI L (pred op) k (V x) (V y)), vi L (vcompressI L k (V n) (V c)), enc [.avx512f] (kmovI .rcx), enc [.popcnt] (popcnt (R d) .rcx)] s
      fun u => ∃ r, (Keep scr [V n, T] s r ∧ (r.vec.get (V n)).setWidth L.bits = (VRhs.pack k op x y c).eval t) ∧
        Keep (may d) [T] r u ∧ rg u d = (Rhs.tally k op x y).eval t := by
  have hk := okK_or hk
  simp only [okV, decide_eq_true_eq] at hx hy hc
  refine Do.cons (fun g => vcmp_all hk avx g) ?_
  rintro _ ⟨m, rfl, hm⟩
  rw [hs.v x hx, hs.v y hy] at hm
  refine Do.cons (fun g => vcompress_ex (c := vec k fun i => mask k (op.eval (laneAt k (t.v x) i) (laneAt k (t.v y) i)))
    hk avx g fun i hi => ?_) ?_
  · exact (hm i).trans ((congrArg (· && _) (decide_eq_true hi)).trans ((Bool.true_and _).trans (holds_lane hk hi)))
  rintro _ rfl
  refine (mask_count (d := d) (q := fun i => Mach.laneAt k (vec k fun i => mask k (op.eval (laneAt k (t.v x) i) (laneAt k (t.v y) i)) : BitVec L.bits) i != 0)
    avx hk fun i => ?_).mono fun u ⟨ku, hu⟩ => ⟨_, put_end ?_, ku.weaken (fun _ h => h) (by simp), hu⟩
  · refine (hm i).trans ?_
    by_cases z : i < L.bits / k
    · rw [holds_lane hk z]
    · simp [z]
  · rw [VRhs.eval, hs.v c hc]

end X86Lower
