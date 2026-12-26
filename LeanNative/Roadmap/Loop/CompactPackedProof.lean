import LeanNative.Roadmap.Loop.CompactProof4
import LeanNative.Roadmap.Loop.CompactPacked

/-!
# Correctness of `packedArmK` and `packedWordK`, from any content of the buffer

As `CompactProof4.lean`, for a result with 4 bytes per number. `frameP_exec` is about every program `frameP p m` whose
middle part `m` keeps the invariant `InvP`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop
open LeanNative.Loop.E3

section
set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-! ## One block -/

theorem keep4_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {P J : Nat} (hh : Held p.pool s.vars)
    (hP : rg s 2 = P * 4) (hp : (P + 4) * 4 ≤ (inp 0).size) (hJ : rg s 3 = J * 4)
    (hj : (J + 4) * 4 ≤ (s.bufs.get 0).size) :
    ((block (keep4 p)).exec inp s).ok = s.ok ∧
    ((block (keep4 p)).exec inp s).vars.get (.vec 4 .i1, 0) = B4 (fun i => p.bit (rd .i32 (inp 0) (P + i))) ∧
    ∀ x, rd .i32 (((block (keep4 p)).exec inp s).bufs.get 0) x =
      if J ≤ x ∧ x < J + 4 then
        (block4 (fun i => p.bit (rd .i32 (inp 0) (P + i))) fun i => rd .i32 (inp 0) (P + i)).getD (x - J) 0
      else rd .i32 (s.bufs.get 0) x := by
  obtain ⟨f, ef⟩ : ∃ f : Nat → W32, f = fun i => rd .i32 (inp 0) (P + i) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g : Nat → Bool, g = fun i => p.bit (f i) := ⟨_, rfl⟩
  have eg' : (fun i => p.bit (rd .i32 (inp 0) (P + i))) = g := by rw [eg, ef]
  rw [eg', ← ef]
  generalize hl : block4 g f = l
  unfold keep4
  simp only [exec_block_cons]
  rw [vload4 (src := .inp 0) (p := P) (show EvN s.vars (q 2) (P * 4) from hP) hp]
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 4 .i32, 0) (L4 f) := ⟨_, rfl⟩
  rw [show (Src.inp 0).get inp s = inp 0 from rfl, show (L4 fun l => rd .i32 (inp 0) (P + l)) = L4 f by rw [ef], ← e1]
  have v1 : (w4 0).eval s1.vars = L4 f := by rw [e1]; exact setVar_same _ _ _
  have h1 : Held p.pool s1.vars := by
    rw [e1]; exact hh.keep fun i => setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; omega
  have r1 : (Stmt.vset 4 .i1 0 (p.vec4 (held p.pool) (w4 0))).exec inp s1 = s1.setVar (.vec 4 .i1, 0) (B4 g) :=
    congrArg (s1.setVar _) ((vec4_eval h1 v1 p).trans (by rw [eg]))
  rw [r1]
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.vec 4 .i1, 0) (B4 g) := ⟨_, rfl⟩
  rw [← e2]
  have v2 : (w4 0).eval s2.vars = L4 f := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans v1
  have m2 : m4.eval s2.vars = B4 g := by rw [e2]; exact setVar_same _ _ _
  have r2 : (Stmt.vset 4 .i32 1 (.compress m4 (w4 0))).exec inp s2 =
      s2.setVar (.vec 4 .i32, 1) (L4 fun i => l.getD i 0) :=
    congrArg (s2.setVar _) ((compress4 m2 v2).trans (by rw [hl]))
  rw [r2]
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.setVar (.vec 4 .i32, 1) (L4 fun i => l.getD i 0) := ⟨_, rfl⟩
  rw [← e3]
  have v3 : (w4 1).eval s3.vars = L4 fun i => l.getD i 0 := by rw [e3]; exact setVar_same _ _ _
  have j3 : rg s3 3 = J * 4 := by
    rw [← hJ, e3, e2, e1]; refine congrArg BitVec.toNat ?_
    iterate 2 refine (setVar_ne _ _ (by decide)).trans ?_
    exact setVar_ne _ _ (by decide)
  have b3 : s3.bufs = s.bufs := by rw [e3, e2, e1]; rfl
  have m3 : s3.vars.get (.vec 4 .i1, 0) = B4 g := by rw [e3]; exact (setVar_ne _ _ (by decide)).trans m2
  have o3 : s3.ok = s.ok := by rw [e3, e2, e1]; rfl
  have z3 : (J + 4) * 4 ≤ (s3.bufs.get 0).size := by rw [b3]; exact hj
  rw [vstore4 (p := J) (show EvN s3.vars (q 3) (J * 4) from j3) v3 z3]
  refine ⟨o3, m3, fun x => ?_⟩
  show rd .i32 ((put4 _ _ _ _).bufs.get 0) x = _
  rw [rd_put4 z3, b3]

/-! ## The invariant -/

structure InvP (p : Pred) (b : ByteArray) (n t : Nat) (s : St) : Prop where
  j : rg s 3 = 16 + 4 * (kept p b t).length
  slot : ∀ i, i < (kept p b t).length → rd .i32 (s.bufs.get 0) (4 + i) = (kept p b t).getD i 0
  cap : rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 (4 * n)

theorem InvP.setVar {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : InvP p b n t s) {i : Nat} (hi : i ≠ 3)
    (a : BitVec 64) : InvP p b n t (s.setVar (.i64, i) a) :=
  ⟨(congrArg BitVec.toNat (setVar_ne _ _ fun e => hi (Prod.mk.inj e).2.symm)).trans I.j, I.slot, I.cap⟩

theorem stepP_exec {inp : Nat → ByteArray} {s : St} {e : Exp .i64} {J m : Nat} (hj : rg s 3 = J)
    (he : EvN s.vars e m) (h : J + m * 4 < 2 ^ 64) : rg ((stepP e).exec inp s) 3 = J + m * 4 := by
  have hs : EvN s.vars (.bin .shl e (c 2)) (m * 4) := by
    show (BitVec.shiftLeft (e.eval s.vars : BitVec 64) 2).toNat = _
    have he : (e.eval s.vars : BitVec 64).toNat = m := he
    show ((e.eval s.vars : BitVec 64) <<< 2).toNat = _
    rw [BitVec.toNat_shiftLeft, he, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (show m * 4 < 2 ^ 64 by omega)
  exact (set_ok (inp := inp) (s := s) (i := 3) (EvN.add (show EvN s.vars (q 3) J from hj) hs h)).1

theorem fourP_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : InvP p (inp 0) n t s)
    (hh : Held p.pool s.vars) (h2 : rg s 2 = t * 4) (ht : t + 4 ≤ n) (hn : n * 4 ≤ (inp 0).size)
    (hb : (s.bufs.get 0).size = 16 + 4 * n) (hs : n < 2 ^ 60) :
    ((fourP p).exec inp s).ok = s.ok ∧ InvP p (inp 0) n (t + 4) ((fourP p).exec inp s) := by
  have hm := kept_le p (inp 0) t
  have hk := kept_block4 p (inp 0) t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨a1, a2, a3⟩ := keep4_exec (inp := inp) (s := s) p (P := t) (J := 4 + K.length) hh h2 (by omega)
    (by omega) (by omega)
  have a4 : rg ((block (keep4 p)).exec inp s) 3 = rg s 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [keep4, block, Stmt.assigned]) s)
  have a5 : Held p.pool ((block (keep4 p)).exec inp s).vars :=
    hh.keep fun i => exec_vars inp _ (by simp [keep4, block, Stmt.assigned]; omega) s
  obtain ⟨t1, e1⟩ : ∃ t1, t1 = (block (keep4 p)).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3⟩ := count4_exec (inp := inp) p a5 a2
  have b4 : rg ((block (count4 p)).exec inp t1) 3 = rg t1 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [count4, block, Stmt.assigned]) t1)
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = (block (count4 p)).exec inp t1 := ⟨_, rfl⟩
  rw [← e2] at b1 b2 b3 b4
  obtain ⟨B, eB⟩ : ∃ B, B = block4 (fun i => p.bit (rd .i32 (inp 0) (t + i))) fun i => rd .i32 (inp 0) (t + i) :=
    ⟨_, rfl⟩
  have hB : B.length ≤ 4 := by rw [eB]; exact block4_le _ _
  rw [← block4_length _ fun i => rd .i32 (inp 0) (t + i), ← eB] at b3
  rw [← eB] at a3 hk
  have hc : EvN t2.vars (.conv false .i64 (.var 0 : Exp .i32)) B.length := by
    show ((t2.vars.get (.i32, 0)).setWidth 64).toNat = _
    rw [b3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show B.length % 2 ^ 32 % 2 ^ 64 = _
    omega
  have ex : (fourP p).exec inp s = (stepP (.conv false .i64 (.var 0 : Exp .i32))).exec inp t2 := by
    rw [e2, e1]; rfl
  have hbuf : ((fourP p).exec inp s).bufs = t1.bufs := by rw [ex]; exact b2
  have hj := stepP_exec (inp := inp) (b4.trans (a4.trans I1)) hc (by omega)
  refine ⟨by rw [ex]; exact b1.trans a1, ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [List.length_append] at hi
    rw [hbuf, a3]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h, ite_eq_right (by omega)]
    · rw [getD_append_ge (by omega), ite_eq_left (by omega), Nat.add_sub_add_left]
  · rw [hbuf, ← I3]
    exact rd_keep ((a3 _).trans (ite_eq_right (by omega))) ((a3 _).trans (ite_eq_right (by omega)))

theorem oneP_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : InvP p (inp 0) n t s)
    (h2 : rg s 2 = t * 4) (ht : t < n) (hn : n * 4 ≤ (inp 0).size) (hb : (s.bufs.get 0).size = 16 + 4 * n)
    (hs : n < 2 ^ 60) :
    ((oneP p).exec inp s).ok = s.ok ∧ InvP p (inp 0) n (t + 1) ((oneP p).exec inp s) := by
  have hm := kept_le p (inp 0) t
  have hk := kept_succ p (inp 0) t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨v, ev⟩ : ∃ v, v = rd .i32 (inp 0) t := ⟨_, rfl⟩
  rw [← ev] at hk
  have r1 : (Stmt.load .i32 0 (.inp 0) (q 2)).exec inp s = s.setVar (.i32, 0) v := by
    rw [ev]
    exact exec_load (i := t) (show EvN s.vars (q 2) (t * 4) from h2) (by show t * 4 + 4 ≤ (inp 0).size; omega)
  obtain ⟨t1, e1⟩ : ∃ t1, t1 = s.setVar (.i32, 0) v := ⟨_, rfl⟩
  have j1 : rg t1 3 = 16 + 4 * K.length := by
    rw [← I1, e1]; exact congrArg BitVec.toNat (setVar_ne _ _ (by decide))
  have b1 : t1.bufs = s.bufs := by rw [e1]; rfl
  have w1 : t1.vars.get (.i32, 0) = v := by rw [e1]; exact setVar_same _ _ _
  have z1 : (4 + K.length) * 4 + 4 ≤ (t1.bufs.get 0).size := by rw [b1]; omega
  have r2 : (Stmt.store .i32 0 (q 3) (.var 0)).exec inp t1 = t1.put .i32 0 (4 + K.length) v :=
    (exec_store (w := .i32) (e := .var 0) (i := 4 + K.length)
      (show EvN t1.vars (q 3) ((4 + K.length) * 4) from j1.trans (by omega)) z1).trans
      (congrArg (t1.put .i32 0 (4 + K.length)) w1)
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = t1.put .i32 0 (4 + K.length) v := ⟨_, rfl⟩
  have rb : ∀ i, rd .i32 (t2.bufs.get 0) i = if i = 4 + K.length then v else rd .i32 (s.bufs.get 0) i := by
    intro i; rw [e2, put_rd (by decide) _ _ z1, b1]
  have w2 : t2.vars = t1.vars := by rw [e2]; rfl
  have ex : (oneP p).exec inp s = (stepP (.conv false .i64 (p.scalar (.var 0)))).exec inp t2 := by
    rw [e2, ← r2, e1, ← r1]; rfl
  have hc : EvN t2.vars (.conv false .i64 (p.scalar (.var 0))) (if p.bit v then 1 else 0) := by
    show ((Exp.eval t2.vars (p.scalar (.var 0))).setWidth 64).toNat = _
    rw [Pred.scalar_eval, w2, show (Exp.var 0 : Exp .i32).eval t1.vars = v from w1]
    cases p.bit v <;> rfl
  have hj := stepP_exec (inp := inp) (J := 16 + 4 * K.length) (by unfold rg; rw [w2]; exact j1) hc (by split <;> omega)
  have hbuf : ((oneP p).exec inp s).bufs = t2.bufs := by rw [ex]; rfl
  refine ⟨by
      rw [ex, show ((stepP (.conv false .i64 (p.scalar (.var 0)))).exec inp t2).ok = t2.ok from rfl, e2, e1]; rfl,
    ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; cases p.bit v <;> simp <;> omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [hbuf, rb]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h, ite_eq_right (by omega)]
    · rw [List.length_append] at hi
      rw [getD_append_ge (by omega)]
      cases hb : p.bit v
      · rw [hb] at hi; simp at hi; omega
      · rw [hb] at hi; simp at hi
        rw [ite_eq_left (by omega), show i - K.length = 0 by omega]; rfl
  · rw [hbuf, ← I3]
    exact rd_keep ((rb _).trans (ite_eq_right (by omega))) ((rb _).trans (ite_eq_right (by omega)))

/-! ## The middle part of a program -/

/-- `m` treats the first `t` numbers, for some `t`, and leaves `4 * t` in variable 1. -/
def MiddleP (p : Pred) (m : Stmt) : Prop :=
  (.i64, 5) ∉ m.assigned ∧ ∀ (inp : Nat → ByteArray) (s : St) (z n : Nat), rg s 0 = z → z = (inp 0).size → n = z / 4 →
    (s.bufs.get 0).size = 16 + 4 * n → z < 2 ^ 60 → s.ok = true → InvP p (inp 0) n 0 s →
    ∃ t, t ≤ n ∧ (m.exec inp s).ok = true ∧ InvP p (inp 0) n t (m.exec inp s) ∧ rg (m.exec inp s) 1 = t * 4

theorem none_middleP (p : Pred) : MiddleP p (.set .i64 1 (c 0)) :=
  ⟨by simp [Stmt.assigned], fun inp s z n _ _ _ _ _ ok I =>
    ⟨0, Nat.zero_le _, ok, I.setVar (by decide) _, (set_ok (inp := inp) (EvN.lit 0 (by decide))).1⟩⟩

theorem fourP_assigned (p : Pred) : (fourP p).assigned = [(.vec 4 .i32, 0), (.vec 4 .i1, 0), (.vec 4 .i32, 1),
    (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.i32, 0), (.i64, 3)] := rfl

theorem blocksP_middle (p : Pred) : MiddleP p (blocksP p) := by
  refine ⟨?_, fun inp s z n h0 hz hn hb small ok I => ?_⟩
  · simp [blocksP, Stmt.assigned, hold_assigned, fourP_assigned]
  have d16 := Nat.div_mul_le_self z 16
  obtain ⟨a1, a2, a3, a4⟩ := hold_exec (inp := inp) p.pool 0 s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (hold 0 p.pool).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  have r1 : ∀ j, rg s1 j = rg s j := fun j => congrArg BitVec.toNat (a4 _ fun _ e => by cases (Prod.mk.inj e).1)
  have H1 : Held p.pool s1.vars := held_iff fun i v h => by have := a3 i v h; rwa [Nat.zero_add] at this
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / 16 * 16)
    (e := .bin .mul (.bin .udiv (q 0) (c 16)) (c 16))
    (EvN.mul (evDiv (show EvN s1.vars (q 0) z from (r1 0).trans h0) 16 (by decide)) (EvN.lit 16 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  have H2 : Held p.pool s2.vars := by
    rw [e2]; exact H1.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 4 * n := by rw [x2.1, a2, hb]
  have I2 : InvP p (inp 0) n (0 * 4) s2 :=
    ⟨(b2 3 (by decide)).trans ((r1 3).trans I.j), by rw [x2.1, a2]; exact I.slot, by rw [x2.1, a2]; exact I.cap⟩
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c 0) (hi := q 1) (step := c 16)
    (body := fourP p) (s := s2)
    (fun k t => InvP p (inp 0) n (k * 4) t ∧ Held p.pool t.vars) (EvN.lit 0 (by decide))
    (show EvN s2.vars (q 1) _ from b1) (EvN.lit 16 (by decide)) (by decide) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨I.1.setVar (by decide) a, I.2.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1⟩)
    ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := fourP_exec (inp := inp) p I.1 I.2 (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans B2) (by omega)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, I.2.keep fun i =>
        exec_vars inp _ (by rw [fourP_assigned]; simp; omega) t⟩)
  rw [trip_mul (by decide)] at J3
  have ex : (blocksP p).exec inp s = (Stmt.for_ 2 (c 0) (q 1) (c 16) (fourP p)).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / 16 * 4, by omega, o3, J3, Eq.trans ?_ (b1.trans (by omega))⟩
  exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, fourP_assigned]) s2)

/-! ## The whole program -/

theorem frameP_exec {p : Pred} {m : Stmt} (hm : MiddleP p m) {inp : Nat → ByteArray} {s : St} {n z : Nat}
    (h0 : rg s 0 = z) (hz : z = (inp 0).size)
    (hn : n = z / 4) (hb : (s.bufs.get 0).size = 16 + 4 * n) (small : z < 2 ^ 60) (ok : s.ok = true) :
    ((frameP p m).exec inp s).ok = true ∧
      rd .i64 (((frameP p m).exec inp s).bufs.get 0) 0 = BitVec.ofNat 64 (4 * (kept p (inp 0) n).length) ∧
      rd .i64 (((frameP p m).exec inp s).bufs.get 0) 1 = BitVec.ofNat 64 (4 * n) ∧
      ∀ i, i < (kept p (inp 0) n).length →
        rd .i32 (((frameP p m).exec inp s).bufs.get 0) (4 + i) = (kept p (inp 0) n).getD i 0 := by
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s) (i := 5) (x := 4 * n)
    (e := .bin .mul (.bin .udiv (q 0) (c 4)) (c 4))
    ((EvN.mul (evDiv (show EvN s.vars (q 0) z from h0) 4 (by decide)) (EvN.lit 4 (by decide)) (by omega)).to (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4))).exec inp s := ⟨_, rfl⟩
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact setVar_bufs _ _ _
  rw [← e2] at a2 a2'
  have b2 : (s2.bufs.get 0).size = 16 + 4 * n := by rw [x2.1, hb]
  -- a word of 8 bytes below 16
  have fits : ∀ n', n' = n → ∀ i, i < 2 → i * 8 + 8 ≤ 16 + 4 * n' := fun _ _ _ _ => by omega
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by rw [b2]; exact fits n rfl 1 (by decide)
  have r3 : (Stmt.store .i64 0 (c 8) (q 5)).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 (4 * n)) := by
    rw [show BitVec.ofNat 64 (4 * n) = Exp.eval s2.vars (q 5) from
      (congrArg (BitVec.ofNat 64) a2).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 1 (BitVec.ofNat 64 (4 * n)) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 4 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 (4 * n) := by
    rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact setVar_bufs _ _ _
  rw [← e4] at a4 a4'
  have g0 : rg s4 0 = z := by
    rw [a4' 0 (by decide)]; unfold rg; rw [w3.1]; exact (a2' 0 (by decide)).trans h0
  have g5 : rg s4 5 = 4 * n := by
    rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 4 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, ok]
  have I4 : InvP p (inp 0) n 0 s4 := ⟨a4, fun i hi => absurd hi (by simp [kept]), by rw [x4.1, c3]⟩
  obtain ⟨t, ht, o5, I5, g1'⟩ := hm.2 inp s4 z n g0 hz hn b4 small ok4 I4
  have g5' : rg (m.exec inp s4) 5 = 4 * n := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ hm.1 s4)
  have b5 := (exec_size inp m s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = m.exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  -- the rest
  have et : t + trip (t * 4) (4 * n) 4 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := q 1) (hi := q 5) (step := c 4) (body := oneP p) (s := s5)
    (fun k u => InvP p (inp 0) n (t + k) u) (show EvN s5.vars (q 1) _ from g1') (show EvN s5.vars (q 5) _ from g5')
    (EvN.lit 4 (by decide)) (by decide) (by omega) o5 (fun k t a I => I.setVar (by decide) a) I5
    (fun k u hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := oneP_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b5) (by omega)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (q 1) (q 5) (c 4) (oneP p)) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (q 1) (q 5) (c 4) (oneP p)).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  rw [et] at I6
  -- the size
  have hm := kept_le p (inp 0) n
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) n := ⟨_, rfl⟩
  have I1 := I6.j; have I2 := I6.slot; have I3 := I6.cap
  rw [← eK] at hm I1 I2 ⊢
  have v7 : EvN s6.vars (q 3 - c 16) (4 * K.length) :=
    (EvN.sub (show EvN s6.vars (q 3) _ from I1) (EvN.lit 16 (by decide)) (by omega)).to (by omega)
  have z7 : 0 * 8 + 8 ≤ (s6.bufs.get 0).size := by rw [b6]; exact fits n rfl 0 (by decide)
  have r7 : (Stmt.store .i64 0 (c 0) (q 3 - c 16)).exec inp s6 =
      s6.put .i64 0 0 (BitVec.ofNat 64 (4 * K.length)) := by
    rw [show BitVec.ofNat 64 (4 * K.length) = Exp.eval s6.vars (q 3 - c 16) from
      (congrArg (BitVec.ofNat 64) v7).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (frameP p m).exec inp s = s6.put .i64 0 0 (BitVec.ofNat 64 (4 * K.length)) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  have rb : ∀ i, rd .i64 (((frameP p m).exec inp s).bufs.get 0) i =
      if i = 0 then BitVec.ofNat 64 (4 * K.length) else rd .i64 (s6.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z7]
  refine ⟨by rw [ex]; exact o6, (rb 0).trans (ite_eq_left rfl), (rb 1).trans ((ite_eq_right (by decide)).trans I3),
    fun i hi => ?_⟩
  rw [← I2 i hi]
  -- a word of 4 bytes is a half of one of 8 bytes, which did not change
  have h8 := (rb ((4 + i) / 2)).trans (ite_eq_right (by omega))
  have h9 := rd_half h8
  have h10 := rd_half (b := s6.bufs.get 0) (i := (4 + i) / 2) rfl
  rcases Nat.mod_two_eq_zero_or_one (4 + i) with e | e
  · rw [show 4 + i = 2 * ((4 + i) / 2) by omega]; exact h9.1.trans h10.1.symm
  · rw [show 4 + i = 2 * ((4 + i) / 2) + 1 by omega]; exact h9.2.trans h10.2.symm

#print axioms frameP_exec
#print axioms blocksP_middle
end
end LeanNative.Loop.Compact
