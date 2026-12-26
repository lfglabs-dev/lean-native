import ArmLower.InsProof

/-!
# Structured code on the machine

`emit_reaches`: a run of `c` is matched by the machine from any place where `emit c` sits.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {rd wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop} {Q : List Nat}

theorem x_b (o : BitVec 64) (s : St) : execInstPure (.b o) s = s.setPC (s.pc + o) := rfl

theorem x_bCond (c : CondCode) (o : BitVec 64) (s : St) : execInstPure (.bCond c o) s =
    s.setPC (s.pc + if ConditionHolds c s.pstate then o else 4#64) := by
  by_cases h : ConditionHolds c s.pstate = true <;>
    simp [execInstPure, h, CpuState.setPC, CpuState.advancePC]

theorem Sim.pc {t : MSt 128 Nat} {s : St} (h : Sim Q t s) (p : BitVec 64) : Sim Q t (s.setPC p) := ⟨h.x, h.v, h.p, h.m⟩

theorem stay_pc (s : St) (p : BitVec 64) : Stay wr s (s.setPC p) :=
  ⟨rfl, .refl _, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The comparison before a branch. -/
theorem cmp_str {c : Cond Nat} {t : MSt 128 Nat} {s : St} (hc : okC c = true) (hs : Sim Q t s) :
    ∃ u, Str wr (cmp c) s u ∧ Sim Q t u ∧ Stay wr s u ∧ ConditionHolds (code c.op).1 u.pstate = c.eval t ∧
      ConditionHolds (code c.op).2 u.pstate = !c.eval t := by
  obtain ⟨u, h1, h2, h3⟩ := cmp_goes (wr := wr) (s := s) hc
  simp only [okC, Bool.and_eq_true] at hc
  refine ⟨u, h1, ⟨fun n hn => (h2.reg n (by omega) (by simp; omega)).trans (hs.x n hn),
      fun n hn => (h2.vreg _ (by omega) (by simp; omega)).trans (hs.v n hn),
      hs.p.same h2 (by simp) fun _ _ => rfl, by rw [h2.mem]; exact hs.m⟩,
    h2.stay (by simp), ?_⟩
  rw [h3, Cond.eval, ← hs.ov hc.1, ← hs.ov hc.2]
  exact code_holds _ _ _

theorem two_allowed {a b : Opd Nat} {f : Reg → Reg → Arm} (h : ∀ a b, (f a b).all (!needsSve ·) = true) :
    (two a b f).all (!needsSve ·) = true := by
  have m : ∀ k (o : Opd Nat), (opR k o).1.all (!needsSve ·) = true := fun k o => by
    cases o with
    | reg n => rfl
    | imm v => simp only [opR]; split <;> simp only [movImm, movk] <;> repeat' split
               all_goals rfl
  simp only [two, List.all_append, m, h, Bool.and_self]

/-- A comparison is no SVE instruction. -/
theorem cmp_allowed (c : Cond Nat) : Allowed cpu (cmp c) := by
  refine .none ?_
  unfold cmp addSub
  split
  · rfl
  · exact two_allowed fun _ _ => rfl

theorem ahead_neg (p : BitVec 64) (n : Nat) : p + ahead n + -ahead n = p := by
  rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem four : (4#64) = ahead 1 := rfl

/-- The place of a part of code that has been moved by equal amounts. -/
theorem At.cast {m : Mem} {p q : BitVec 64} {is : Arm} (h : At wr m p is) (e : p = q) : At wr m q is := e ▸ h

/-- From `s`, with `Sim Q t s` and `is` at the program counter, the machine reaches what it reaches from
every state after `is` that corresponds to `t'`. -/
def Does (Q : List Nat) (rd wr : BitVec 64 → Prop) (cpu : Cpu) (prog : CpuProgram) (done : St → Prop) (is : Arm) (t t' : MSt 128 Nat) : Prop :=
  ∀ s : St, Sim Q t s → s.status = .Running → Perms rd wr s.mem → At wr s.mem s.pc is →
    (∀ u, Sim Q t' u → Stay wr s u → u.pc = s.pc + ahead is.length → Reaches cpu prog done u) →
    Reaches cpu prog done s

/-- The same for a loop that starts at its condition: behind the first jump and the body. -/
def Again (Q : List Nat) (rd wr : BitVec 64 → Prop) (cpu : Cpu) (prog : CpuProgram) (done : St → Prop) (t t' : MSt 128 Nat) : Code Nat → Prop
  | .loop pre c body => ∀ (s : St) (p : BitVec 64), Sim Q t s → s.status = .Running → Perms rd wr s.mem →
      At wr s.mem p (emit (.loop pre c body)) → s.pc = p + ahead ((emit body).length + 1) →
      (∀ u, Sim Q t' u → Stay wr s u → u.pc = p + ahead (emit (.loop pre c body)).length →
        Reaches cpu prog done u) → Reaches cpu prog done s
  | _ => True

theorem Again.does {pre body : Code Nat} {c : Cond Nat} {t t' : MSt 128 Nat}
    (h : Again Q rd wr cpu prog done t t' (.loop pre c body)) : Does Q rd wr cpu prog done (emit (.loop pre c body)) t t' := by
  intro s hs hr hp ha k
  refine ha.step nofun nofun hr ?_
  rw [x_b]
  exact h _ s.pc (hs.pc _) hr hp ha rfl fun u hu su pu => k u hu ((stay_pc _ _).trans su) pu

/-- One round of the condition, up to the branch. -/
theorem round {pre body : Code Nat} {c : Cond Nat} {t t' : MSt 128 Nat} (hc : okC c = true)
    (ih : Does Q rd wr cpu prog done (emit pre) t t') {s : St} {p : BitVec 64} (hs : Sim Q t s) (hr : s.status = .Running)
    (hp : Perms rd wr s.mem) (ha : At wr s.mem p (emit (.loop pre c body)))
    (e : s.pc = p + ahead ((emit body).length + 1))
    (k : ∀ u, Sim Q t' u → Stay wr s u →
      u.pc = p + ahead (if c.eval t' then 1 else (emit (.loop pre c body)).length) → Reaches cpu prog done u) :
    Reaches cpu prog done s := by
  have h1 := (ha.tail.right.cast (q := s.pc) (by rw [e, four, ahead_add, Nat.add_comm]))
  refine ih s hs hr hp h1.left.left fun u hu su pu => ?_
  obtain ⟨v, g1, g2, g3, g4, -⟩ := cmp_str (wr := wr) hc hu
  have h2 := (List.append_assoc _ _ _ ▸ h1).right.keep su.mem |>.cast pu.symm
  refine g1.reach (cmp_allowed _) h2 (su.status.trans hr) fun h3 => h3.step nofun nofun (g3.status.trans (su.status.trans hr)) ?_
  rw [x_bCond, g4]
  refine k _ (g2.pc _) ((su.trans g3).trans (stay_pc _ _)) ?_
  simp only [CpuState.setPC, g1.pc, pu, e, ahead_add]
  split
  · rw [show (emit body).length + 1 + (emit pre).length + (cmp c).length =
        1 + ((emit body).length + (emit pre ++ cmp c).length) by rw [List.length_append]; omega, ← ahead_add]
    exact ahead_neg _ _
  · rw [four, ahead_add]
    congr 2
    simp only [emit, List.length_append, List.length_cons, List.length_nil]
    omega

theorem ite_does_a {c : Cond Nat} {a b : Code Nat} {t t' : MSt 128 Nat} (hf : okC c = true) (hc : c.eval t = true)
    (ih : Does Q rd wr cpu prog done (emit a) t t') : Does Q rd wr cpu prog done (emit (.ite c a b)) t t' := by
  intro s hs hr hp ha k
  obtain ⟨u, h1, h2, h3, -, h5⟩ := cmp_str (wr := wr) hf hs
  rw [hc] at h5
  by_cases e : emit b = []
  · simp only [emit, e, ite_true] at ha k
    refine h1.reach (cmp_allowed _) ha hr fun ha' => ha'.step nofun nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ha'.tail fun v hv sv pv =>
      k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    rw [pv]
    simp only [CpuState.setPC, h1.pc, four, ahead_add, Bool.not_true, Bool.false_eq_true, ite_false, List.length_append,
      List.length_cons]
    congr 2; omega
  · simp only [emit, e, ite_false] at ha k
    refine h1.reach (cmp_allowed _) ha hr fun ha' => ha'.step nofun nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ha'.tail.left fun v hv sv pv => ?_
    have hb := (ha'.tail.right.keep sv.mem).cast pv.symm
    refine hb.step nofun nofun (sv.status.trans (h3.status.trans hr)) ?_
    rw [x_b]
    refine k _ (hv.pc _) (((h3.trans (stay_pc _ _)).trans sv).trans (stay_pc _ _)) ?_
    simp only [CpuState.setPC] at pv
    simp only [CpuState.setPC, pv, h1.pc, four, ahead_add, Bool.not_true, Bool.false_eq_true, ite_false,
      List.length_append, List.length_cons]
    congr 2; omega

theorem ite_does_b {c : Cond Nat} {a b : Code Nat} {t t' : MSt 128 Nat} (hf : okC c = true) (hc : c.eval t = false)
    (ih : Does Q rd wr cpu prog done (emit b) t t') : Does Q rd wr cpu prog done (emit (.ite c a b)) t t' := by
  intro s hs hr hp ha k
  obtain ⟨u, h1, h2, h3, -, h5⟩ := cmp_str (wr := wr) hf hs
  rw [hc] at h5
  by_cases e : emit b = []
  · simp only [emit, e, ite_true] at ha k
    refine h1.reach (cmp_allowed _) ha hr fun ha' => ha'.step nofun nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    have h0 := ih
    rw [e] at h0
    refine h0 _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ⟨?_, fun n i h => by simp at h⟩ fun v hv sv pv =>
      k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    · have := ha.1
      simp only [CpuState.setPC, h1.pc, ahead, Bool.not_false, ite_true, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [pv]
    simp only [CpuState.setPC, h1.pc, ahead_add, Bool.not_false, ite_true, List.length_append, List.length_cons,
      List.length_nil]
    congr 2
  · simp only [emit, e, ite_false] at ha k
    refine h1.reach (cmp_allowed _) ha hr fun ha' => ha'.step nofun nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) (ha'.tail.right.tail.cast ?_)
      fun v hv sv pv => k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    · simp only [CpuState.setPC, four, ahead_add, Bool.not_false, ite_true]
      congr 2; omega
    rw [pv]
    simp only [CpuState.setPC, h1.pc, ahead_add, Bool.not_false, ite_true, List.length_append, List.length_cons]
    congr 2; omega

theorem ite_allowed {c : Cond Nat} {a b : Code Nat} :
    Allowed cpu (emit (.ite c a b)) ↔ Allowed cpu (emit a) ∧ Allowed cpu (emit b) := by
  have h := cmp_allowed (cpu := cpu) c
  have one : ∀ (i : Arm64.Instr) is, needsSve i = false → (Allowed cpu (i :: is) ↔ Allowed cpu is) := fun i is hi => by
    simp [Allowed, hi]
  simp only [emit]
  split
  · next e =>
    rw [allowed_append, one _ _ rfl, e]
    exact ⟨fun h => ⟨h.2, fun _ h => by cases h⟩, fun h' => ⟨h, h'.1⟩⟩
  · rw [allowed_append, one _ _ rfl, allowed_append, one _ _ rfl]; simp [h]

theorem loop_allowed {pre body : Code Nat} {c : Cond Nat} :
    Allowed cpu (emit (.loop pre c body)) ↔ Allowed cpu (emit pre) ∧ Allowed cpu (emit body) := by
  have h := cmp_allowed (cpu := cpu) c
  have one : ∀ (i : Arm64.Instr) is, needsSve i = false → (Allowed cpu (i :: is) ↔ Allowed cpu is) := fun i is hi => by
    simp [Allowed, hi]
  have nil : Allowed cpu [] := by simp [Allowed]
  simp only [emit, one _ _ (show needsSve (.b _) = false from rfl), allowed_append,
    one _ _ (show needsSve (.bCond _ _) = false from rfl), h, nil, and_true]
  exact And.comm

theorem emit_again {c : Code Nat} {t t' : MSt 128 Nat} (h : Runs rd wr c t t') :
    fit Q c = true → Allowed cpu (emit c) → Does Q rd wr cpu prog done (emit c) t t' ∧ Again Q rd wr cpu prog done t t' c := by
  induction h with
  | skip => refine fun _ _ => ⟨?_, trivial⟩; intro s hs _ _ _ k; exact k s hs (.refl s) (BitVec.add_zero _).symm
  | @ins i t h =>
    refine fun hf hv => ⟨?_, trivial⟩
    intro s hs hr hp ha k
    obtain ⟨u, h1, h2, h3⟩ := ins_str hf hs hp h
    exact h1.reach hv (js := []) (by rw [List.append_nil]; exact ha) hr fun _ => k u h2 h3 h1.pc
  | @seq a b t t1 t2 _ _ ia ib =>
    refine fun hf hv =>
    have hv := allowed_append.1 hv
    ⟨?_, trivial⟩
    intro s hs hr hp ha k
    simp only [fit, Bool.and_eq_true] at hf
    refine (ia hf.1 hv.1).1 s hs hr hp ha.left fun u hu su pu => ?_
    refine (ib hf.2 hv.2).1 u hu (su.status.trans hr) (hp.keep su.mem) ((ha.right.keep su.mem).cast pu.symm)
      fun v hv sv pv => k v hv (su.trans sv) ?_
    rw [pv, pu, ahead_add, emit, List.length_append]
  | iteT hc _ ia =>
    intro hf hv
    have hv := (ite_allowed.1 hv).1
    simp only [fit, Bool.and_eq_true] at hf
    exact ⟨ite_does_a hf.1.1 hc (ia hf.1.2 hv).1, trivial⟩
  | iteF hc _ ib =>
    intro hf hv
    have hv := (ite_allowed.1 hv).2
    simp only [fit, Bool.and_eq_true] at hf
    exact ⟨ite_does_b hf.1.1 hc (ib hf.2 hv).1, trivial⟩
  | stop _ hc ih =>
    intro hf hv
    have hv := loop_allowed.1 hv
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s p hs hr hp ha e k
    refine round hf.1.2 (ih hf.1.1 hv.1).1 hs hr hp ha e fun u hu su pu => k u hu su ?_
    rwa [hc] at pu
  | @next pre c body _ _ _ _ _ hc _ _ ih ib il =>
    intro hf hv
    have hf' := hf
    have hv' := hv
    have hv := loop_allowed.1 hv
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s p hs hr hp ha e k
    refine round hf.1.2 (ih hf.1.1 hv.1).1 hs hr hp ha e fun u hu su pu => ?_
    rw [hc] at pu
    refine (ib hf.2 hv.2).1 u hu (su.status.trans hr) (hp.keep su.mem) ((ha.tail.left.keep su.mem).cast pu.symm)
      fun v hv sv pv => ?_
    have sv := su.trans sv
    refine (il hf' hv').2 v p hv (sv.status.trans hr) (hp.keep sv.mem) (ha.keep sv.mem) ?_
      fun w hw sw pw => k w hw (sv.trans sw) pw
    rw [pv, pu, ite_eq_left rfl, ahead_add, Nat.add_comm]

theorem emit_reaches {c : Code Nat} {t t' : MSt 128 Nat} (h : Runs rd wr c t t') (hf : fit Q c = true)
    (hv : Allowed cpu (emit c)) : Does Q rd wr cpu prog done (emit c) t t' := (emit_again h hf hv).1

/-! ## The predicates at the start -/

theorem ptrue_if {wr : BitVec 64 → Prop} {b : Bool} {k n : Nat} {s : St} (hk : k = 32 ∨ k = 64) (hn : n < 16) :
    Goes wr [64 + n] (if b then [ptrue k (BitVec.ofNat 4 n)] else []) s fun u =>
      b = true → Active k u (BitVec.ofNat 4 n) (all k) := by
  cases b
  · exact .nil nofun
  · exact (ptrue_goes hk s (.inr (by simp)) hn).imp fun _ h _ => h

theorem marked_ones {k : Nat} (hk : k = 32 ∨ k = 64) : marked k (BitVec.allOnes 128) = all k := by
  funext e
  have h : BitVec.allOnes 128 = vec k fun _ => mask k true := by rcases hk with rfl | rfl <;> decide +kernel
  rw [h, marked_vec (by omega)]; simp

/-- After `start` every predicate place has the value all ones. -/
theorem start_goes {wr : BitVec 64 → Prop} (P : List Nat) (s : St) :
    Goes wr [66, 67, 68, 69, 70, 71] (start P) s fun u => ∀ t : MSt 128 Nat, (∀ n, 16 ≤ n → t.v n = BitVec.allOnes 128) →
      Marks P t u := by
  simp only [start, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine (ptrue_if (.inl rfl) (by omega)).after (by simp) fun u2 _ h2 => ?_
  refine (ptrue_if (.inr rfl) (by omega)).after (by simp) fun u3 g3 h3 => ?_
  refine (ptrue_if (.inl rfl) (by omega)).after (by simp) fun u4 g4 h4 => ?_
  refine (ptrue_if (.inl rfl) (by omega)).after (by simp) fun u5 g5 h5 => ?_
  refine (ptrue_if (.inr rfl) (by omega)).after (by simp) fun u6 g6 h6 => ?_
  obtain ⟨u7, a, g7, h7⟩ := ptrue_if (wr := wr) (b := [19].any (P.contains ·)) (k := 64) (n := 7) (s := u6) (.inr rfl) (by omega)
  refine ⟨u7, a, g7.mono (by simp), fun t ht n hn n1 n2 => ?_⟩
  rw [ht n n1]
  have : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  have g57 := g6.trans g7
  have g47 := g5.trans g57
  have g37 := g4.trans g47
  have g27 := g3.trans g37
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨(h2 (by simp [hn])).same g27 (by omega) (by omega) (by simp), marked_ones (.inl rfl) ▸
      (h4 (by simp [hn])).same g47 (by omega) (by omega) (by simp)⟩
  · exact ⟨(h2 (by simp [hn])).same g27 (by omega) (by omega) (by simp), marked_ones (.inl rfl) ▸
      (h5 (by simp [hn])).same g57 (by omega) (by omega) (by simp)⟩
  · exact ⟨(h3 (by simp [hn])).same g37 (by omega) (by omega) (by simp), marked_ones (.inr rfl) ▸
      (h6 (by simp [hn])).same g7 (by omega) (by omega) (by simp)⟩
  · exact ⟨(h3 (by simp [hn])).same g37 (by omega) (by omega) (by simp), marked_ones (.inr rfl) ▸
      h7 (by simp [hn])⟩

end ArmLower
