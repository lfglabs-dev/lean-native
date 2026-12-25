import Entry.Stub

/-!
# The theorem of an entry

`check_correct`: at every call, the checked bytes return; with status 1 and `K.denote` if the guard holds, else with status 0 and
the memory as it was.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-! ## Caller and result -/

/-- **The only assumption about CPU features.** If bit 22 of the feature word is set, the CPU executes SVE instructions. -/
def FeatureWordTrue (cpu : Cpu) (w : BitVec 64) : Prop := w &&& sveBit ≠ 0 → cpu.sve = true

/-- What the caller must do, on top of the program counter being at the entry. No stack, alignment of the stack, flags or
vector registers are asked for. -/
structure Called (cpu : Cpu) (p : Plan) (xs : List Arg) (s : St) : Prop where
  running : s.status = .Running
  /-- The arguments are in x0, x1, .. -/
  regs : Regs (rg s) 0 p.base.params xs
  /-- The feature word is in the register after the arguments and the buffer. -/
  feature : FeatureWordTrue cpu (rg s p.feature)
  /-- If the guard holds: each byte array is readable, has its bytes, and is apart from the output buffer. -/
  data : p.guard.holds xs = true →
    Args (fun a => (s.mem.perm a).r = true) (Buffer p.base xs s) (rg s) s.mem.read8 0 p.base.params xs
  /-- If the guard holds: the output buffer of `K.outSize` bytes can be read and written, and holds no code. -/
  buffer : p.guard.holds xs = true → ∀ a, Buffer p.base xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

/-- A state `u` after the return to `ret`, for a call from `s`. Flags, x1 to x17, v0 to v7 and v16 to v31, the upper halves of
v8 to v15 and the SVE state are free to change by the convention, so nothing is said about them. -/
structure Returned (p : Plan) (xs : List Arg) (s : St) (ret : BitVec 64) (u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = ret
  /-- x1 is 1 for run and 0 for not run. -/
  status : u.regs.regs 1#5 = if p.guard.holds xs then 1 else 0
  /-- Run: the value of `K.denote` in x0; or the pointer in x0 and the bytes in the buffer. -/
  run : p.guard.holds xs = true → Result (outPtr p.base s) (u.regs.regs 0#5) u.mem.read8 (p.base.denote xs)
  /-- Not run: x0 is 0. -/
  notRun : p.guard.holds xs = false → u.regs.regs 0#5 = 0
  /-- Permissions are as before, and so is each byte that is not in the output buffer; all bytes if not run. -/
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧
    (¬ (p.guard.holds xs = true ∧ Buffer p.base xs s a) → u.mem.cells a = s.mem.cells a)
  sp : u.sp = s.sp
  /-- x18 is the platform register; x19 to x29 belong to the caller, and so does the return address in x30. -/
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 29 → u.regs.regs r = s.regs.regs r
  /-- d8 to d15. -/
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

/-! ## Pieces of code -/

variable {rd wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop}

theorem does_seq {a b : Code Nat} {t t1 t2 : MSt Nat} (ha : Does rd wr cpu prog done (emit a) t t1)
    (hb : Does rd wr cpu prog done (emit b) t1 t2) : Does rd wr cpu prog done (emit (.seq a b)) t t2 := by
  intro s hs hr hp h k
  refine ha s hs hr hp h.left fun u hu su pu => ?_
  refine hb u hu (su.status.trans hr) (hp.keep su.mem) ((h.right.keep su.mem).cast pu.symm)
    fun v hv sv pv => k v hv (su.trans sv) ?_
  rw [pv, pu, ahead_add, emit, List.length_append]

theorem does_ins {i : Mach.Instr Nat} {t : MSt Nat} (hf : okI i = true) (ho : i.Ok rd wr t)
    (hv : Allowed cpu (emit (.ins i))) : Does rd wr cpu prog done (emit (.ins i)) t (i.exec t) :=
  emit_reaches (.ins ho) hf hv

theorem imm_allowed (d : Nat) (v : BitVec 64) : (movImm d v).all (!needsSve ·) = true := by
  simp only [movImm, movk]
  repeat' split
  all_goals rfl

/-- `code` ends in a state with `Q`. -/
def Ends (rd wr : BitVec 64 → Prop) (cpu : Cpu) (prog : CpuProgram) (done : St → Prop) (c : Code Nat) (t : MSt Nat)
    (Q : MSt Nat → Prop) : Prop := ∃ t', Q t' ∧ Does rd wr cpu prog done (emit c) t t'

/-- Equal but for x9. -/
structure Near (t u : MSt Nat) : Prop where
  x : ∀ n, n ≠ 9 → u.x n = t.x n
  m : u.m = t.m

theorem Near.refl (t : MSt Nat) : Near t t := ⟨fun _ _ => rfl, rfl⟩

theorem Near.set {t u : MSt Nat} (h : Near t u) (r : Rhs Nat) : Near t (Instr.exec u (.set 9 r)) :=
  ⟨fun n hn => (upd_ne _ _ hn).trans (h.x n hn), h.m⟩

/-- A choice on the value that x9 is set to. -/
theorem ends_choice {r : Rhs Nat} {op : CmpOp} {b : BitVec 64} {yes no : Code Nat} {t : MSt Nat} {Q : MSt Nat → Prop}
    (hf : okR r = true) (ho : r.Ok rd wr t) (hv : Allowed cpu (emit (.ins (.set 9 r))))
    (h1 : op.eval (r.eval t) b = true → Ends rd wr cpu prog done yes (Instr.exec t (.set 9 r)) Q)
    (h0 : op.eval (r.eval t) b = false → Ends rd wr cpu prog done no (Instr.exec t (.set 9 r)) Q) :
    Ends rd wr cpu prog done (.seq (.ins (.set 9 r)) (.ite ⟨op, .reg 9, .imm b⟩ yes no)) t Q := by
  have first : Does rd wr cpu prog done (emit (.ins (.set 9 r))) t (Instr.exec t (.set 9 r)) :=
    does_ins (by simp [okI, hf]) ho hv
  have hc : (⟨op, .reg 9, .imm b⟩ : Cond Nat).eval (Instr.exec t (.set 9 r)) = op.eval (r.eval t) b := by
    simp only [Cond.eval, Opd.eval, Instr.exec, upd_same]
  cases h : op.eval (r.eval t) b with
  | true =>
    obtain ⟨t', hq, hd⟩ := h1 h
    exact ⟨t', hq, does_seq first (ite_does_a rfl (hc.trans h) hd)⟩
  | false =>
    obtain ⟨t', hq, hd⟩ := h0 h
    exact ⟨t', hq, does_seq first (ite_does_b rfl (hc.trans h) hd)⟩

theorem ends_guard {ps : List PTy} {xs : List Arg} {t : MSt Nat} (ha : Regs t.x 0 ps xs) (hc : argCount ps < 9)
    {yes no : Code Nat} {Q : MSt Nat → Prop} : ∀ {g : Guard}, g.all (·.ok ps) = true →
      (Guard.holds g xs = true → ∀ u, Near t u → Ends rd wr cpu prog done yes u Q) →
      (Guard.holds g xs = false → ∀ u, Near t u → Ends rd wr cpu prog done no u Q) →
      ∀ u, Near t u → Ends rd wr cpu prog done (guarded ps yes no g) u Q
  | [], _, h1, _, u, hu => h1 rfl u hu
  | a :: g, hg, h1, h0, u, hu => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨hp, hg⟩ := hg
    simp only [Atom.ok] at hp
    split at hp
    case h_2 => cases hp
    rename_i w q hp'
    obtain ⟨hval, hq⟩ := place_value ha hp'
    have he : (Rhs.ext false w (.reg q)).eval u = value xs a.param := by
      rw [← hval, ← hu.x q (by omega)]; rfl
    simp only [guarded, Atom.test, hp']
    have hh : Guard.holds (a :: g) xs = (a.op.eval (value xs a.param) a.bound && Guard.holds g xs) := rfl
    refine ends_choice (by simpa [okR, okO] using ⟨of_decide_eq_true hp, by omega⟩) trivial (.none rfl) (fun h => ?_) fun h => ?_
    · rw [he] at h
      rw [hh, h, Bool.true_and] at h1 h0
      exact ends_guard ha hc hg h1 h0 _ (hu.set _)
    · rw [he] at h
      exact h0 (by rw [hh, h, Bool.false_and]) _ (hu.set _)

/-- A kernel, from a state in which only x9 has changed since the call. -/
theorem ends_body {k : K} {f : Found} {c : Code Nat} (h : body k f = some c) {xs : List Arg} (hb : k.inBounds xs = true)
    {t u : MSt Nat} (hu : Near t u) (ha : Args rd wr t.x t.m 0 k.params xs)
    (ho : Span wr (t.x (argCount k.params)) (k.outSize xs).toNat) (hv : Allowed cpu (emit c)) :
    Ends rd wr cpu prog done c u fun t' => Result (t.x (argCount k.params)) (t'.x 0) t'.m (k.denote xs) := by
  simp only [body] at h
  split at h
  case h_2 => cases h
  rename_i c' L hc
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq] at h
  obtain ⟨⟨⟨⟨⟨hk, hz⟩, hres⟩, hfit⟩, hent⟩, rfl⟩ := h
  obtain ⟨t', hr, hres'⟩ := comp_runs hk f.zero (fun r hr p e => by
    rw [List.any_eq_false] at hz
    exact hz r hr (by rw [e]; rfl)) hb ha ho
  have ha' : Agree f.at L ⟨initX t.x, fun _ => 0, t.m⟩ u := by
    have hent := List.all_eq_true.1 hent
    refine ⟨fun r hr => ?_, fun r hr => ?_, hu.m⟩
    · have := hent _ hr
      cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at this
      rename_i p
      show u.x (f.at (.arg p)) = t.x p
      rw [this.1, hu.x p (by omega)]
    · have := hent _ hr
      simp at this
  obtain ⟨u', hu', ha''⟩ := assign_runs hr hc ha'
  refine ⟨u', ?_, emit_reaches hu' hfit hv⟩
  show Result _ (u'.x 0) u'.m _
  rw [← hres, ha''.x .res (by simp), ha''.m]
  exact hres'

theorem ends_ran {c : Code Nat} {t : MSt Nat} {o : BitVec 64} {r : Res}
    (h : Ends rd wr cpu prog done c t fun t' => Result o (t'.x 0) t'.m r) :
    Ends rd wr cpu prog done (ran c) t fun t' => t'.x 1 = 1 ∧ Result o (t'.x 0) t'.m r := by
  obtain ⟨t', hq, hd⟩ := h
  exact ⟨_, ⟨upd_same t'.x 1 1, by simpa only [Instr.exec, upd_ne _ _ (show (0 : Nat) ≠ 1 by decide)] using hq⟩,
    does_seq hd (does_ins rfl trivial (.none rfl))⟩

theorem ends_refuse {t : MSt Nat} : Ends rd wr cpu prog done refuse t fun t' => t'.x 1 = 0 ∧ t'.x 0 = 0 :=
  ⟨_, ⟨upd_same (upd t.x 0 0) 1 0, (upd_ne (upd t.x 0 0) 0 (show (0 : Nat) ≠ 1 by decide)).trans (upd_same t.x 0 0)⟩,
    does_seq (does_ins rfl trivial (.none rfl)) (does_ins rfl trivial (.none rfl))⟩

/-! ## The entry -/

theorem perms_false (m : Mem) : Perms (fun _ => False) (fun _ => False) m := ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-- **Correctness of an entry.** If the checker accepts `bytes` for the rule, with any hints, then from every call, on a
CPU with or without SVE, every execution of the model returns to the caller. If the guard holds for the arguments, the
status is 1 and the result is `K.denote`; if not, the status is 0 and no byte has changed. -/
theorem check_correct {r : Rule} {f g : Found} {bytes : List (BitVec 8)} (h : check r.toPlan f g bytes = true)
    {cpu : Cpu} {xs : List Arg} (prog : CpuProgram) {s : St} (hs : Called cpu r.toPlan xs s)
    (h4 : s.pc.toNat % 4 = 0) (hm : Mapped s.mem s.pc bytes) :
    Reaches cpu prog (Returned r.toPlan xs s (s.regs.regs 30#5)) s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h8, hg⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i b sv ws hbod hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hno, hd⟩, -⟩ := h
  let t : MSt Nat := ⟨rg s, fun n => vg s (16 + n), s.mem.read8⟩
  have hsim : Sim t s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  have hf8 : argCount r.base.params ≤ r.toPlan.feature := by simp only [Plan.feature, abiArgs]; omega
  let Q : MSt Nat → Prop := fun t' => t'.x 1 = (if r.guard.holds xs then 1 else 0) ∧
    (r.guard.holds xs = true → Result (outPtr r.base s) (t'.x 0) t'.m (r.base.denote xs)) ∧
    (r.guard.holds xs = false → t'.x 0 = 0)
  let wr : BitVec 64 → Prop := fun a => r.guard.holds xs = true ∧ Buffer r.base xs s a
  let rd : BitVec 64 → Prop := fun a => r.guard.holds xs = true ∧ (s.mem.perm a).r = true
  have hp : Perms rd wr s.mem := ⟨fun _ h => h.2, fun a h => hs.buffer h.1 a h.2⟩
  have hat := at_of_mapped h4 hm hw hd fun a (h : wr a) => (hs.buffer h.1 a h.2).2.2
  -- the versions
  have hbod' : body r.base f = some b ∧ ∀ c, sv = some c → ∃ k, r.sve = some k ∧ body k g = some c := by
    simp only [Plan.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbod
    obtain ⟨b', hb', hbod⟩ := hbod
    split at hbod
    · cases hbod; exact ⟨hb', nofun⟩
    · rename_i k hk
      simp only [Option.bind_eq_some_iff] at hbod
      obtain ⟨c, hc, hbod⟩ := hbod
      cases hbod
      exact ⟨hb', fun _ e => ⟨k, hk, by rw [hc, e]⟩⟩
  have typed := hs.regs.typed
  have run : ∀ {done : St → Prop} {k f c}, body k f = some c → k.params = r.base.params → k.out = r.base.out →
      r.guard.holds xs = true → k.inBounds xs = true → k.denote xs = r.base.denote xs → Allowed cpu (emit c) →
      ∀ u, Near t u → Ends rd wr cpu prog done (ran c) u Q := by
    intro done k f c hc e1 e2 hgd hib hde hv u hu
    have ewr : wr = Buffer r.base xs s := funext fun a => propext ⟨And.right, fun h => ⟨hgd, h⟩⟩
    have erd : rd = fun a => (s.mem.perm a).r = true := funext fun a => propext ⟨And.right, fun h => ⟨hgd, h⟩⟩
    have ho : k.outSize xs = r.base.outSize xs := by simp only [K.outSize, e1, e2]
    obtain ⟨t', ⟨q1, q2⟩, hd⟩ := ends_ran (ends_body (rd := rd) (wr := wr) (prog := prog) (done := done) hc hib hu
      (by rw [e1, ewr, erd]; exact hs.data hgd)
      (fun i hi => ⟨hgd, i, ho ▸ hi, by rw [e1]; rfl⟩) hv)
    refine ⟨t', ⟨by rw [q1, hgd]; rfl, fun _ => ?_, fun h => absurd (hgd.symm.trans h) (by decide)⟩, hd⟩
    rw [e1, hde] at q2
    exact q2
  have all : ∀ {done : St → Prop}, Ends rd wr cpu prog done (r.toPlan.whole b sv) t Q := by
    intro done
    refine ends_guard (t := t) hs.regs (by omega) hg (fun hgd u hu => ?_) (fun hgd u _ => ?_) t (.refl t)
    · have base := run (done := done) hbod'.1 rfl rfl hgd (r.bounds typed hgd) rfl (.none hno)
      cases sv with
      | none => exact base u hu
      | some c =>
        obtain ⟨k, hk, hc⟩ := hbod'.2 c rfl
        obtain ⟨e1, e2, e3⟩ := r.same k hk
        obtain ⟨e3, e4⟩ := e3 typed hgd
        refine ends_choice (by simp [okR, okO]; omega) trivial (.none rfl) (fun h => ?_) fun _ => base _ (hu.set _)
        refine run hc e1 e2 hgd e3 e4 (.sve (hs.feature ?_) _) _ (hu.set _)
        have h' : (rg s r.toPlan.feature &&& sveBit != 0) = true := by
          rw [← show u.x r.toPlan.feature = rg s r.toPlan.feature from hu.x _ (by omega)]; exact h
        simpa using h'
    · obtain ⟨t', ⟨q1, q0⟩, hd⟩ := ends_refuse (rd := rd) (wr := wr) (cpu := cpu) (prog := prog) (done := done) (t := u)
      exact ⟨t', ⟨by rw [q1, hgd]; rfl, fun h => absurd (hgd.symm.trans h) (by decide), fun _ => q0⟩, hd⟩
  obtain ⟨t', ⟨q1, q2, q3⟩, hd⟩ := all
  refine hd s hsim hs.running hp hat.left fun u h1 h2 h3 => ?_
  refine ((hat.right.keep h2.mem).cast h3.symm).step nofun nofun (h2.status.trans hs.running) (.here ?_)
  have h30 : u.readReg64 (x 30) = s.regs.regs 30#5 :=
    (read_x u (by omega)).trans (h2.reg 30 (by omega) (by omega))
  have e0 : u.regs.regs 0#5 = t'.x 0 := h1.x 0 (by omega)
  have e1 : u.regs.regs 1#5 = t'.x 1 := h1.x 1 (by omega)
  refine ⟨h2.status.trans hs.running, h30, e1.trans q1, fun h => ?_, fun h => e0.trans (q3 h),
    fun a => ⟨h2.mem.perm a, h2.mem.cell a⟩, h2.sp, fun r h18 _ => ?_, fun r h8 h15 => ?_⟩
  · have := q2 h
    rw [← e0, h1.m] at this
    exact this
  · have := h2.reg r.toNat h18 r.isLt
    show u.regs.regs r = _
    simpa only [rg, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this
  · have := h2.vreg r.toNat h8 (by omega)
    simp only [vg, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact congrArg (·.setWidth 64) this

end Entry
