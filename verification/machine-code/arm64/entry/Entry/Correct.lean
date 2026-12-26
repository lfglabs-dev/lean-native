import Entry.Stub

/-!
# The theorem of an entry

`fits_correct`: at every call, bytes that fit a task return; with status 1 and the result of the task if the guard holds, else
with status 0 and the memory as it was. The kernels in the bytes are known only by their contract `Kernel`.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-- **Bytes that fit a task:** the code of `Task.whole` around some kernels that keep their contract. -/
def Meets (T : Task) (bytes : List (BitVec 8)) : Prop :=
  ∃ base sve, Kernel T base ∧ (∀ is, sve = some is → Kernel T is) ∧ accepts T base sve bytes = true

/-! ## Caller and result -/

/-- The output buffer: `T.size xs` bytes from the pointer after the declared arguments. -/
def Task.buffer (T : Task) (s : St) : BitVec 64 := rg s (argCount T.params)

def Buffer (T : Task) (xs : List Arg) (s : St) (a : BitVec 64) : Prop :=
  ∃ i, i < T.size xs ∧ a = T.buffer s + BitVec.ofNat 64 i

/-- **The only assumption about CPU features.** If bit 22 of the feature word is set, the CPU executes SVE instructions. -/
def FeatureWordTrue (cpu : Cpu) (w : BitVec 64) : Prop := w &&& sveBit ≠ 0 → cpu.sve = true

/-- What the caller must do, on top of the program counter being at the entry. No stack, alignment of the stack, flags or
vector registers are asked for. -/
structure Called (cpu : Cpu) (T : Task) (xs : List Arg) (s : St) : Prop where
  running : s.status = .Running
  /-- The arguments are in x0, x1, .. -/
  regs : Regs (rg s) 0 T.params xs
  /-- The feature word is in the register after the arguments and the buffer. -/
  feature : FeatureWordTrue cpu (rg s T.feature)
  /-- If the guard holds: each byte array is readable, has its bytes, and is apart from the output buffer. -/
  data : T.guard.holds xs = true →
    Args (fun a => (s.mem.perm a).r = true) (Buffer T xs s) (rg s) s.mem.read8 0 T.params xs
  /-- If the guard holds: the output buffer can be read and written, and holds no code. -/
  buffer : T.guard.holds xs = true → ∀ a, Buffer T xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

/-- A state `u` after the return to `ret`, for a call from `s`. Flags, x1 to x17, v0 to v7 and v16 to v31, the upper halves of
v8 to v15 and the SVE state are free to change by the convention, so nothing is said about them. -/
structure Returned (T : Task) (xs : List Arg) (s : St) (ret : BitVec 64) (u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = ret
  /-- x1 is 1 for run and 0 for not run. -/
  status : u.regs.regs 1#5 = if T.guard.holds xs then 1 else 0
  /-- Run: the result of the task. -/
  run : T.guard.holds xs = true → T.post xs (T.buffer s) (u.regs.regs 0#5) u.mem.read8
  /-- Not run: x0 is 0. -/
  notRun : T.guard.holds xs = false → u.regs.regs 0#5 = 0
  /-- Permissions are as before, and so is each byte that is not in the output buffer; all bytes if not run. -/
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧
    (¬ (T.guard.holds xs = true ∧ Buffer T xs s a) → u.mem.cells a = s.mem.cells a)
  sp : u.sp = s.sp
  /-- x18 is the platform register; x19 to x29 belong to the caller, and so does the return address in x30. -/
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 29 → u.regs.regs r = s.regs.regs r
  /-- d8 to d15. -/
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

/-! ## Pieces of code -/

variable {rd wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop}

theorem Ends.seq {a b : Arm} {t : MSt 128 Nat} {P Q : MSt 128 Nat → Prop} (ha : Ends rd wr cpu prog done a t P)
    (hb : ∀ t1, P t1 → Ends rd wr cpu prog done b t1 Q) : Ends rd wr cpu prog done (a ++ b) t Q := by
  intro s hs hr hp h k
  refine ha s hs hr hp h.left fun u t1 h1 hu su pu => ?_
  refine hb t1 h1 u hu (su.status.trans hr) (hp.keep su.mem) ((h.right.keep su.mem).cast pu.symm)
    fun v t2 h2 hv sv pv => k v t2 h2 hv (su.trans sv) ?_
  rw [pv, pu, ahead_add, List.length_append]

theorem ends_put {d : Nat} {r : Rhs Nat} {t : MSt 128 Nat} (hf : okI [] (.set d r) = true) (ho : r.Ok rd wr t)
    (hv : Allowed cpu (put d r)) : Ends rd wr cpu prog done (put d r) t (· = Instr.exec t (.set d r)) := by
  intro s hs hr hp ha k
  obtain ⟨u, h1, h2, h3⟩ := ins_str hf hs hp ho
  exact h1.reach hv (js := []) (by rw [List.append_nil]; exact ha) hr fun _ => k u _ rfl h2 h3 h1.pc

theorem ends_choose {c : Cond Nat} {yes no : Arm} {t : MSt 128 Nat} {Q : MSt 128 Nat → Prop} (hf : okC c = true)
    (h1 : c.eval t = true → Ends rd wr cpu prog done yes t Q) (h0 : c.eval t = false → Ends rd wr cpu prog done no t Q) :
    Ends rd wr cpu prog done (choose c yes no) t Q := by
  intro s hs hr hp ha k
  obtain ⟨u, g1, g2, g3, -, g5⟩ := cmp_str (wr := wr) hf hs
  refine g1.reach (cmp_allowed _) ha hr fun ha' => ha'.step nofun nofun (g3.status.trans hr) ?_
  rw [x_bCond, g5]
  cases hc : c.eval t with
  | true =>
    refine h1 hc _ (g2.pc _) (g3.status.trans hr) (hp.keep g3.mem) ha'.tail.left fun v t' q hv sv pv => ?_
    have hb := (ha'.tail.right.keep sv.mem).cast pv.symm
    refine hb.step nofun nofun (sv.status.trans (g3.status.trans hr)) ?_
    rw [x_b]
    refine k _ t' q (hv.pc _) (((g3.trans (stay_pc _ _)).trans sv).trans (stay_pc _ _)) ?_
    simp only [CpuState.setPC] at pv
    simp only [CpuState.setPC, pv, g1.pc, four, ahead_add, Bool.not_true, Bool.false_eq_true, ite_false, choose,
      List.length_append, List.length_cons]
    congr 2; omega
  | false =>
    refine h0 hc _ (g2.pc _) (g3.status.trans hr) (hp.keep g3.mem) (ha'.tail.right.tail.cast ?_)
      fun v t' q hv sv pv => k v t' q hv ((g3.trans (stay_pc _ _)).trans sv) ?_
    · simp only [CpuState.setPC, four, ahead_add, Bool.not_false, ite_true]
      congr 2; omega
    rw [pv]
    simp only [CpuState.setPC, g1.pc, ahead_add, Bool.not_false, ite_true, choose, List.length_append, List.length_cons]
    congr 2; omega

/-- Equal but for x9. -/
structure Near (t u : MSt 128 Nat) : Prop where
  x : ∀ n, n ≠ 9 → u.x n = t.x n
  m : u.m = t.m

theorem Near.refl (t : MSt 128 Nat) : Near t t := ⟨fun _ _ => rfl, rfl⟩

theorem Near.set {t u : MSt 128 Nat} (h : Near t u) (r : Rhs Nat) : Near t (Instr.exec u (.set 9 r)) :=
  ⟨fun n hn => (upd_ne _ _ hn).trans (h.x n hn), h.m⟩

/-- A choice on the value that x9 is set to. -/
theorem ends_choice {r : Rhs Nat} {op : CmpOp} {b : BitVec 64} {yes no : Arm} {t : MSt 128 Nat} {Q : MSt 128 Nat → Prop}
    (hf : okR [] r = true) (ho : r.Ok rd wr t) (hv : Allowed cpu (put 9 r))
    (h1 : op.eval (r.eval t) b = true → Ends rd wr cpu prog done yes (Instr.exec t (.set 9 r)) Q)
    (h0 : op.eval (r.eval t) b = false → Ends rd wr cpu prog done no (Instr.exec t (.set 9 r)) Q) :
    Ends rd wr cpu prog done (put 9 r ++ choose ⟨op, .reg 9, .imm b⟩ yes no) t Q := by
  have hc : (⟨op, .reg 9, .imm b⟩ : Cond Nat).eval (Instr.exec t (.set 9 r)) = op.eval (r.eval t) b := by
    simp only [Cond.eval, Opd.eval, Instr.exec, upd_same]
  refine (ends_put (by simp [okI, hf]) ho hv).seq ?_
  rintro _ rfl
  exact ends_choose rfl (fun h => h1 (hc.symm.trans h)) fun h => h0 (hc.symm.trans h)

theorem ends_guard {ps : List PTy} {xs : List Arg} {t : MSt 128 Nat} (ha : Regs t.x 0 ps xs) (hc : argCount ps < 9)
    {yes no : Arm} {Q : MSt 128 Nat → Prop} : ∀ {g : Guard}, g.all (·.ok ps) = true →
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

theorem ends_ran {is : Arm} {t : MSt 128 Nat} {P : BitVec 64 → FlatMem → Prop}
    (h : Ends rd wr cpu prog done is t fun t' => P (t'.x 0) t'.m) :
    Ends rd wr cpu prog done (ran is) t fun t' => t'.x 1 = 1 ∧ P (t'.x 0) t'.m := by
  refine h.seq fun t1 q => (ends_put rfl (by trivial) (.none rfl)).mono ?_
  rintro _ rfl
  exact ⟨upd_same t1.x 1 1, by simpa only [Instr.exec, upd_ne _ _ (show (0 : Nat) ≠ 1 by decide)] using q⟩

theorem ends_refuse {t : MSt 128 Nat} : Ends rd wr cpu prog done refuse t fun t' => t'.x 1 = 0 ∧ t'.x 0 = 0 := by
  refine (ends_put rfl (by trivial) (.none rfl)).seq ?_
  rintro _ rfl
  refine (ends_put rfl (by trivial) (.none rfl)).mono ?_
  rintro _ rfl
  exact ⟨upd_same (upd t.x 0 0) 1 0, (upd_ne (upd t.x 0 0) 0 (show (0 : Nat) ≠ 1 by decide)).trans (upd_same t.x 0 0)⟩

/-! ## The entry -/

/-- **Correctness of an entry, whatever its kernels are.** If `bytes` fit the task, then from every call, on a CPU with or
without SVE, every execution of the model returns to the caller. If the guard holds for the arguments, the status is 1 and
the result is that of the task; if not, the status is 0 and no byte has changed. -/
theorem fits_correct {T : Task} {bytes : List (BitVec 8)} (h : Meets T bytes) {cpu : Cpu} {xs : List Arg} (prog : CpuProgram)
    {s : St} (hs : Called cpu T xs s) (h4 : s.pc.toNat % 4 = 0) (hm : Mapped s.mem s.pc bytes) :
    Reaches cpu prog (Returned T xs s (s.regs.regs 30#5)) s := by
  obtain ⟨b, sv, kb, ks, h⟩ := h
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h8, hg⟩, hno⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i ws hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hd, -⟩ := h
  let t : MSt 128 Nat := ⟨rg s, fun n => vg s (16 + n), s.mem.read8⟩
  have hsim : Sim [] t s := ⟨fun _ _ => rfl, fun _ _ => rfl, nofun, rfl⟩
  have hf8 : argCount T.params ≤ T.feature := by simp only [Task.feature]; omega
  let Q : MSt 128 Nat → Prop := fun t' => t'.x 1 = (if T.guard.holds xs then 1 else 0) ∧
    (T.guard.holds xs = true → T.post xs (T.buffer s) (t'.x 0) t'.m) ∧ (T.guard.holds xs = false → t'.x 0 = 0)
  let wr : BitVec 64 → Prop := fun a => T.guard.holds xs = true ∧ Buffer T xs s a
  let rd : BitVec 64 → Prop := fun a => T.guard.holds xs = true ∧ (s.mem.perm a).r = true
  have hp : Perms rd wr s.mem := ⟨fun _ h => h.2, fun a h => hs.buffer h.1 a h.2⟩
  have hat := at_of_mapped h4 hm hw hd fun a (h : wr a) => (hs.buffer h.1 a h.2).2.2
  have run : ∀ {done : St → Prop} {is}, Kernel T is → T.guard.holds xs = true → Allowed cpu is →
      ∀ u, Near t u → Ends rd wr cpu prog done (ran is) u Q := by
    intro done is hk hgd hv u hu
    have ewr : wr = Buffer T xs s := funext fun a => propext ⟨And.right, fun h => ⟨hgd, h⟩⟩
    have erd : rd = fun a => (s.mem.perm a).r = true := funext fun a => propext ⟨And.right, fun h => ⟨hgd, h⟩⟩
    have ho : u.x (argCount T.params) = T.buffer s := hu.x _ (by omega)
    have ha : Args rd wr u.x u.m 0 T.params xs := by
      rw [ewr, erd, hu.m]
      exact args_congr (hs.data hgd) fun q hq => hu.x q (by omega)
    have := hk (prog := prog) (done := done) hs.regs.typed hgd hv ha (by rw [ho]; exact fun i hi => ⟨hgd, i, hi, rfl⟩)
    refine (ends_ran (P := T.post xs (u.x (argCount T.params))) this).mono fun t' ⟨q1, q2⟩ => ?_
    exact ⟨by rw [q1, hgd]; rfl, fun _ => ho ▸ q2, fun h => absurd (hgd.symm.trans h) (by decide)⟩
  have all : ∀ {done : St → Prop}, Ends rd wr cpu prog done (T.whole b sv) t Q := by
    intro done
    refine ends_guard (t := t) hs.regs (by omega) hg (fun hgd u hu => ?_) (fun hgd u _ => ?_) t (.refl t)
    · have base := run (done := done) kb hgd (.none hno)
      cases sv with
      | none => exact base u hu
      | some c =>
        refine ends_choice (by simp [okR, okO]; omega) trivial (.none rfl) (fun h => ?_) fun _ => base _ (hu.set _)
        refine run (ks c rfl) hgd (.sve (hs.feature ?_) _) _ (hu.set _)
        have h' : (rg s T.feature &&& sveBit != 0) = true := by
          rw [← show u.x T.feature = rg s T.feature from hu.x _ (by omega)]; exact h
        simpa using h'
    · exact ends_refuse.mono fun t' ⟨q1, q0⟩ =>
        ⟨by rw [q1, hgd]; rfl, fun h => absurd (hgd.symm.trans h) (by decide), fun _ => q0⟩
  refine all s hsim hs.running hp hat.left fun u t' ⟨q1, q2, q3⟩ h1 h2 h3 => ?_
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
