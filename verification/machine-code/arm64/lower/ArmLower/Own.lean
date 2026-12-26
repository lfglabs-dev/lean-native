import ArmLower.Search
import LeanNative.Roadmap.Loop.Mach.Own
import LeanNative.Roadmap.Loop.WrapCompactArm

/-!
# Programs that fill a caller's buffer, without clearing it first

`compile` clears the buffer, because `K.denote` starts from zeros. `compileOn` does not. `compileOn_correct` is about
`K.denoteOn`: the result for the bytes that are in the buffer at the call. For a program that gives the same result on
every content this is as strong as `compile_correct`.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-- The content of the caller's buffer. -/
def present (k : K) (xs : List Arg) (s : St) : ByteArray := bytesAt s.mem.read8 (outPtr k s) (k.outSize xs).toNat

/-- As `check`, with the code of `compOn`. -/
def checkOn (k : K) (f : Found) (bytes : List (BitVec 8)) : Bool :=
  sup k && k.out.isInto && decide (abiArgs k ≤ 8) && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 &&
    match assign f.at (optimize f.level (compOn f.zero k)) f.heads [(false, .res)], words bytes with
    | some (c, L), some ws =>
      fit (preds c) c && entryOk f.at L && ws.map decode == (emitAll c ++ [Instr.ret (x 30)]).map some
    | _, _ => false

/-- As `After`, with the result for the bytes that were in the buffer. -/
structure AfterOn (k : K) (xs : List Arg) (s u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = s.regs.regs 30#5
  result : Result (outPtr k s) (u.regs.regs 0#5) u.mem.read8 (.buf (k.denoteOn xs (present k xs s)))
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧ (¬ Buffer k xs s a → u.mem.cells a = s.mem.cells a)
  sp : u.sp = s.sp
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 30 → u.regs.regs r = s.regs.regs r
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

/-- As `check_correct`. The premise `hb` says that the body stays in bounds on the bytes that are in the buffer. -/
theorem checkOn_correct {k : K} {f : Found} {bytes : List (BitVec 8)} (h : checkOn k f bytes = true)
    {xs : List Arg} (prog : CpuProgram) {s : St} (hb : (k.runOn xs (present k xs s)).ok = true)
    (hs : Before k xs bytes s) : StepReaches prog (AfterOn k xs s) s := by
  simp only [checkOn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hk, hi⟩, -⟩, hz⟩, hres⟩, h⟩ := h
  split at h
  · rename_i c L ws hc hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hfit, hent⟩, hd⟩ := h
    have hbuf : Span (Buffer k xs s) (rg s (argCount k.params)) (k.outSize xs).toNat := fun i hi => ⟨i, hi, rfl⟩
    obtain ⟨t', hr, hres'⟩ := compOn_runs hk hi f.zero (fun r hr p e => by
      rw [List.any_eq_false] at hz
      exact hz r hr (by rw [e]; rfl)) hb hs.args hbuf
    obtain ⟨t0, hr, hres0, hmem0⟩ := optimize_runs f.level hr
    let t : MSt Nat := ⟨rg s, fun n => if n < 16 then vg s (16 + n) else BitVec.allOnes 128, s.mem.read8⟩
    have ha : Agree f.at L ⟨initX (rg s), fun _ => 0, s.mem.read8⟩ t := by
      have hent := List.all_eq_true.1 hent
      refine ⟨fun r hr => ?_, fun r hr => ?_, rfl⟩
      · have := hent _ hr
        cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at this
        rename_i p
        show rg s (f.at (.arg p)) = rg s p
        rw [this.1]
      · have := hent _ hr
        simp at this
    obtain ⟨u', hu, ha'⟩ := assign_runs hr hc ha
    have hp : Perms (fun a => (s.mem.perm a).r = true) (Buffer k xs s) s.mem := ⟨fun _ h => h, hs.buffer⟩
    have hat := at_of_mapped hs.aligned hs.mapped hw hd fun a h => (hs.buffer a h).2.2
    refine emitAll_reaches hu hfit (fun _ _ => rfl) (fun _ hn => (ite_eq_left hn).symm) (fun _ hn => ite_eq_right (Nat.not_lt.2 hn)) rfl
      hs.running hp hat fun u h1 h2 h3 => ?_
    refine h3.step nofun (h2.status.trans hs.running) (.here ?_)
    have h30 : u.readReg64 (x 30) = s.regs.regs 30#5 :=
      (read_x u (by omega)).trans (h2.reg 30 (by omega) (by omega))
    refine ⟨h2.status.trans hs.running, h30, ?_, fun a => ⟨h2.mem.perm a, h2.mem.cell a⟩, h2.sp, fun r h18 _ => ?_,
      fun r h8 h15 => ?_⟩
    · have e0 : rg u 0 = t'.x .res := by
        rw [h1.x 0 (by omega), ← hres0, ← ha'.x .res (by simp), hres]
      have em : u.mem.read8 = t'.m := h1.m.symm.trans (ha'.m.trans hmem0)
      show Result _ (rg u 0) u.mem.read8 _
      rw [e0, em]; exact hres'
    · have := h2.reg r.toNat h18 r.isLt
      show u.regs.regs r = _
      simpa only [rg, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this
    · have := h2.vreg r.toNat h8 (by omega)
      simp only [vg, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact congrArg (·.setWidth 64) this
  · cases h

/-! ## The compiler, as in `Search.lean` -/

def searchOn (k : K) (level : Nat := 2) : Found :=
  let zero := unset (compOn [] k)
  allot level zero (optimize level (compOn zero k))

def compileOnAt (k : K) (level : Nat) : Option (List (BitVec 8)) := do
  let f := searchOn k level
  let bytes ← assemble (optimize level (compOn f.zero k)) f
  if checkOn k f bytes then some bytes else none

def compileOn (k : K) : Option (List (BitVec 8)) := versions.findSome? fun (n, l) => compileOnAt (k.unroll n) l

/-- **Correctness of the compiler.** -/
theorem compileOn_correct {k : K} {bytes : List (BitVec 8)} (h : compileOn k = some bytes) {xs : List Arg}
    (prog : CpuProgram) {s : St} (hb : (k.runOn xs (present k xs s)).ok = true) (hs : Before k xs bytes s) :
    StepReaches prog (AfterOn k xs s) s := by
  obtain ⟨⟨n, l⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [compileOnAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · cases h
    have e := K.unroll_runOn n hb
    refine (checkOn_correct (by assumption) prog ((congrArg LeanNative.Loop.St.ok e).trans hb) (hs.unroll n)).mono
      fun u hu => ⟨hu.running, hu.pc, ?_, hu.memory, hu.sp, hu.saved, hu.savedD⟩
    have ed : (k.unroll n).denoteOn xs (present k xs s) = k.denoteOn xs (present k xs s) :=
      congrArg (fun t : LeanNative.Loop.St => t.bufs.get 0) e
    exact ed ▸ hu.result
  · cases h

/-! ## The filter -/

open LeanNative.Loop.Compact (Pred Filters result image)

/-- **What the bytes of a filter do**, at each call that the wrapper makes: the buffer holds size, capacity and boxed
elements of the filtered array. -/
theorem filter_bytes {p : Pred} {k : K} (hk : Filters p k) {bytes : List (BitVec 8)} (h : compileOn k = some bytes)
    (prog : CpuProgram) {a : ByteArray} (ha : a.size < 2 ^ 60) {s : St} (hs : Before k [.bytes a] bytes s) :
    StepReaches prog (fun u => AfterOn k [.bytes a] s u ∧ ∀ i, i < 16 + (result p a).size * 8 →
      u.mem.read8 (outPtr k s + BitVec.ofNat 64 i) = (getB (image (result p a) (a.size / 4)) i).toBitVec) s := by
  have hz : (k.outSize [.bytes a]).toNat = 16 + 8 * (a.size / 4) := by
    have e : k.outSize [.bytes a] = 16#64 + 8#64 * (BitVec.ofNat 64 a.size / 4#64) := by
      unfold K.outSize
      rw [hk.size, hk.params]
      rfl
    rw [e, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv]
    have n : (BitVec.ofNat 64 a.size).toNat = a.size :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega))
    rw [n, show (16#64).toNat = 16 from rfl,
      show (8#64).toNat = 8 from rfl, show (4#64).toNat = 4 from rfl]
    omega
  have hb := (size_bytesAt s.mem.read8 (outPtr k s) (k.outSize [.bytes a]).toNat).trans hz
  obtain ⟨r1, _, r3⟩ := hk.run a (present k [.bytes a] s) ha hb
  refine (compileOn_correct h prog r1 hs).mono fun u hu => ⟨hu, fun i hi => ?_⟩
  have hle : (result p a).size ≤ a.size / 4 := by
    rw [LeanNative.Loop.Compact.result_size]; exact LeanNative.Loop.Compact.kept_le p a _
  rw [← r3 i hi]
  refine hu.result.2 i ?_
  rw [K.denoteOn_size]
  exact Nat.lt_of_lt_of_eq (by omega) hb.symm

end ArmLower

#print axioms ArmLower.compileOn_correct
#print axioms ArmLower.filter_bytes
