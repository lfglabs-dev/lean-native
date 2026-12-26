import Installed.Call
import Entry.Correct

/-!
# From an accepted file to a correct call of an entry

`call_correct` has no hypothesis about the sizes or the scalars of the arguments: the guard is in the bytes.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- The state after the branch, for the entry the same call. -/
structure Same (s s' : St) : Prop where
  mem : s'.mem = s.mem
  status : s'.status = s.status
  sp : s'.sp = s.sp
  vregs : s'.vregs = s.vregs
  reg : ∀ r : BitVec 5, r ≠ 30#5 → s'.regs.regs r = s.regs.regs r

theorem same_arrive (call : Bool) (t : BitVec 64) (s : St) : Same s (Installed.arrive call t s) := by
  cases call
  · exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    simp only [Installed.arrive, ite_true, CpuState.writeReg64, CpuState.setPC, RegFile.write]
    simp [hr]

variable {s s' : St} {T : Task} {xs : List Arg}

theorem Same.rg (h : Same s s') {n : Nat} (hn : n < 30) : ArmLower.rg s' n = ArmLower.rg s n := by
  refine h.reg _ fun e => ?_
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem Same.buffer (h : Same s s') (hk : argCount T.params < 30) : Buffer T xs s' = Buffer T xs s := by
  funext a
  simp only [Buffer, Task.buffer, h.rg hk]

theorem Same.called (h : Same s s') {cpu : Cpu} (hp : T.feature < 8) (hs : Called cpu T xs s) : Called cpu T xs s' := by
  have hc : argCount T.params < 9 := by simp only [Task.feature] at hp; omega
  have hr : ∀ q, q < 0 + argCount T.params → ArmLower.rg s' q = ArmLower.rg s q := fun q hq => h.rg (by omega)
  refine ⟨h.status.trans hs.running, hs.regs.congr hr, by rw [h.rg (by omega)]; exact hs.feature, fun hg => ?_, fun hg => ?_⟩
  · rw [h.mem, h.buffer (by omega)]; exact args_congr (hs.data hg) hr
  · rw [h.mem, h.buffer (by omega)]; exact hs.buffer hg

theorem Same.returned (h : Same s s') {ret : BitVec 64} {u : St} (hp : T.feature < 8) (hu : Returned T xs s' ret u) :
    Returned T xs s ret u := by
  have hc : argCount T.params < 9 := by simp only [Task.feature] at hp; omega
  have e : T.buffer s' = T.buffer s := h.rg (by omega)
  have m := hu.memory
  rw [h.mem, h.buffer (by omega)] at m
  refine ⟨hu.running, hu.pc, hu.status, by rw [← e]; exact hu.run, hu.notRun, m, hu.sp.trans h.sp, fun r h1 h2 => ?_,
    by rw [← h.vregs]; exact hu.savedD⟩
  refine (hu.saved r h1 h2).trans (h.reg r fun e => ?_)
  rw [e] at h2; exact absurd h2 (by decide)

theorem Meets.feature {bytes : List (BitVec 8)} (h : Meets T bytes) : T.feature < 8 := by
  obtain ⟨_, _, _, _, h⟩ := h
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- **From a call site to the code.** Let `Image.check` accept the linked file with `code` in it, and let the loader and the
processor model agree on the memory. Each branch to the code that `Image.check` reports is the place of a call `u` in the
object `c` of a caller (`From`). A CPU there comes to the first byte of `code`, in a state with the same registers but x30. -/
theorem object_arrives {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hk : Image.check file name code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) :
    ∃ c ∈ callers, ∃ u, Image.From file name rep.view c u site ∧
      ∀ {cpu : Cpu} {done : St → Prop} {s : St}, s.pc = BitVec.ofNat 64 (b + site) → Installed.Agree m s.mem →
        s.status = .Running →
        (∀ s', Same s s' → s'.regs.regs 30#5 =
            (if Image.isCall .aarch64 fun i => u.byte c (u.call + i) then s.pc + 4#64 else s.regs.regs 30#5) →
          s'.pc.toNat % 4 = 0 → Mapped s'.mem s'.pc (Installed.bits code) → Reaches cpu prog done s') →
        Reaches cpu prog done s := by
  have h := (Image.check_sound hk).2.2 hl
  obtain ⟨c, hcs, u, hu⟩ := (Image.callers_sound hk).2 site hsite
  refine ⟨c, hcs, u, hu, fun {cpu done s} hpc hm hr k => ?_⟩
  obtain ⟨a, ha, hcopy⟩ := hu.copied
  have hkind := (hcopy hl).kind
  simp only [hv, ← Nat.add_assoc, show b + a + u.call = b + site by omega] at hkind
  rw [hv] at h
  rw [← hkind] at k
  refine Installed.reaches_step (h.calls _ (List.mem_map_of_mem hsite)) hm hr hpc cpu ?_
  generalize (Image.isCall .aarch64 fun i => m.byte (b + site + i)) = call at k
  have same := same_arrive call (BitVec.ofNat 64 (b + rep.addr)) s
  obtain ⟨h1, -, -, h30⟩ := Installed.arrive_facts call (BitVec.ofNat 64 (b + rep.addr)) s
  have h0 : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  obtain ⟨g1, g2⟩ := Installed.mapped_of_installed h hm h0
  exact k _ same h30 (by rw [h1]; exact g1) (by rw [h1, same.mem]; exact g2)

/-- **From the file to the result, for all inputs.** Let the bytes `code` fit the task `T`, with any kernels,
let `Image.check` accept the linked file with `code` in it, and let the loader and the processor model agree on the memory.
Each branch to the entry that `Image.check` reports is the place of a call `u` in the object `c` of a caller (`From`). For
every call from there, the CPU, with or without SVE, comes back after finitely many steps: to the next instruction if the
branch in the object is a `bl`, to the caller's caller if it is a `b`. If the guard holds, the status is 1 and the result
is that of the task; if not, the status is 0 and memory is as it was. -/
theorem object_call_correct {T : Task} {file name code : ByteArray} {callers : List ByteArray}
    {rep : Image.Report} (hc : Meets T (Installed.bits code))
    (hk : Image.check file name code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) :
    ∃ c ∈ callers, ∃ u, Image.From file name rep.view c u site ∧
      ∀ {cpu : Cpu} {xs : List Arg} {s : St}, s.pc = BitVec.ofNat 64 (b + site) → Installed.Agree m s.mem →
        Called cpu T xs s →
        Reaches cpu prog (Returned T xs s
          (if Image.isCall .aarch64 fun i => u.byte c (u.call + i) then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨c, hcs, u, hu, k⟩ := object_arrives hk hv hl prog hsite
  refine ⟨c, hcs, u, hu, fun {cpu xs s} hpc hm hs => k hpc hm hs.running fun s' same h30 g1 g2 => ?_⟩
  refine (fits_correct hc prog (same.called hc.feature hs) g1 g2).mono fun u hu => ?_
  rw [h30] at hu
  exact same.returned hc.feature hu

/-- The same without the object: some direct branch, `bl` or `b`. `object_call_correct` says which. -/
theorem call_correct {T : Task} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : Meets T (Installed.bits code)) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) {cpu : Cpu} {xs : List Arg} {s : St}
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : Called cpu T xs s) :
    ∃ call : Bool, Reaches cpu prog (Returned T xs s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s :=
  let ⟨_, _, _, _, h⟩ := object_call_correct hc hk hv hl prog hsite
  ⟨_, h hpc hm hs⟩

end Entry
