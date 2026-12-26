import Installed.Call
import Entry.Correct

/-!
# From an accepted file to a correct call of an entry

`call_correct` has no hypothesis about the sizes or the scalars of the arguments: the guard is in the bytes.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach
open LeanNative.Loop hiding St

theorem Regs.congr {A B : Nat → BitVec 64} {p : Nat} {ps : List PTy} {xs : List Arg} (h : Regs A p ps xs) :
    (∀ q, q < p + argCount ps → B q = A q) → Regs B p ps xs := by
  induction h with
  | nil => intro _; exact .nil
  | word hv _ ih =>
    intro e
    simp only [argCount] at e
    exact .word (by rw [e _ (by omega)]; exact hv) (ih fun q hq => e q (by omega))
  | bytes hs _ ih =>
    intro e
    simp only [argCount] at e
    exact .bytes (by rw [e _ (by omega)]; exact hs) (ih fun q hq => e q (by omega))

theorem args_congr {rd wr : BitVec 64 → Prop} {A B : Nat → BitVec 64} {m : FlatMem} {p : Nat} {ps : List PTy}
    {xs : List Arg} (h : Args rd wr A m p ps xs) : (∀ q, q < p + argCount ps → B q = A q) → Args rd wr B m p ps xs := by
  induction h with
  | nil => intro _; exact .nil
  | word hv _ ih =>
    intro e
    simp only [argCount] at e
    exact .word (by rw [e _ (by omega)]; exact hv) (ih fun q hq => e q (by omega))
  | bytes h1 h2 h3 _ ih =>
    intro e
    simp only [argCount] at e
    exact .bytes (by rw [e _ (by omega)]; exact h1) (by rw [e _ (by omega)]; exact h2)
      (by rw [e _ (by omega)]; exact h3) (ih fun q hq => e q (by omega))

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

variable {s s' : St} {p : Plan} {xs : List Arg}

theorem Same.rg (h : Same s s') {n : Nat} (hn : n < 30) : ArmLower.rg s' n = ArmLower.rg s n := by
  refine h.reg _ fun e => ?_
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem Same.buffer (h : Same s s') {k : K} (hk : argCount k.params < 30) : Buffer k xs s' = Buffer k xs s := by
  funext a
  simp only [Buffer, outPtr, h.rg hk]

theorem Same.called (h : Same s s') {cpu : Cpu} (hp : p.feature < 8) (hs : Called cpu p xs s) : Called cpu p xs s' := by
  have hc : argCount p.base.params < 9 := by simp only [Plan.feature, abiArgs] at hp; omega
  have hr : ∀ q, q < 0 + argCount p.base.params → ArmLower.rg s' q = ArmLower.rg s q := fun q hq => h.rg (by omega)
  refine ⟨h.status.trans hs.running, hs.regs.congr hr, by rw [h.rg (by omega)]; exact hs.feature, fun hg => ?_, fun hg => ?_⟩
  · rw [h.mem, h.buffer (by omega)]; exact args_congr (hs.data hg) hr
  · rw [h.mem, h.buffer (by omega)]; exact hs.buffer hg

theorem Same.returned (h : Same s s') {ret : BitVec 64} {u : St} (hp : p.feature < 8) (hu : Returned p xs s' ret u) :
    Returned p xs s ret u := by
  have hc : argCount p.base.params < 9 := by simp only [Plan.feature, abiArgs] at hp; omega
  have e : outPtr p.base s' = outPtr p.base s := h.rg (by omega)
  have m := hu.memory
  rw [h.mem, h.buffer (by omega)] at m
  refine ⟨hu.running, hu.pc, hu.status, by rw [← e]; exact hu.run, hu.notRun, m, hu.sp.trans h.sp, fun r h1 h2 => ?_,
    by rw [← h.vregs]; exact hu.savedD⟩
  refine (hu.saved r h1 h2).trans (h.reg r fun e => ?_)
  rw [e] at h2; exact absurd h2 (by decide)

theorem check_feature {f g : Found} {bytes : List (BitVec 8)} (h : check p f g bytes = true) : p.feature < 8 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- **From the file to the result, for all inputs.** Let the checker of entries accept the bytes `code` for the rule `r`,
let `Image.check` accept the linked file with `code` in it, and let the loader and the processor model agree on the memory.
Each branch to the entry that `Image.check` reports is the place of a call `u` in the object `c` of a caller (`From`). For
every call from there, the CPU, with or without SVE, comes back after finitely many steps: to the next instruction if the
branch in the object is a `bl`, to the caller's caller if it is a `b`. If the guard holds, the status is 1 and the result
is `K.denote`; if not, the status is 0 and memory is as it was. -/
theorem object_call_correct {r : Rule} {f g : Found} {file name code : ByteArray} {callers : List ByteArray}
    {rep : Image.Report} (hc : check r.toPlan f g (Installed.bits code) = true)
    (hk : Image.check file name code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) :
    ∃ c ∈ callers, ∃ u, Image.From file name rep.view c u site ∧
      ∀ {cpu : Cpu} {xs : List Arg} {s : St}, s.pc = BitVec.ofNat 64 (b + site) → Installed.Agree m s.mem →
        Called cpu r.toPlan xs s →
        Reaches cpu prog (Returned r.toPlan xs s
          (if Image.isCall .aarch64 fun i => u.byte c (u.call + i) then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  have h := (Image.check_sound hk).2.2 hl
  obtain ⟨c, hcs, u, hu⟩ := (Image.callers_sound hk).2 site hsite
  refine ⟨c, hcs, u, hu, fun {cpu xs s} hpc hm hs => ?_⟩
  obtain ⟨a, ha, hcopy⟩ := hu.copied
  have hkind := (hcopy hl).kind
  simp only [hv, ← Nat.add_assoc, show b + a + u.call = b + site by omega] at hkind
  rw [hv] at h
  rw [← hkind]
  refine Installed.reaches_step (h.calls _ (List.mem_map_of_mem hsite)) hm hs.running hpc cpu ?_
  generalize (Image.isCall .aarch64 fun i => m.byte (b + site + i)) = call
  have same := same_arrive call (BitVec.ofNat 64 (b + rep.addr)) s
  obtain ⟨h1, -, -, h30⟩ := Installed.arrive_facts call (BitVec.ofNat 64 (b + rep.addr)) s
  have h0 : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  obtain ⟨g1, g2⟩ := Installed.mapped_of_installed h hm h0
  have h8 := check_feature hc
  refine (check_correct hc prog (same.called h8 hs) (by rw [h1]; exact g1) (by rw [h1, same.mem]; exact g2)).mono
    fun u hu => ?_
  rw [h30] at hu
  exact same.returned h8 hu

/-- The same without the object: some direct branch, `bl` or `b`. `object_call_correct` says which. -/
theorem call_correct {r : Rule} {f g : Found} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check r.toPlan f g (Installed.bits code) = true) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) {cpu : Cpu} {xs : List Arg} {s : St}
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : Called cpu r.toPlan xs s) :
    ∃ call : Bool, Reaches cpu prog (Returned r.toPlan xs s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s :=
  let ⟨_, _, _, _, h⟩ := object_call_correct hc hk hv hl prog hsite
  ⟨_, h hpc hm hs⟩

end Entry
