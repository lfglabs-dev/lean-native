import Entry.Call
import Entry.Rule

/-!
# Additions in front of an entry

A caller may have pointers to objects, while a task wants the address of what is behind their headers. `adds ms` adds
constants to argument registers. `checkMoved` accepts these instructions and then the bytes of an entry, and nothing else.
`moved_call_correct` is `call_correct` for such code: the task is about the state `moved ms s`, with the constants added.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- Registers and what is added to each. -/
abbrev Moves := List (Nat × BitVec 12)

def adds (ms : Moves) : Arm := ms.map fun m => .addSubImm .W64 .ADD (x m.1) (x m.1) m.2 false

/-- The state after the additions. -/
def moved : Moves → St → St
  | [], s => s
  | m :: ms, s => moved ms ((s.writeReg64 (x m.1) (s.readReg64 (x m.1) + m.2.setWidth 64)).advancePC)

/-- The bytes of the additions, then bytes that `rest` accepts. Only argument registers are changed. -/
def checkMoved (ms : Moves) (rest : List (BitVec 8) → Bool) (bytes : List (BitVec 8)) : Bool :=
  ms.all (fun m => decide (m.1 < 8)) && rest (bytes.drop (4 * ms.length)) &&
    match words (bytes.take (4 * ms.length)) with
    | some ws => ws.map decode == (adds ms).map some && (adds ms).mapM encode == some ws
    | none => false

/-- One accepted string of bytes, if `rest` accepts only one. For `rest = check p f k` that is so for one plan `p` and one choice of registers
`f` and `k` (`check_unique`); another choice may have other bytes, which are right too. -/
theorem checkMoved_unique {ms : Moves} {rest : List (BitVec 8) → Bool} (hr : ∀ a b, rest a = true → rest b = true → a = b)
    {b1 b2 : List (BitVec 8)} (h1 : checkMoved ms rest b1 = true) (h2 : checkMoved ms rest b2 = true) : b1 = b2 := by
  simp only [checkMoved, Bool.and_eq_true] at h1 h2
  obtain ⟨⟨-, r1⟩, h1⟩ := h1
  obtain ⟨⟨-, r2⟩, h2⟩ := h2
  split at h1
  case h_2 => cases h1
  rename_i hw1
  split at h2
  case h_2 => cases h2
  rename_i hw2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  have := h1.2.symm.trans h2.2
  cases this
  rw [← List.take_append_drop (4 * ms.length) b1, ← List.take_append_drop (4 * ms.length) b2, hr _ _ r1 r2,
    words_flat hw1, words_flat hw2]

/-- `compile`, with the additions in front. -/
def compileMoved (ms : Moves) (p : Plan) : Option Built := do
  let b ← compile p
  let front ← (adds ms).mapM encode
  let bytes := front.flatMap bytesOf ++ b.bytes
  if checkMoved ms (check p b.base b.sve) bytes then some { b with bytes } else none

/-! ## The state -/

theorem moved_facts : ∀ (ms : Moves) (s : St), (moved ms s).mem = s.mem ∧ (moved ms s).status = s.status ∧
    (moved ms s).sp = s.sp ∧ (moved ms s).vregs = s.vregs ∧ (moved ms s).pc = s.pc + ahead ms.length
  | [], s => ⟨rfl, rfl, rfl, rfl, by simp [moved, ahead]⟩
  | m :: ms, s => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := moved_facts ms ((s.writeReg64 (x m.1) (s.readReg64 (x m.1) + m.2.setWidth 64)).advancePC)
    refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
    show s.pc + 4#64 + _ = _
    rw [show (4#64) = ahead 1 from rfl, ahead_add, List.length_cons, Nat.add_comm]

/-- A register that is not an argument is as before. -/
theorem moved_other {r : BitVec 5} (hr : 8 ≤ r.toNat) : ∀ (ms : Moves) (s : St), ms.all (fun m => decide (m.1 < 8)) = true →
    (moved ms s).regs.regs r = s.regs.regs r
  | [], _, _ => rfl
  | m :: ms, s, h => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    refine (moved_other hr ms _ h.2).trans (rg_write_ne ?_)
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
where
  rg_write_ne {s : St} {n : Nat} {v : BitVec 64} (h : r ≠ BitVec.ofNat 5 n) :
      ((s.writeReg64 (x n) v).advancePC).regs.regs r = s.regs.regs r := by
    simp only [x, CpuState.writeReg64, CpuState.advancePC, RegFile.write]
    split
    · rfl
    · exact ite_eq_right h

theorem Same.moved {s s' : St} (h : Same s s') : ∀ {ms : Moves}, ms.all (fun m => decide (m.1 < 8)) = true →
    Same (moved ms s) (moved ms s')
  | [], _ => h
  | m :: ms, hm => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    refine Same.moved (ms := ms) (s := (s.writeReg64 (x m.1) (s.readReg64 (x m.1) + m.2.setWidth 64)).advancePC)
      (s' := (s'.writeReg64 (x m.1) (s'.readReg64 (x m.1) + m.2.setWidth 64)).advancePC)
      ⟨h.mem, h.status, h.sp, h.vregs, fun r hr => ?_⟩ hm.2
    have e : s'.readReg64 (x m.1) = s.readReg64 (x m.1) := by
      rw [read_x _ (by omega), read_x _ (by omega)]; exact h.rg (by omega)
    rw [e]
    simp only [x, CpuState.writeReg64, CpuState.advancePC, RegFile.write]
    split
    · exact h.reg r hr
    · dsimp only
      split
      · rfl
      · exact h.reg r hr

/-! ## The code -/

theorem adds_reach {wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop} : ∀ {ms : Moves} {s : St},
    At wr s.mem s.pc (adds ms) → s.status = .Running → Reaches cpu prog done (moved ms s) → Reaches cpu prog done s
  | [], _, _, _, k => k
  | m :: ms, s, h, hr, k => by
    refine h.step nofun nofun hr ?_
    rw [x_addI]
    exact adds_reach (ms := ms) h.tail hr k

theorem Mapped.take {m : Mem} {p : BitVec 64} {bytes : List (BitVec 8)} (h : Mapped m p bytes) (n : Nat) :
    Mapped m p (bytes.take n) := fun i b hb => h i b (by
  rw [List.getElem?_take] at hb
  split at hb
  · exact hb
  · cases hb)

theorem Mapped.drop {m : Mem} {p : BitVec 64} {bytes : List (BitVec 8)} (h : Mapped m p bytes) (n : Nat) :
    Mapped m (p + BitVec.ofNat 64 n) (bytes.drop n) := fun i b hb => by
  rw [Feas.add_ofNat]; exact h (n + i) b (by rwa [List.getElem?_drop] at hb)

/-- **Correctness with the additions in front.** -/
theorem moved_correct {T : Task} {ms : Moves} {rest : List (BitVec 8) → Bool} {bytes : List (BitVec 8)}
    (hr : ∀ b, rest b = true → Fits T b) (h : checkMoved ms rest bytes = true) {cpu : Cpu} {xs : List Arg} (prog : CpuProgram)
    {s : St} (hs : Called cpu T xs (moved ms s)) (h4 : s.pc.toNat % 4 = 0) (hm : Mapped s.mem s.pc bytes) :
    Reaches cpu prog (Returned T xs (moved ms s) (s.regs.regs 30#5)) s := by
  simp only [checkMoved, Bool.and_eq_true] at h
  obtain ⟨⟨h8, r⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i ws hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨f1, f2, -, -, f5⟩ := moved_facts ms s
  have hat := at_of_mapped (wr := fun _ => False) h4 (Mapped.take hm _) hw h.1 nofun
  refine adds_reach hat (f2.symm.trans hs.running) ?_
  have := fits_correct (hr _ r) prog hs (by rw [f5, ahead, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by rw [f1, f5]; exact Mapped.drop hm _)
  rwa [moved_other (by decide) ms s h8] at this

/-- **From a call site to the code.** Let `Image.check` accept the linked file with `code` in it, and let the loader and the
processor model agree on the memory. Each branch to the code that `Image.check` reports is the place of a call `u` in the
object `c` of a caller (`From`). A CPU there comes to the first byte of `code`, in a state with the same registers but x30. -/
theorem object_arrives {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hk : Image.check file name code allowed callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) :
    ∃ c ∈ callers, ∃ u, ∃ q ∈ rep.calls, q.site = site ∧ Image.From file name allowed rep.view c u q ∧
      ∀ {cpu : Cpu} {done : St → Prop} {s : St}, s.pc = BitVec.ofNat 64 (b + site) → Installed.Agree m s.mem →
        s.status = .Running →
        (∀ s', Same s s' → s'.regs.regs 30#5 =
            (if Image.isCall .aarch64 fun i => u.byte c (u.call + i) then s.pc + 4#64 else s.regs.regs 30#5) →
          s'.pc.toNat % 4 = 0 → Mapped s'.mem s'.pc (Installed.bits code) → Reaches cpu prog done s') →
        Reaches cpu prog done s := by
  have h := (Image.check_sound hk).2.2 hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hsite
  obtain ⟨c, hcs, u, hu⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hcs, u, q, hq, rfl, hu, fun {cpu done s} hpc hm hr k => ?_⟩
  obtain ⟨a, ha, hcopy, _⟩ := hu.copied
  have hkind := (hcopy hl).kind
  simp only [hv, ← Nat.add_assoc, show b + a + u.call = b + q.site by omega] at hkind
  rw [hv] at h
  rw [← hkind] at k
  refine Installed.reaches_step (h.calls _ (List.mem_map_of_mem hsite)) hm hr hpc cpu ?_
  generalize (Image.isCall .aarch64 fun i => m.byte (b + q.site + i)) = call at k
  have same := same_arrive call (BitVec.ofNat 64 (b + rep.addr)) s
  obtain ⟨h1, -, -, h30⟩ := Installed.arrive_facts call (BitVec.ofNat 64 (b + rep.addr)) s
  have h0 : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  obtain ⟨g1, g2⟩ := Installed.mapped_of_installed h hm h0
  exact k _ same h30 (by rw [h1]; exact g1) (by rw [h1, same.mem]; exact g2)

/-- **From the file to the result**, as `object_call_correct`, for code with additions in front of an entry. -/
theorem moved_object_correct {T : Task} {ms : Moves} {rest : List (BitVec 8) → Bool} (hr : ∀ b, rest b = true → Fits T b)
    {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : checkMoved ms rest (Installed.bits code) = true) (hk : Image.check file name code allowed callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) :
    ∃ c ∈ callers, ∃ u, ∃ q ∈ rep.calls, q.site = site ∧ Image.From file name allowed rep.view c u q ∧
      ∀ {cpu : Cpu} {xs : List Arg} {s : St}, s.pc = BitVec.ofNat 64 (b + site) → Installed.Agree m s.mem →
        Called cpu T xs (moved ms s) →
        Reaches cpu prog (Returned T xs (moved ms s)
          (if Image.isCall .aarch64 fun i => u.byte c (u.call + i) then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨c, hcs, u, q, hq, e, hu, k⟩ := object_arrives hk hv hl prog hsite
  have hc' := hc
  simp only [checkMoved, Bool.and_eq_true] at hc'
  have hf := (hr _ hc'.1.2).feature
  refine ⟨c, hcs, u, q, hq, e, hu, fun {cpu xs s} hpc hm hs => ?_⟩
  refine k hpc hm ((moved_facts ms s).2.1.symm.trans hs.running) fun s' same h30 g1 g2 => ?_
  have same' := same.moved hc'.1.1
  refine (moved_correct hr hc prog (same'.called hf hs) g1 g2).mono fun u hu => ?_
  rw [h30] at hu
  exact same'.returned hf hu

theorem moved_call_correct {T : Task} {ms : Moves} {rest : List (BitVec 8) → Bool} (hr : ∀ b, rest b = true → Fits T b)
    {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : checkMoved ms rest (Installed.bits code) = true) (hk : Image.check file name code allowed callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) {cpu : Cpu} {xs : List Arg} {s : St}
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : Called cpu T xs (moved ms s)) :
    ∃ call : Bool, Reaches cpu prog (Returned T xs (moved ms s) (if call then s.pc + 4#64 else s.regs.regs 30#5)) s :=
  let ⟨_, _, _, _, _, _, _, h⟩ := moved_object_correct hr hc hk hv hl prog hsite
  ⟨_, h hpc hm hs⟩

end Entry
