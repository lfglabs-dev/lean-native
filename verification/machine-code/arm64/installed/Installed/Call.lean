import ArmLower.Search
import Image.Proof

/-!
# From an accepted file to a correct call on ARM64

`call_correct`: at every call that the checker followed, the processor model goes to the proved bytes and comes back with
the result of `K.denote`. `object_call_correct` adds that the branch is the one in the object of the caller.
-/

namespace Installed

open Arm64 AsmCore Feas ArmLower LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- The memory of the processor model is the one that the loader made. -/
def Agree (m : Image.Memory) (mem : Mem) : Prop :=
  ∀ a, a < 2 ^ 64 → mem.read8 (BitVec.ofNat 64 a) = (m.byte a).toBitVec ∧
    (mem.perm (BitVec.ofNat 64 a)).r = m.r a ∧ (mem.perm (BitVec.ofNat 64 a)).x = m.x a

def bits (code : ByteArray) : List (BitVec 8) := code.data.toList.map (·.toBitVec)

/-- What the checker found is what `Before` asks of the code. -/
theorem mapped_of_installed {code : ByteArray} {m : Image.Memory} {a : Nat} {sites : List Nat}
    (h : Image.Installed .aarch64 code m a sites) {mem : Mem} (hm : Agree m mem) (h0 : 0 < code.size) :
    (BitVec.ofNat 64 a).toNat % 4 = 0 ∧ Mapped mem (BitVec.ofNat 64 a) (bits code) := by
  have h1 := h.aligned
  have h2 := h.fits
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]; omega, fun i b hi => ?_⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, code.data.toList[i]? = some u ∧ u.toBitVec = b := by
    simpa [bits, List.getElem?_map, Option.map_eq_some_iff] using hi
  obtain ⟨hlt, hu⟩ := List.getElem?_eq_some_iff.1 hu
  have hlt : i < code.size := by simpa using hlt
  have := hm (a + i) (by omega)
  rw [← BitVec.ofNat_add, this.1, this.2.1, this.2.2, h.bytes i hlt]
  refine ⟨?_, (h.perms i hlt).1, (h.perms i hlt).2.2⟩
  rw [← hu]; rfl

/-! ## The branch -/

theorem class_ne {w mask c : BitVec 32} {hi : BitVec 6} (h : w.extractLsb' 26 6 = hi)
    (hc : (hi &&& mask.extractLsb' 26 6) ≠ c.extractLsb' 26 6) : ((w &&& mask) == c) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  exact hc (by rw [BitVec.extractLsb'_and, h])

theorem decode_branch {w : BitVec 32} {l : Bool} (h : w.extractLsb' 26 6 = BitVec.ofBool l ++ 5#5) :
    decode w = some (if l then .bl ((w.extractLsb' 0 26).signExtend 64 <<< 2) else .b ((w.extractLsb' 0 26).signExtend 64 <<< 2)) := by
  have h31 : w.getLsbD 31 = l := by
    have := congrArg (·.getLsbD 5) h
    cases l <;> simpa using this
  have h0 : (w == 0xd503201f#32) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; cases l <;> exact absurd h (by decide)
  have yes : ((w &&& 0x7c000000#32) == 0x14000000#32) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h26 : i < 26
    · have : (0x7c000000#32).getLsbD i = false ∧ (0x14000000#32).getLsbD i = false := by
        revert i; decide
      simp [this]
    · have := congrArg (·.getLsbD (i - 26)) h
      have e : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> cases l <;> first | (simp; done) | simpa using this
  have no {mask c : BitVec 32} (hc : ∀ l, ((BitVec.ofBool l ++ 5#5) &&& mask.extractLsb' 26 6) ≠ c.extractLsb' 26 6) :
      ((w &&& mask) == c) = false := class_ne h (hc l)
  unfold decode
  simp only [h0, no (mask := 0xffe0001f#32) (c := 0xd4000001#32) (by decide),
    no (mask := 0xffe0001f#32) (c := 0xd4200000#32) (by decide),
    no (mask := 0xfffff01f#32) (c := 0xd503201f#32) (by decide),
    no (mask := 0xffff0000#32) (c := 0x00000000#32) (by decide),
    no (mask := 0xffffffe0#32) (c := 0xd50b7420#32) (by decide),
    no (mask := 0x1f000000#32) (c := 0x10000000#32) (by decide),
    no (mask := 0x1f800000#32) (c := 0x11000000#32) (by decide),
    no (mask := 0x1f800000#32) (c := 0x12000000#32) (by decide),
    no (mask := 0x1f800000#32) (c := 0x12800000#32) (by decide),
    no (mask := 0x1f800000#32) (c := 0x13000000#32) (by decide),
    no (mask := 0x7f800000#32) (c := 0x13800000#32) (by decide), yes, h31, Bool.false_and, Bool.false_eq_true, ite_false,
    ite_true]
  cases l <;> rfl

/-- The state after a direct branch to `t`: a call keeps the address of the next instruction in x30. -/
def arrive (call : Bool) (t : BitVec 64) (s : St) : St :=
  if call then (s.writeReg64 Reg.lr (s.pc + 4#64)).setPC t else s.setPC t

theorem arrive_facts (call : Bool) (t : BitVec 64) (s : St) :
    (arrive call t s).pc = t ∧ (arrive call t s).mem = s.mem ∧ (arrive call t s).status = s.status ∧
      ((arrive call t s).regs.regs 30#5 = if call then s.pc + 4#64 else s.regs.regs 30#5) := by
  cases call <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;> simp [arrive, CpuState.writeReg64, CpuState.setPC, RegFile.write]

theorem offset_eq (w : BitVec 32) :
    (w.extractLsb' 0 26).signExtend 64 <<< 2 = BitVec.ofInt 64 (4 * Image.signed 26 (w.toNat % 2 ^ 26)) := by
  have h : (w.extractLsb' 0 26).toInt = Image.signed 26 (w.toNat % 2 ^ 26) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    unfold Image.signed
    split <;> split <;> omega
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.signExtend, h, Int.mul_comm, BitVec.ofInt_mul]
  rfl

/-- What the processor model finds at a call that the checker followed: a direct branch to `t`, a call or a jump. -/
theorem fetch_branch {m : Image.Memory} {a t : Nat} (h : Image.Reaches .aarch64 m a t) {s : St} (hm : Agree m s.mem)
    (hpc : s.pc = BitVec.ofNat 64 a) (prog : CpuProgram) :
    ∃ i, prog.fetchMem s.mem s.pc = some i ∧ i ≠ .system false 0#16 ∧ needsSve i = false ∧
      execInstPure i s = arrive (Image.isCall .aarch64 fun i => m.byte (a + i)) (BitVec.ofNat 64 t) s := by
  obtain ⟨ha, hf, hb, hp⟩ := h
  simp only [Image.Machine.branchAlign, Image.Machine.branchSize] at ha hf hp
  have byte : ∀ i < 4, s.mem.read8 (s.pc + BitVec.ofNat 64 i) = (m.byte (a + i)).toBitVec ∧
      (s.mem.perm (s.pc + BitVec.ofNat 64 i)).x = true := fun i hi => by
    have := hm (a + i) (by omega)
    rw [hpc, ← BitVec.ofNat_add]
    exact ⟨this.1, this.2.2.trans (hp i hi).2.2⟩
  have hx : s.mem.canExec s.pc 4 = true := (canExec_iff _ _ _).2 fun i hi => (byte i hi).2
  have hw : (s.mem.read32 s.pc).toNat = (m.byte (a + 0)).toNat + 2 ^ 8 * (m.byte (a + (0 + 1))).toNat +
      2 ^ 16 * (m.byte (a + (0 + 2))).toNat + 2 ^ 24 * (m.byte (a + (0 + 3))).toNat := by
    have h0 := (byte 0 (by omega)).1; have h1 := (byte 1 (by omega)).1
    have h2 := (byte 2 (by omega)).1; have h3 := (byte 3 (by omega)).1
    simp only [Mem.read32]
    rw [h0, h1, h2, h3]
    simp only [BitVec.toNat_append, Nat.shiftLeft_eq, UInt8.toNat_toBitVec]
    have b0 := (m.byte (a + 0)).toNat_lt; have b1 := (m.byte (a + 1)).toNat_lt
    have b2 := (m.byte (a + 2)).toNat_lt
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    simp only [Nat.shiftLeft_eq, Nat.zero_add]
    omega
  simp only [Image.branch] at hb
  rw [← hw] at hb
  unfold Image.armBranch at hb
  generalize hread : s.mem.read32 s.pc = w at hw hb
  split at hb
  case isFalse => cases hb
  rename_i hc
  obtain ⟨l, hl, hlast⟩ : ∃ l, w.extractLsb' 26 6 = BitVec.ofBool l ++ 5#5 ∧ l = decide (2 ^ 31 ≤ w.toNat) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    have e : (w.extractLsb' 26 6).toNat = w.toNat / 2 ^ 26 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have := w.isLt; omega
    rcases hc with hc | hc
    · exact ⟨true, BitVec.eq_of_toNat_eq (by rw [e, hc]; rfl), (decide_eq_true (by omega)).symm⟩
    · exact ⟨false, BitVec.eq_of_toNat_eq (by rw [e, hc]; rfl), (decide_eq_false (by omega)).symm⟩
  have ht : s.pc + (w.extractLsb' 0 26).signExtend 64 <<< 2 = BitVec.ofNat 64 t := by
    rw [offset_eq, Option.some.inj hb, hpc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1; omega
  have hkind : l = Image.isCall .aarch64 (fun i => m.byte (a + i)) := by
    have b0 := (m.byte (a + 0)).toNat_lt; have b1 := (m.byte (a + 1)).toNat_lt
    have b2 := (m.byte (a + 2)).toNat_lt
    simp only [Nat.zero_add] at hw
    rw [hlast, Image.isCall, decide_eq_decide]
    omega
  have hf' : prog.fetchMem s.mem s.pc = decode w := by
    have h4 : s.pc.toNat % 4 = 0 := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]; exact ha
    simp only [CpuProgram.fetchMem, h4, hx, hread]; simp
  rw [decode_branch hl] at hf'
  rw [← hkind]
  refine ⟨_, hf', by cases l <;> nofun, by cases l <;> rfl, ?_⟩
  cases l <;> simp only [arrive, ← ht] <;> rfl

/-- One step of the processor model at a call that the checker followed. -/
theorem reaches_step {m : Image.Memory} {a t : Nat} (h : Image.Reaches .aarch64 m a t) {s : St} (hm : Agree m s.mem)
    (hr : s.status = .Running) (hpc : s.pc = BitVec.ofNat 64 a) (cpu : Cpu)
    {prog : CpuProgram} {done : St → Prop}
    (k : Reaches cpu prog done (arrive (Image.isCall .aarch64 fun i => m.byte (a + i)) (BitVec.ofNat 64 t) s)) :
    Reaches cpu prog done s := by
  obtain ⟨i, hf, hn, hv, he⟩ := fetch_branch h hm hpc prog
  exact fetched hf hn (by rw [hv]; nofun) hr (by rw [he]; exact k)

/-- **From the file to the result.** Let `compile` make the bytes `code` for the program `k`, let `check` accept the linked
file, and let the loader and the processor model agree on the memory. Each branch that the checker reports (`r.sites`) is
the place of a call `u` in the object `c` of a caller (`From`). There the model goes to the kernel, with the link register
set as by the instruction in this object: `bl` sets it to the next instruction, `b` (a tail call) keeps it. If the
arguments are then in place, the model reaches a state after the kernel's return, with the result `k.denote xs`. The kernel
returns to the link register that it was entered with, so after a `b` this is not the instruction after the branch. -/
theorem object_call_correct {k : K} {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P f r.view b m)
    {xs : List Arg} (hi : k.inBounds xs = true) (prog : CpuProgram) {site : Nat} (hs : site ∈ r.sites) {s : St}
    (hr : s.status = .Running) (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Agree m s.mem) :
    ∃ c ∈ callers, ∃ u, ∃ q ∈ r.calls, q.site = site ∧ Image.From f name allowed r.view c u q ∧
      let s' := arrive (Image.isCall .aarch64 fun i => u.byte c (u.call + i)) (BitVec.ofNat 64 (b + r.addr)) s
      Args (fun a => (s'.mem.perm a).r = true) (Buffer k xs s') (rg s') s'.mem.read8 0 k.params xs →
      (∀ a, Buffer k xs s' a → (s'.mem.perm a).r = true ∧ (s'.mem.perm a).w = true ∧ (s'.mem.perm a).x = false) →
      StepReaches prog (After k xs s') s := by
  have h := (Image.check_sound hk).2.2 hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, hc', u, hu⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hc', u, q, hq, rfl, hu, ?_⟩
  obtain ⟨a, ha, hcopy, _⟩ := hu.copied
  have hkind := (hcopy hl).kind
  simp only [hv, ← Nat.add_assoc, show b + a + u.call = b + q.site by omega] at hkind
  rw [hv] at h
  rw [← hkind]
  refine fun ha hb => (reaches_step (h.calls _ (List.mem_map_of_mem hs)) hm hr hpc ⟨true⟩ ?_).model
  obtain ⟨h1, h2, h3, _⟩ := arrive_facts (Image.isCall .aarch64 fun i => m.byte (b + q.site + i))
    (BitVec.ofNat 64 (b + r.addr)) s
  have h0 : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  obtain ⟨g1, g2⟩ := mapped_of_installed h hm h0
  exact .of_model (compile_correct hc hi prog ⟨h3.trans hr, by rw [h1]; exact g1, by rw [h1, h2]; exact g2, ha, hb⟩)

/-- The same without the object: some direct branch, `bl` or `b`. `object_call_correct` says which. -/
theorem call_correct {k : K} {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P f r.view b m)
    {xs : List Arg} (hi : k.inBounds xs = true) (prog : CpuProgram) {site : Nat} (hs : site ∈ r.sites) {s : St}
    (hr : s.status = .Running) (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Agree m s.mem) :
    ∃ call, let s' := arrive call (BitVec.ofNat 64 (b + r.addr)) s
      Args (fun a => (s'.mem.perm a).r = true) (Buffer k xs s') (rg s') s'.mem.read8 0 k.params xs →
      (∀ a, Buffer k xs s' a → (s'.mem.perm a).r = true ∧ (s'.mem.perm a).w = true ∧ (s'.mem.perm a).x = false) →
      StepReaches prog (After k xs s') s :=
  let ⟨_, _, _, _, _, _, _, h⟩ := object_call_correct hc hk hv hl hi prog hs hr hpc hm
  ⟨_, h⟩

end Installed
