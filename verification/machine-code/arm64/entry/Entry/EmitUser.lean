import Entry.EmitTask
import Entry.SlotUser

/-!
# The machine code computes the user's function on Lean array objects, for every filter with a body and every map

`emit_correct` is `program_correct` of `SlotUser.lean` for every function `prog` of a program that equals `emit c g`, with any condition `c`
and any body `g`. `build-exe` proves that equation for each program and the kernel checks it (`Rules/Gate.lean`). What the theorem leaves to
the caller is said in `SlotUser.lean`.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)

variable {name : String} {c : Term 32 .cond} {g : Term 32 .word} {cs : Option (List Nat)} {cpu : Cpu} {xs : Array UInt32} {s u : St}

theorem slotOf_tag (x : UInt32) : slotOf x = tag x.toBitVec :=
  BitVec.eq_of_toNat_eq ((slotOf_toNat x).trans (tag_toNat _).symm)

theorem num_slots {i : Nat} (h : i < xs.size) : num (rd .i64 (slotBytes xs) i) = xs[i].toBitVec := by
  rw [word_slots xs h]; exact slotOf_num _

theorem good_slots (xs : Array UInt32) : Tagged (slotBytes xs) xs.size := fun i h => by
  rw [num_slots h, word_slots xs h, slotOf_tag]

theorem made_slots (xs : Array UInt32) :
    made c g (slotBytes xs) xs.size = (emit c g xs).toList.map slotOf := by
  have hw : (List.range xs.size).map (rd .i64 (slotBytes xs)) = xs.toList.map slotOf := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; exact (List.length_map ..).symm
    · intro i h1 h2
      have hi : i < xs.size := by rwa [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range]
      exact (word_slots xs hi).trans (List.getElem_map slotOf (l := xs.toList)).symm
  rw [emit, Array.toList_map, Array.toList_filter, List.map_map]
  refine (congrArg (fun l => (List.filter _ l).map _) hw).trans ?_
  show ((xs.toList.map slotOf : List (BitVec 64)).filter fun w : BitVec 64 => c.den (num w)).map (fun w : BitVec 64 => tag (g.den (num w))) = _
  rw [List.filter_map, List.map_map]
  have e : ∀ x, num (slotOf x) = Word.bits x := slotOf_num
  rw [List.filter_congr fun x _ => show ((fun w => c.den (num w)) ∘ slotOf) x = c.den (Word.bits x) from congrArg (c.den ·) (e x)]
  refine List.map_congr_left fun x _ => ?_
  show tag (g.den (num (slotOf x))) = slotOf (Word.word (g.den (Word.bits x)))
  rw [e, slotOf_tag]; rfl

/-- The entry reads and writes the same bytes as that of `SlotUser.lean`. -/
theorem ObjectCall.emits (h : ObjectCall cpu xs s) : Called cpu (emitTask c g) [.bytes (slotBytes xs)] (moved objectMoves s) :=
  let k := h.called (p := by3)
  ⟨k.1, k.2, k.3, k.4, k.5⟩

theorem emit_answer {ret : BitVec 64} (h : ObjectCall cpu xs s)
    (hu : Returned (emitTask c g) [.bytes (slotBytes xs)] (moved objectMoves s) ret u) : ObjectAnswer xs (emit c g xs) s ret u := by
  have h64 : 8 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  have g' : (emitTask c g).guard.holds [.bytes (slotBytes xs)] = decide (xs.size < 2 ^ 57) := boxedGuard_slots h64
  obtain ⟨-, -, r2, -⟩ := moved_reg s
  obtain ⟨fm, -, fsp, fv, -⟩ := moved_facts objectMoves s
  have hst := hu.status
  have hme := hu.memory
  rw [g', fm] at hme
  rw [g'] at hst
  have n8 : (slotBytes xs).size / 8 = xs.size := by rw [size_slots, Nat.mul_div_cancel_left _ (by decide)]
  have yes : xs.size < 2 ^ 57 → u.regs.regs 0#5 = s.regs.regs 2#5 + 8#64 ∧
      Written ((emit c g xs).toList.map slotOf) xs.size (s.regs.regs 2#5 + 8#64) u.mem.read8 := fun r => by
    have := hu.run (g'.trans (decide_eq_true r))
    rw [show (emitTask c g).buffer (moved objectMoves s) = s.regs.regs 2#5 + 8#64 from r2] at this
    have this : _ ∧ (Tagged (slotBytes xs) ((slotBytes xs).size / 8) →
      Written (made c g (slotBytes xs) ((slotBytes xs).size / 8)) ((slotBytes xs).size / 8) _ _) := this
    rw [n8, made_slots] at this
    exact ⟨this.1, this.2 (good_slots xs)⟩
  refine ⟨hu.running, hu.pc, hst.trans (by simp only [decide_eq_true_eq]), ?_, fun r => ?_, fun a => ⟨(hme a).1, fun ha => ?_⟩,
    hu.sp.trans fsp, fun r h1 h2 => (hu.saved r h1 h2).trans (moved_other (by omega) _ s (by decide)),
    by rw [← fv]; exact hu.savedD⟩
  · split
    · rename_i r; exact (yes r).1
    · rename_i r; exact hu.notRun (g'.trans (decide_eq_false r))
  · obtain ⟨-, b⟩ := yes r
    have hl : ((emit c g xs).toList.map slotOf).length = (emit c g xs).size := by rw [List.length_map, Array.length_toList]
    have a8 : ∀ n, s.regs.regs 2#5 + 8#64 + BitVec.ofNat 64 n = s.regs.regs 2#5 + BitVec.ofNat 64 (8 + n) :=
      fun n => LeanNative.Loop.Mach.add_ofNat _ 8 n
    refine ⟨b.size.trans hl, ?_, fun i hi => ?_⟩
    · have := b.capacity
      rwa [show s.regs.regs 2#5 + 8#64 + 8#64 = _ from a8 8] at this
    · have := b.slot i (hl ▸ hi)
      rw [a8, show 8 + (16 + 8 * i) = 24 + 8 * i by omega] at this
      refine this.trans ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hi]
      exact slotOf_toNat _
  · exact (hme a).2 fun hb => ha ⟨of_decide_eq_true hb.1, (space_iff (p := by3)).1 hb.2⟩

/-- **From the final file to the user's function**, for any filter with a body and any map. `file` is a program or library that `Image.check`
accepts, with `code` as its function `name`, and `code` is accepted by the checker of a plan of `emitPlan`. The CPU, with or without SVE, is
at one of the call sites with an array and a second object as `ObjectCall` says. Then every execution returns to the caller, with the array
`prog xs` in the second object, or with status 0. -/
theorem emit_correct {prog : Array UInt32 → Array UInt32} (e : ∀ xs, prog xs = emit c g xs) {p : Plan}
    (hp : emitPlan name c g cs = some p) {f k : Found} {file fn code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : checkMoved objectMoves (check p f k) (Installed.bits code) = true)
    (hk : Image.check file fn code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites)
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : ObjectCall cpu xs s) :
    ∃ call : Bool, Reaches cpu cpuProg
      (ObjectAnswer xs (prog xs) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨call, h⟩ := moved_call_correct (fun _ => emit_fits hp) hc hk hv hl cpuProg hsite hpc hm hs.emits
  exact ⟨call, h.mono fun _ hu => e xs ▸ emit_answer hs hu⟩

end Entry
