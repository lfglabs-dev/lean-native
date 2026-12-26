import Entry.EmitProof
import Entry.User

/-!
# The machine code computes the user's function, for every filter with a body

`emit_correct` is `program_correct` of `User.lean` for every function `prog` of a program that equals `emit c g`, with any condition `c` and
any body `g`. `build-exe` proves that equation for each program and the kernel checks it (`Gate.lean`). What the theorem leaves to the
caller is said in `User.lean`.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

variable {name : String} {c : Term 32 .cond} {g : Term 32 .word} {cs : List Nat}

theorem got_flat (xs : Array UInt32) : got c g (flat xs) xs.size = (emit c g xs).toList.map (·.toBitVec) := by
  rw [got, wordsOf_flat, filter_words _ _ (fun x : UInt32 => c.den (Word.bits x)) (fun _ => rfl), emit, Array.toList_map, Array.toList_filter,
    List.map_map, List.map_map]
  rfl

theorem emit_size_le (xs : Array UInt32) : (emit c g xs).size ≤ xs.size := by
  rw [emit, Array.size_map]; exact Array.size_filter_le

theorem emitted_flat (xs : Array UInt32) (h : xs.size < 2 ^ 60) : (emitted c g (flat xs)).size = 4 * xs.size + 8 ∧
    readLE (emitted c g (flat xs)) (4 * xs.size) 8 = (emit c g xs).size ∧
    ∀ i (hi : i < (emit c g xs).size), readLE (emitted c g (flat xs)) (4 * i) 4 = (emit c g xs)[i].toNat := by
  have e : emitted c g (flat xs) = writeLE (packed (4 * xs.size + 8) ((emit c g xs).toList.map (·.toBitVec)))
      (4 * xs.size) 8 (emit c g xs).size := by
    rw [emitted, size_flat, Nat.mul_div_cancel_left _ (by decide), got_flat, List.length_map, Array.length_toList]
  have hl := emit_size_le (c := c) (g := g) xs
  rw [e]
  refine ⟨by rw [size_writeLE, size_packed], ?_, fun i hi => ?_⟩
  · rw [readLE_writeLE _ _ _ _ (by rw [size_packed]; omega), Nat.mod_eq_of_lt (by omega)]
  · rw [readLE_congr 4 fun j h1 h2 => getB_writeLE_out 8 _ _ _ j (by omega)]
    have := congrArg BitVec.toNat (wordAt_packed (N := 4 * xs.size + 8)
      (l := (emit c g xs).toList.map (·.toBitVec)) (by simp; omega) (i := i) (by simpa using hi))
    rw [wordAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LeanNative.Loop.Mach.readLE_lt _ 4 _)] at this
    rw [this]; simp

variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- When the entry runs: as `Runs`, and with AVX-512 in the feature word if the version for one word at a time is not worth it. -/
def Goes (c : Term 32 .cond) (g : Term 32 .word) (xs : Array UInt32) (a : Vec.Registers) : Prop :=
  Runs xs a ∧ (oneByOne c.simp g.simp = false → a.int.gpr.get .r8 &&& 27#64 = 27#64)

instance (xs : Array UInt32) (a : Vec.Registers) : Decidable (Goes c g xs a) := inferInstanceAs (Decidable (_ ∧ _))

theorem goes_flat {xs : Array UInt32} (h : 4 * xs.size < 2 ^ 64) :
    (emitPlan name c g cs).runs [.bytes (flat xs)] a.int.gpr = decide (Goes c g xs a) := by
  have r := runs_flat (a := a) h
  rcases Bool.eq_false_or_eq_true (oneByOne c.simp g.simp) with o | o
  · refine Eq.trans ?_ (r.trans (decide_eq_decide.2 ⟨fun h => ⟨h, fun e => absurd (o.symm.trans e) (by decide)⟩, (·.1)⟩))
    rw [Plan.runs, Plan.runs]
    simp only [emitPlan, o, ite_true]
    rfl
  · rw [Plan.runs, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq] at r
    rw [Plan.runs, show (emitPlan name c g cs).guard = filterPlan.guard from rfl, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    simp only [emitPlan, o]
    show (_ ∧ (a.int.gpr.get .r8 &&& 27#64 == 27#64) = true) ↔ _
    rw [beq_iff_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, fun _ => h2⟩, fun h => ⟨h.1.1, h.2 o⟩⟩
    rw [show (3#64 : BitVec 64) = 27#64 &&& 3#64 from rfl, ← BitVec.and_assoc, h2]

/-- `Ready` speaks of the guard and the features of the base version, and of its parameters and the size of its result: `emitPlan` has
those of `filterPlan`, and may ask for more features. -/
theorem ArrayCall.emit_ready {xs : Array UInt32} (s : ArrayCall h fp v call back xs a mem) :
    Ready (emitPlan name c g cs) [.bytes (flat xs)] h fp v call back a mem := by
  have r := s.ready
  have h64 : 4 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have go : (emitPlan name c g cs).runs [.bytes (flat xs)] a.int.gpr = true → filterPlan.runs [.bytes (flat xs)] a.int.gpr = true :=
    fun e => by
      rw [goes_flat h64] at e; rw [runs_flat h64]
      exact decide_eq_true (of_decide_eq_true e).1
  exact ⟨r.regs, r.feature, fun e => r.data (go e), fun e => r.buffer (go e), fun e => r.once (go e), fun e => r.slotClear (go e),
    r.slotLow, r.slotAligned, r.push, r.tail⟩

/-- After the call: either status 1 and the elements and the size of `ys` are in the buffer, or status 0. `r`: whether it runs. -/
structure Sent (r : Prop) [Decidable r] (v : View) (xs ys : Array UInt32) (a b : Vec.Registers) (mem' : Contents) : Prop where
  status : b.int.gpr.get .rdx = if r then 1 else 0
  pointer : b.int.gpr.get .rax = if r then a.int.gpr.get .rdx else 0
  count : r → rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * xs.size)) 8 = ys.size
  elements : r → ∀ i (hi : i < ys.size),
    rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * i)) 4 = ys[i].toNat

theorem sent_of {xs : Array UInt32} {site : Nat} (s : ArrayCall h fp v call back xs a mem)
    (d : Done (emitPlan name c g cs) [.bytes (flat xs)] v call site back a mem b mem') :
    Sent (Goes c g xs a) v xs (emit c g xs) a b mem' := by
  have h64 : 4 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have e : (emitPlan name c g cs).runs [.bytes (flat xs)] a.int.gpr = decide (Goes c g xs a) := goes_flat (a := a) h64
  have yes : Goes c g xs a → b.int.gpr.get .rax = a.int.gpr.get .rdx ∧
      LeanNative.Loop.Mach.Holds (X86Lower.flat v mem') (a.int.gpr.get .rdx) (emitted c g (flat xs)) := fun r => by
    have := d.run (e.trans (decide_eq_true r))
    rwa [show (emitPlan name c g cs).base.denote [.bytes (flat xs)] = _ from (emit_base (by rw [size_flat]; have := r.1.1; omega)).2,
      emitted_simp] at this
  have hl := emit_size_le (c := c) (g := g) xs
  refine ⟨?_, ?_, fun r => ?_, fun r i hi => ?_⟩
  · rw [d.status, e]
    by_cases r : Goes c g xs a <;> simp only [r, decide_true, decide_false, ite_true, ite_false] <;> rfl
  · by_cases r : Goes c g xs a
    · rw [ite_eq_left r]; exact (yes r).1
    · rw [ite_eq_right r]; exact d.notRun (e.trans (decide_eq_false r))
  · obtain ⟨z, n, w⟩ := emitted_flat (c := c) (g := g) xs r.1.1
    exact ((yes r).2.read 8 _ (by omega)).trans n
  · obtain ⟨z, n, w⟩ := emitted_flat (c := c) (g := g) xs r.1.1
    exact ((yes r).2.read 4 _ (by omega)).trans (w i hi)

/-- **From the final file to a function `prog` of a program.** `file` is a program or library that `Image.check` accepts, with `code` as
its function `name`, and `code` is accepted by the checker of the entry for the plan of `c` and `g`. The file is loaded, and the CPU is at
one of the call sites with an array as `ArrayCall` says. Then every execution returns to the caller, keeps the registers, the stack
pointer and the memory of the caller as `Done` says, and has the elements and the size of `prog xs` in the buffer, or status 0. -/
theorem emit_correct {prog : Array UInt32 → Array UInt32} (e : prog = emit c g)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (emitPlan name c g cs) f f' (bits code) = true) (hk : Image.check file symbol code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (fun b mem' => Sent (Goes c g xs a) v xs (prog xs) a b mem' ∧
      Done (emitPlan name c g cs) [.bytes (flat xs)] v (isCall m (n + site)) (n + site) back a mem b mem') a mem := by
  subst e
  exact (call_correct (r := emitRule name c g cs) hc hk hv hl hs hm rip s.emit_ready).trans fun _ _ d => .done ⟨sent_of s d, d⟩

end Entry
