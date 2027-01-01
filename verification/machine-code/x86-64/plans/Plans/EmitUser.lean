import Plans.EmitProof
import Entry.User
import Rules.Total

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

variable {name : String} {c : Term 32 .cond} {g : Term 32 .word} {w : Shape}

/-! ## The terms on a slot -/

theorem slotOf_half (x : UInt32) : slotOf x >>> 1 = (Word.bits x).setWidth 64 := by
  have := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, slotOf_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
  show _ = x.toNat % 2 ^ 64
  omega

theorem half_small (x : UInt32) : ((Word.bits x).setWidth 64).toNat ≤ 2 ^ 32 - 1 := by
  have : (Word.bits x).toNat < 2 ^ 32 := (Word.bits x).isLt
  rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le ..) (by omega)

theorem slotCond_den (c : Term 32 .cond) (x : UInt32) : (slotCond 32 (c.widen 64 true)).den (slotOf x) = c.den (Word.bits x) := by
  rw [slotCond, Term.after_den, unslot_den, slotOf_half, Term.thin_den (half_small x), Term.simp_den]
  exact widen_cond (by decide) (by decide) _ c

theorem twice_odd (y : UInt32) : ((Word.bits y).setWidth 64 <<< 1) ||| 1#64 = slotOf y := by
  have := y.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, slotOf_toNat, BitVec.toNat_setWidth]
  show (y.toNat % 2 ^ 64) <<< 1 % 2 ^ 64 ||| 1 = _
  rw [Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) y.toNat).symm

theorem odd_den (g : Term 64 .word) (x : BitVec 64) : (odd g).den x = g.den x ||| 1#64 := rfl

theorem twice_den (t : Term 64 .word) (x : BitVec 64) : (Term.bin .shl (t.after unslot) (.lit 1)).den x = t.den (x >>> 1) <<< 1 := by
  rw [Term.den, Term.after_den, unslot_den]
  generalize t.den (x >>> 1) = y
  rfl

theorem slotWord_den (g : Term 32 .word) (x : UInt32) :
    (odd (slotWord 32 (g.widen 64 true))).den (slotOf x) = slotOf (Word.word (g.den (Word.bits x))) := by
  have key : ((g.widen 64 true).simp.thin (2 ^ 32 - 1)).den (slotOf x >>> 1) = (Word.bits (Word.word (g.den (Word.bits x)) : UInt32)).setWidth 64 := by
    rw [slotOf_half, Term.thin_den (half_small x), Term.simp_den, Word.bits_word]
    exact widen_word (by decide) (by decide) _ g
  have t := twice_odd (Word.word (g.den (Word.bits x)))
  rw [← key] at t
  rw [odd_den, ← t, slotWord]
  split
  · rename_i e
    rw [e]
    show slotOf x ||| 1#64 = (slotOf x >>> 1 <<< 1) ||| 1#64
    rw [slotOf_half, twice_odd]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, slotOf_toNat]
    show _ ||| 1 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) x.toNat
    rw [show 2 * x.toNat + 1 = 2 ^ 1 * x.toNat + 1 from rfl, this, Nat.or_assoc]; rfl
  · exact congrArg (· ||| 1#64) (twice_den _ _)

theorem sent_flat (xs : Array UInt32) : sent (slotCond 32 (c.widen 64 true)) (slotWord 32 (g.widen 64 true)) (flat xs) xs.size =
    (emit c g xs).toList.map slotOf := by
  have hc : (fun x => (slotCond 32 (c.widen 64 true)).den x) ∘ slotOf = fun x : UInt32 => c.den (Word.bits x) := funext (slotCond_den c)
  rw [sent, slotsOf_flat, List.filter_map, hc, List.map_map, emit, Array.toList_map, Array.toList_filter, List.map_map]
  exact List.map_congr_left fun x _ => slotWord_den g x

theorem emit_size_le (xs : Array UInt32) : (emit c g xs).size ≤ xs.size := by
  rw [emit, Array.size_map]; exact Array.size_filter_le

/-! ## The call -/

variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- The plan for a function that equals `emit c g`. -/
abbrev planFor (name : String) (c : Term 32 .cond) (g : Term 32 .word) (w : Shape) : Plan := emitPlan name (c.widen 64 true) (g.widen 64 true) w

/-- When the entry runs: as `Runs`, and with POPCNT and AVX-512 in the feature word if the version for one slot at a time is not worth it. -/
def Goes (c : Term 32 .cond) (g : Term 32 .word) (xs : Array UInt32) (a : Vec.Registers) : Prop :=
  Runs xs a ∧ (oneByOne (slotCond 32 (c.widen 64 true)) (slotWord 32 (g.widen 64 true)) = false → a.int.gpr.get .r8 &&& 31#64 = 31#64)

instance (xs : Array UInt32) (a : Vec.Registers) : Decidable (Goes c g xs a) := inferInstanceAs (Decidable (_ ∧ _))

theorem moved_emit : (planFor name c g w).moved a = filterPlan.moved a := rfl

theorem goes_flat {xs : Array UInt32} (h : 8 * xs.size < 2 ^ 64) :
    (planFor name c g w).runs [.bytes (flat xs)] (filterPlan.moved a).int.gpr = decide (Goes c g xs a) := by
  have r := runs_flat (a := a) h
  rcases Bool.eq_false_or_eq_true (oneByOne (slotCond 32 (c.widen 64 true)) (slotWord 32 (g.widen 64 true))) with o | o
  · refine Eq.trans ?_ (r.trans (decide_eq_decide.2 ⟨fun h => ⟨h, fun e => absurd (o.symm.trans e) (by decide)⟩, (·.1)⟩))
    rw [Plan.runs, Plan.runs]
    simp only [emitPlan, o, ite_true]
    rfl
  · rw [Plan.runs, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq] at r
    rw [Plan.runs, show (planFor name c g w).guard = filterPlan.guard from rfl, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    simp only [emitPlan, o]
    show (_ ∧ ((filterPlan.moved a).int.gpr.get .r8 &&& 31#64 == 31#64) = true) ↔ _
    rw [beq_iff_eq, moved_r8]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, fun _ => h2⟩, fun h => ⟨h.1.1, h.2 o⟩⟩
    rw [show (3#64 : BitVec 64) = 31#64 &&& 3#64 from rfl, ← BitVec.and_assoc, h2]

/-- `Ready` speaks of the guard and the features of the base version, and of its parameters and the size of its result: `emitPlan` has
those of `filterPlan`, and may ask for more features. -/
theorem ArrayCall.emit_ready {xs : Array UInt32} (s : ArrayCall h fp v call back xs a mem) :
    Ready (planFor name c g w) [.bytes (flat xs)] h fp v call back ((planFor name c g w).moved a) mem := by
  have r := s.ready
  have h64 : 8 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have go : (planFor name c g w).runs [.bytes (flat xs)] (filterPlan.moved a).int.gpr = true →
      filterPlan.runs [.bytes (flat xs)] (filterPlan.moved a).int.gpr = true := fun e => by
    rw [goes_flat h64] at e; rw [runs_flat h64]
    exact decide_eq_true (of_decide_eq_true e).1
  exact ⟨r.regs, r.feature, fun e => r.data (go e), fun e => r.buffer (go e), fun e => r.once (go e), fun e => r.slotClear (go e),
    r.slotLow, r.slotAligned, r.push, r.tail⟩

/-- `Answer` of `User.lean` for a plan that may ask for more: either status 1 and the second object is the array `ys`, with room for as many
elements as `xs` has, or status 0. `r`: whether it runs. -/
structure Sent (r : Prop) [Decidable r] (v : View) (call : Bool) (site : Nat) (back : U64) (xs ys : Array UInt32) (a : Vec.Registers)
    (mem : Contents) (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  status : b.int.gpr.get .rdx = if r then 1 else 0
  pointer : b.int.gpr.get .rax = if r then a.int.gpr.get .rdx + 8#64 else 0
  result : r → ArrayAt (X86Lower.flat v mem') (a.int.gpr.get .rdx) xs.size ys
  memory : ∀ c, (r → ∀ q, Space xs a q → v.kernel.space.lookup .write q.toNat ≠ some c) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

theorem array_sent {xs : Array UInt32} {B : ByteArray} {m : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64}
    (f : Written ((emit c g xs).toList.map slotOf) xs.size B) (hm : LeanNative.Loop.Mach.Holds m (p + BitVec.ofNat 64 8) B) :
    ArrayAt m p xs.size (emit c g xs) := by
  have hl := emit_size_le (c := c) (g := g) xs
  obtain ⟨z, n, r, w⟩ := f
  rw [List.length_map, Array.length_toList] at n
  have rd : ∀ o, o + 8 ≤ B.size → rdN m (p + BitVec.ofNat 64 (8 + o)) 8 = readLE B o 8 := fun o ho => by
    rw [← LeanNative.Loop.Mach.add_ofNat]; exact hm.read 8 o ho
  refine ⟨(rd 0 (by omega)).trans n, (rd 8 (by omega)).trans r, fun i hi => ?_⟩
  rw [show 24 + 8 * i = 8 + (16 + 8 * i) by omega, rd _ (by omega), w i (by simpa using hi)]
  simp only [List.getElem_map, Array.getElem_toList, slotOf_toNat]

theorem sent_of {xs : Array UInt32} {site : Nat} (s : ArrayCall h fp v call back xs a mem)
    (d : Done (planFor name c g w) (Wrote (slotCond 32 (c.widen 64 true)) (slotWord 32 (g.widen 64 true)) [.bytes (flat xs)])
      [.bytes (flat xs)] v call site back ((planFor name c g w).moved a) mem b mem') :
    Sent (Goes c g xs a) v call site back xs (emit c g xs) a mem b mem' := by
  have h64 : 8 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have e : (planFor name c g w).runs [.bytes (flat xs)] ((planFor name c g w).moved a).int.gpr = decide (Goes c g xs a) := goes_flat (a := a) h64
  have yes : Goes c g xs a → b.int.gpr.get .rax = a.int.gpr.get .rdx + 8#64 ∧
      ArrayAt (X86Lower.flat v mem') (a.int.gpr.get .rdx) xs.size (emit c g xs) := fun r => by
    obtain ⟨_, ⟨b', B, e', rfl, f⟩, hr⟩ := d.run (e.trans (decide_eq_true r))
    cases e'
    rw [size_flat, Nat.mul_div_cancel_left _ (by decide), sent_flat] at f
    have ed : outPtr (planFor name c g w).base ((planFor name c g w).moved a).int.gpr = a.int.gpr.get .rdx + BitVec.ofNat 64 8 := moved_rdx
    rw [ed] at hr
    exact ⟨hr.1, array_sent f hr.2⟩
  have es : slot call ((planFor name c g w).moved a) = slot call a := slot_moved
  refine ⟨d.rip, ?_, ?_, ?_, fun r => (yes r).2, fun c hq hp => d.memory c (fun e' q hb => ?_) (es ▸ hp), fun r hr => ?_, d.df, d.upper⟩
  · rw [d.rsp, rsp_moved]
  · rw [d.status, e]
    by_cases r : Goes c g xs a <;> simp only [r, decide_true, decide_false, ite_true, ite_false] <;> rfl
  · by_cases r : Goes c g xs a
    · rw [ite_eq_left r]; exact (yes r).1
    · rw [ite_eq_right r]; exact d.notRun (e.trans (decide_eq_false r))
  · have r := of_decide_eq_true (e.symm.trans e')
    exact hq r q ((space_iff r.1.1).1 hb)
  · exact (d.saved r hr).trans (movedGpr_other (not_abi (List.mem_cons_of_mem _ hr)) _ _)

/-- **From the final file to a function `prog` of a program.** `file` is a program or library that `Image.check` accepts, with `code` as
its function `name`, and `code` is accepted by the checker of the entry for the plan of `c` and `g`. The file is loaded, and the CPU is at
one of the call sites with an array and a second object as `ArrayCall` says. Then every execution returns to the caller, with the array `prog xs`
in the second object, or with status 0. -/
theorem emit_correct {prog : Array UInt32 → Array UInt32} (e : prog = emit c g)
    {f f' : Found} {file symbol code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : check (planFor name c g w) f f' (bits code) = true) (hk : Image.check file symbol code allowed callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (Sent (Goes c g xs a) v (isCall m (n + site)) (n + site) back xs (prog xs) a mem) a mem := by
  subst e
  exact (call_correct (r := emitRule name (c.widen 64 true) (g.widen 64 true) w) hc hk hv hl hs hm rip s.emit_ready).trans fun _ _ d =>
    .done (sent_of s d)

end Entry
