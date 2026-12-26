import Entry.User
import LeanNative.Roadmap.Loop.CompactProof4
import LeanNative.Roadmap.Loop.Unroll

/-!
# A filter that writes the elements of a Lean array

`boxedPlan p` keeps the 32-bit words that pass the test `p`. The buffer holds what is behind the header of a Lean
`Array UInt32`: the number kept, the number read as the capacity, then the word `2 * x + 1` for each kept `x`.

The version for SVE packs 4 words per round, the base version takes one word per round. The two leave different numbers in the
words behind the last element, so they do not mean the same in the sense of `Rule.same`. `boxedTask` is therefore a
task of its own: it says what the buffer holds up to the last element, and that nothing is said about the rest. Both versions
keep this contract (`base_kernel`, `sve_kernel`), and `boxed_fits` gives what `call_correct` needs. Neither clears the
buffer first: the contract holds for each content that the buffer can have at the start.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result Holds)
open LeanNative.Loop.Compact (Pred frame frameK Middle compactWordK compactArmK none_middle blocks4_middle frame_exec)

/-! ## The task -/

/-- Sizes below 2^60 bytes. -/
def boxedGuard : Guard := [⟨0, .ult, 0x1000000000000000⟩]

/-- The kept ones of the whole words of `b`. -/
def passed (p : Pred) (b : ByteArray) : List (BitVec 32) := Compact.kept p b (b.size / 4)

/-- What the buffer at `o` holds after a run. -/
structure Boxed (p : Pred) (b : ByteArray) (o : BitVec 64) (m : LeanNative.Loop.Mach.FlatMem) : Prop where
  size : rdN m o 8 = (passed p b).length
  capacity : rdN m (o + 8#64) 8 = b.size / 4
  slot : ∀ i, i < (passed p b).length → rdN m (o + BitVec.ofNat 64 (16 + 8 * i)) 8 = 2 * ((passed p b).getD i 0).toNat + 1

def boxedTask (p : Pred) : Task where
  params := [.bytes]
  guard := boxedGuard
  into := true
  size xs := 16 + 8 * ((inputBuf xs 0).size / 4)
  post xs o v m := v = o ∧ Boxed p (inputBuf xs 0) o m

/-! ## The programs keep the contract -/

theorem boxed_array {xs : List Arg} (h : Typed [.bytes] xs) (hg : boxedGuard.holds xs = true) :
    ∃ b, xs = [.bytes b] ∧ b.size < 2 ^ 60 := by
  obtain ⟨b, rfl, hb⟩ := typed_bytes h
  have h1 : (BitVec.ofNat 64 b.size).ult 0x1000000000000000#64 = true := (Bool.and_eq_true_iff.mp hg).1
  rw [BitVec.ult, decide_eq_true_eq, small hb] at h1
  exact ⟨b, rfl, h1⟩

variable {name : String} {p : Pred} {mid : Stmt} {b : ByteArray}

theorem frameK_size (hb : b.size < 2 ^ 60) :
    ((frameK name p mid).outSize [.bytes b]).toNat = 16 + 8 * (b.size / 4) := by
  show (16#64 + 8#64 * (BitVec.ofNat 64 b.size / 4#64)).toNat = _
  have h4 : (4#64).toNat = 4 := rfl
  have h8 : (8#64).toNat = 8 := rfl
  have h16 : (16#64).toNat = 16 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, small (n := b.size) (by omega), h4, h8, h16]
  omega

/-- A run stays in bounds, and the buffer is as `Boxed` says, whatever it held before. -/
theorem frameK_run (hm : Middle p mid) (hb : b.size < 2 ^ 60) {B : ByteArray}
    (hB : B.size = ((frameK name p mid).outSize [.bytes b]).toNat) :
    let t := (frame p mid).exec (inputBuf [.bytes b]) { (frameK name p mid).start [.bytes b] with bufs := Bufs.put #[] 0 B }
    t.ok = true ∧ ∀ {o v : BitVec 64} {m : LeanNative.Loop.Mach.FlatMem},
      Result o v m (.buf (t.bufs.get 0)) → v = o ∧ Boxed p b o m := by
  let s : LeanNative.Loop.St := { (frameK name p mid).start [.bytes b] with bufs := Bufs.put #[] 0 B }
  have hz : (s.bufs.get 0).size = 16 + 8 * (b.size / 4) :=
    (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans (hB.trans (frameK_size hb))
  have h0 : LeanNative.Loop.E3.rg s 0 = b.size := small (n := b.size) (by omega)
  have ok : s.ok = true := by
    show (true && decide (((frameK name p mid).outSize [.bytes b]).toNat < 2 ^ 63)) = true
    rw [frameK_size hb, Bool.true_and, decide_eq_true_eq]; omega
  obtain ⟨h1, h2, h3, h4⟩ := frame_exec hm (inp := inputBuf [.bytes b]) h0 rfl rfl hz hb ok
  refine ⟨h1, fun {o v m} r => ?_⟩
  have r : v = o ∧ Holds m o (((frame p mid).exec (inputBuf [.bytes b]) s).bufs.get 0) := r
  have size := (exec_size (inputBuf [.bytes b]) (frame p mid) s 0).trans hz
  have len : (passed p b).length ≤ b.size / 4 := Compact.kept_le p b _
  -- word `i` of the buffer in memory
  have word : ∀ i x, i * 8 + 8 ≤ 16 + 8 * (b.size / 4) → x < 2 ^ 64 →
      rd .i64 (((frame p mid).exec (inputBuf [.bytes b]) s).bufs.get 0) i = BitVec.ofNat 64 x →
      rdN m (o + BitVec.ofNat 64 (i * 8)) 8 = x := by
    intro i x hi hx e
    have e := (rd_toNat (by decide) _ i).symm.trans ((congrArg BitVec.toNat e).trans (small hx))
    exact (r.2.read 8 _ (by rw [size]; exact hi)).trans e
  refine ⟨r.1, ?_, word 1 _ (by omega) (by omega) h3, fun i hi => ?_⟩
  · have := word 0 (passed p b).length (by omega) (by omega) h2
    rwa [Nat.zero_mul, show o + BitVec.ofNat 64 0 = o from BitVec.add_zero o] at this
  · have hv := ((passed p b).getD i 0).isLt
    have := word (2 + i) (2 * ((passed p b).getD i 0).toNat + 1) (by omega) (by omega) (h4 i hi)
    rwa [show (2 + i) * 8 = 16 + 8 * i by omega] at this

/-- Code of the lowering for a program with this frame keeps the contract. The body may be any `c` that does the same. -/
theorem frameK_kernel (hm : Middle p mid) {c : Stmt}
    (hc : ∀ inp s, ((frame p mid).exec inp s).ok = true → c.exec inp s = (frame p mid).exec inp s) {f : Found} {is : Arm}
    (h : body { frameK name p mid with body := c } f true = some is) : Kernel (boxedTask p) is :=
  body_any_kernel h rfl rfl fun ty hg => by
    obtain ⟨b, rfl, hb⟩ := boxed_array ty hg
    refine ⟨frameK_size (name := name) (p := p) (mid := mid) hb, fun B hB => ?_⟩
    have r := frameK_run (name := name) hm hb hB
    rw [← hc _ _ r.1] at r
    exact r

theorem base_kernel {f : Found} {is : Arm} (h : body (compactWordK name p) f true = some is) : Kernel (boxedTask p) is :=
  frameK_kernel (none_middle p) (fun _ _ _ => rfl) h

/-- The program for SVE, with 4 copies of the body of its loop. -/
def compactSveK (name : String) (p : Pred) : K := (compactArmK name p).unroll 3

theorem sve_kernel {f : Found} {is : Arm} (h : body (compactSveK name p) f true = some is) : Kernel (boxedTask p) is :=
  frameK_kernel (blocks4_middle p) (fun _ s => unroll_exec 3 _ s) h

/-! ## The entry -/

def boxedPlan (name : String) (p : Pred) : Plan where
  name := name
  guard := boxedGuard
  base := compactWordK name p
  sve := some (compactSveK name p)
  keep _ := true

/-- **Accepted bytes fit the task.** -/
theorem boxed_fits {f g : Found} {bytes : List (BitVec 8)} (h : check (boxedPlan name p) f g bytes = true) :
    Meets (boxedTask p) bytes := by
  unfold check at h
  split at h
  case h_2 => cases h
  rename_i bs sv hb
  simp only [Plan.bodies, boxedPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, h1, _, h2, hb⟩ := hb
  cases hb
  exact ⟨_, _, base_kernel h1, fun is e => by cases e; exact sve_kernel h2, h⟩

/-! ## The user's function -/

theorem passed_flat (hp : p.good = true) (xs : Array UInt32) :
    passed p (flat xs) = (xs.filter p.keep).toList.map (·.toBitVec) := by
  have hr : ∀ i, rd .i32 (flat xs) i = wordAt (flat xs) i := fun i => by
    show BitVec.ofNat 32 (readLE (flat xs) (i * 4) 4) = BitVec.ofNat 32 (readLE (flat xs) (4 * i) 4)
    rw [Nat.mul_comm]
  have hw : (List.range xs.size).map (rd .i32 (flat xs)) = xs.toList.map (·.toBitVec) :=
    (List.map_congr_left fun i _ => hr i).trans (wordsOf_flat xs)
  rw [passed, size_flat, Nat.mul_div_cancel_left _ (by decide), Array.toList_filter]
  exact (congrArg (List.filter p.bit) hw).trans (filter_words _ _ _ (Pred.bit_eq p hp) _)

/-- The buffer: 8 bytes for each element of the input, and 16 for the size and the capacity. -/
def BoxedSpace (xs : Array UInt32) (s : St) (a : BitVec 64) : Prop :=
  ∃ i, i < 16 + 8 * xs.size ∧ a = s.regs.regs 2#5 + BitVec.ofNat 64 i

/-- What the caller must do, as in `ArrayCall`, with the larger buffer. -/
structure BoxedCall (cpu : Cpu) (xs : Array UInt32) (s : St) : Prop where
  running : s.status = .Running
  size : (s.regs.regs 1#5).toNat = 4 * xs.size
  feature : FeatureWordTrue cpu (s.regs.regs 4#5)
  elements : xs.size < 2 ^ 58 → ∀ i (h : i < xs.size), rdN s.mem.read8 (s.regs.regs 0#5 + BitVec.ofNat 64 (4 * i)) 4 = xs[i].toNat
  readable : xs.size < 2 ^ 58 → ∀ i, i < 4 * xs.size →
    (s.mem.perm (s.regs.regs 0#5 + BitVec.ofNat 64 i)).r = true ∧ ¬ BoxedSpace xs s (s.regs.regs 0#5 + BitVec.ofNat 64 i)
  buffer : xs.size < 2 ^ 58 → ∀ a, BoxedSpace xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

theorem boxedGuard_flat {xs : Array UInt32} (h : 4 * xs.size < 2 ^ 64) :
    boxedGuard.holds [.bytes (flat xs)] = decide (xs.size < 2 ^ 58) := by
  show ((BitVec.ofNat 64 (flat xs).size).ult 0x1000000000000000#64 && true) = _
  rw [Bool.and_true, BitVec.ult, size_flat, small h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  show 4 * xs.size < 1152921504606846976 ↔ _
  omega

theorem boxedSize_flat (xs : Array UInt32) : (boxedTask p).size [.bytes (flat xs)] = 16 + 8 * xs.size := by
  show 16 + 8 * ((flat xs).size / 4) = _
  rw [size_flat, Nat.mul_div_cancel_left _ (by decide)]

theorem BoxedCall.called {cpu : Cpu} {xs : Array UInt32} {s : St} (h : BoxedCall cpu xs s) :
    Called cpu (boxedTask p) [.bytes (flat xs)] s := by
  have h64 : 4 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  have hs : (boxedTask p).guard.holds [.bytes (flat xs)] = true → xs.size < 2 ^ 58 := fun g =>
    of_decide_eq_true ((boxedGuard_flat h64).symm.trans g)
  have space : ∀ a, Buffer (boxedTask p) [.bytes (flat xs)] s a → BoxedSpace xs s a := by
    rintro a ⟨i, hi, e⟩
    exact ⟨i, boxedSize_flat (p := p) xs ▸ hi, e⟩
  refine ⟨h.running, .bytes (h.size.trans (size_flat xs).symm) .nil, h.feature, fun g => ?_, fun g a ha =>
    h.buffer (hs g) a (space a ha)⟩
  refine .bytes ?_ (holds_flat (h.elements (hs g))) (fun i hi => ?_) .nil
  · apply BitVec.eq_of_toNat_eq
    rw [size_flat, small h64]; exact h.size
  · have := h.readable (hs g) i (size_flat xs ▸ hi)
    exact ⟨this.1, fun hb => this.2 (space _ hb)⟩

/-- After the call: either status 1 and the buffer holds the size, the capacity and the elements of the Lean array
`ys`, or status 0 and no byte of memory has changed. The words behind the last element are not specified. -/
def BoxedAnswer (xs ys : Array UInt32) (s u : St) : Prop :=
  if xs.size < 2 ^ 58 then
    u.regs.regs 1#5 = 1 ∧ u.regs.regs 0#5 = s.regs.regs 2#5 ∧
      rdN u.mem.read8 (s.regs.regs 2#5) 8 = ys.size ∧ rdN u.mem.read8 (s.regs.regs 2#5 + 8#64) 8 = xs.size ∧
      (∀ i (h : i < ys.size),
        rdN u.mem.read8 (s.regs.regs 2#5 + BitVec.ofNat 64 (16 + 8 * i)) 8 = 2 * ys[i].toNat + 1) ∧
      ∀ a, ¬ BoxedSpace xs s a → u.mem.cells a = s.mem.cells a
  else u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = s.mem.cells a

theorem boxed_answer {cpu : Cpu} {xs : Array UInt32} {s u : St} {ret : BitVec 64} (hp : p.good = true)
    (h : BoxedCall cpu xs s) (hu : Returned (boxedTask p) [.bytes (flat xs)] s ret u) :
    BoxedAnswer xs (xs.filter p.keep) s u := by
  have h64 : 4 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  have g : (boxedTask p).guard.holds [.bytes (flat xs)] = _ := boxedGuard_flat h64
  have hst := hu.status
  rw [BoxedAnswer]
  split
  · rename_i hs
    rw [decide_eq_true hs] at g
    rw [g] at hst
    obtain ⟨h0, hb⟩ : u.regs.regs 0#5 = s.regs.regs 2#5 ∧ Boxed p (flat xs) (s.regs.regs 2#5) u.mem.read8 := hu.run g
    have e := passed_flat hp xs
    have hl : (passed p (flat xs)).length = (xs.filter p.keep).size := by rw [e, List.length_map, Array.length_toList]
    refine ⟨hst, h0, hb.size.trans hl, hb.capacity.trans (by rw [size_flat]; omega), fun i hi => ?_, fun a ha =>
      (hu.memory a).2 fun hb => ha ?_⟩
    · refine (hb.slot i (hl ▸ hi)).trans ?_
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hi]
      rfl
    · obtain ⟨-, i, hi, e⟩ := hb
      exact ⟨i, boxedSize_flat (p := p) xs ▸ hi, e⟩
  · rename_i hs
    rw [decide_eq_false hs] at g
    rw [g] at hst
    exact ⟨hst, hu.notRun g, fun a => (hu.memory a).2 fun hb => by rw [g] at hb; exact Bool.noConfusion hb.1⟩

/-- **From the final file to the user's function**, as `multiplesOf3_correct`, for every test `p` whose inverses are right,
and with the result as the elements of a Lean array. -/
theorem boxed_correct {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report} (hp : p.good = true)
    (hc : Meets (boxedTask p) (Installed.bits code)) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) {cpu : Cpu} {xs : Array UInt32} {s : St}
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : BoxedCall cpu xs s) :
    ∃ call : Bool, Reaches cpu prog (fun u => BoxedAnswer xs (xs.filter p.keep) s u ∧
      Returned (boxedTask p) [.bytes (flat xs)] s (if call then s.pc + 4#64 else s.regs.regs 30#5) u) s := by
  obtain ⟨call, h⟩ := call_correct hc hk hv hl prog hsite hpc hm (hs.called (p := p))
  exact ⟨call, h.mono fun u hu => ⟨boxed_answer hp hs hu, hu⟩⟩

/-! ## `xs.filter (x % 3 == 0)` -/

def by3 : Pred := .dvd 3 0xaaaaaaab

theorem by3_good : by3.good = true := by decide

/-- The filter with this test is the user's function. -/
theorem by3_filter (xs : Array UInt32) : xs.filter by3.keep = multiplesOf3 xs := rfl

def boxed3Plan : Plan := boxedPlan "filter_mod3_boxed" by3

end Entry
