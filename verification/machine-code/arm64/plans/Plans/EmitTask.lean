import Entry.FilterProof
import Plans.EmitProof
import Plans.Keep

/-!
# The entry for every filter with a body and every map

`emitTask c g` is the contract for `emit c g` on the slots of Lean arrays, and `emit_fits` says that accepted bytes keep it, for every plan
of `emitPlan`, so for all terms `c` and `g`.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Loops (rd rd_toNat)

/-- The slots `r` for an input of `n` slots as they lie at `o`: how many, how many the input has, the words. -/
structure Written (r : List (BitVec 64)) (n : Nat) (o : BitVec 64) (m : LeanNative.Loop.Mach.FlatMem) : Prop where
  size : rdN m o 8 = r.length
  capacity : rdN m (o + 8#64) 8 = n
  slot : ∀ i, i < r.length → rdN m (o + BitVec.ofNat 64 (16 + 8 * i)) 8 = (r.getD i 0).toNat

/-- The guard `boxedGuard`, a buffer of 8 bytes for each slot and 16 more, and the new slots if the input has slots of Lean. -/
def emitTask (c : Term 32 .cond) (g : Term 32 .word) : Task where
  params := [.bytes]
  guard := boxedGuard
  into := true
  size xs := 16 + 8 * ((inputBuf xs 0).size / 8)
  post xs o v m := v = o ∧ (Tagged (inputBuf xs 0) ((inputBuf xs 0).size / 8) →
    Written (made c g (inputBuf xs 0) ((inputBuf xs 0).size / 8)) ((inputBuf xs 0).size / 8) o m)

variable {name : String} {c : Term 32 .cond} {g : Term 32 .word} {cut : Option Cut} {words : Option Words} {b b0 : ByteArray} {l : Stmt}

theorem slotsK_size (hb : b.size < 2 ^ 60) : ((slotsK name l).outSize [.bytes b]).toNat = 16 + 8 * (b.size / 8) := by
  show (16#64 + 8#64 * (BitVec.ofNat 64 b.size / 8#64)).toNat = _
  have h8 : (8#64).toNat = 8 := rfl
  have h16 : (16#64).toNat = 16 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, small (n := b.size) (by omega), h8, h16]
  omega

/-- What the proof of a loop has to give. -/
def Loops.Right (c : Term 32 .cond) (g : Term 32 .word) (l : Stmt) : Prop :=
  ∀ {inp : Nat → ByteArray} {n : Nat} {s : LeanNative.Loop.St}, Loops.rg s 0 = (inp 0).size → n = (inp 0).size / 8 →
    (s.bufs.get 0).size = 16 + 8 * n → (inp 0).size < 2 ^ 60 → s.ok = true → (l.exec inp s).ok = true ∧ Leaves c g inp n (l.exec inp s)

/-- A run stays in bounds, and the buffer is as the task says, whatever it held before. -/
theorem slotsK_run (hl : Loops.Right c g l) (hb : b.size < 2 ^ 60) (hz : b0.size = 16 + 8 * (b.size / 8)) :
    (l.exec (inputBuf [.bytes b]) (Keep.start (slotsK name l) [.bytes b] b0)).ok = true ∧
      ∀ {o v : BitVec 64} {m : LeanNative.Loop.Mach.FlatMem},
        Result o v m (.buf ((l.exec (inputBuf [.bytes b]) (Keep.start (slotsK name l) [.bytes b] b0)).bufs.get 0)) →
          (emitTask c g).post [.bytes b] o v m := by
  obtain ⟨s, es⟩ : ∃ s, s = Keep.start (slotsK name l) [.bytes b] b0 := ⟨_, rfl⟩
  rw [← es]
  have hz : (s.bufs.get 0).size = 16 + 8 * (b.size / 8) := by
    rw [es]; exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans hz
  have h0 : Loops.rg s 0 = b.size := by rw [es]; exact small (n := b.size) (by omega)
  have ok : s.ok = true := by
    rw [es]
    show (true && decide (((slotsK name l).outSize [.bytes b]).toNat < 2 ^ 63)) = true
    rw [slotsK_size hb, Bool.true_and, decide_eq_true_eq]; omega
  obtain ⟨h1, h3, h⟩ := hl (inp := inputBuf [.bytes b]) h0 rfl hz hb ok
  refine ⟨h1, fun {o v m} r => ?_⟩
  have r : v = o ∧ LeanNative.Loop.Mach.Holds m o ((l.exec (inputBuf [.bytes b]) s).bufs.get 0) := r
  refine ⟨r.1, fun G => ?_⟩
  obtain ⟨h2, h4⟩ := h G
  change _ = BitVec.ofNat 64 (b.size / 8) at h3
  change _ = BitVec.ofNat 64 (made c g b (b.size / 8)).length at h2
  change ∀ i, i < (made c g b (b.size / 8)).length → _ = (made c g b (b.size / 8)).getD i 0 at h4
  have size := (exec_size (inputBuf [.bytes b]) l s 0).trans hz
  have len := made_le (c := c) (g := g) (b := b) (b.size / 8)
  -- word `i` of the buffer in memory
  have word : ∀ i x, i * 8 + 8 ≤ 16 + 8 * (b.size / 8) → x < 2 ^ 64 →
      rd .i64 ((l.exec (inputBuf [.bytes b]) s).bufs.get 0) i = BitVec.ofNat 64 x → rdN m (o + BitVec.ofNat 64 (i * 8)) 8 = x := by
    intro i x hi hx e
    have e := (rd_toNat (by decide) _ i).symm.trans ((congrArg BitVec.toNat e).trans (small hx))
    exact (r.2.read 8 _ (by rw [size]; exact hi)).trans e
  refine ⟨?_, word 1 (b.size / 8) (by omega) (by omega) h3, fun i hi => ?_⟩
  · have := word 0 _ (by omega) (by omega) h2
    rwa [Nat.zero_mul, show o + BitVec.ofNat 64 0 = o from BitVec.add_zero o] at this
  · change i < (made c g b (b.size / 8)).length at hi
    have := word (2 + i) ((made c g b (b.size / 8)).getD i 0).toNat (by omega) (BitVec.isLt _)
      ((h4 i hi).trans (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm)
    rwa [show (2 + i) * 8 = 16 + 8 * i by omega] at this

theorem boxed_array {xs : List Arg} (h : Typed [.bytes] xs) (hg : boxedGuard.holds xs = true) : ∃ b, xs = [.bytes b] ∧ b.size < 2 ^ 60 := by
  obtain ⟨b, rfl, hb⟩ := typed_bytes h
  have h1 : (BitVec.ofNat 64 b.size).ult 0x1000000000000000#64 = true := (Bool.and_eq_true_iff.mp hg).1
  rw [BitVec.ult, decide_eq_true_eq, small hb] at h1
  exact ⟨b, rfl, h1⟩

theorem slotsK_kernel (hl : Loops.Right c g l) {f : Found} {is : Arm} (h : Keep.body (slotsK name l) f = some is) :
    Kernel (emitTask c g) is := by
  refine Keep.body_kernel h rfl rfl (fun ty hg => ?_) fun ty hg b0 h0 => ?_
  · obtain ⟨b, rfl, hb⟩ := boxed_array ty hg
    exact slotsK_size hb
  · obtain ⟨b, rfl, hb⟩ := boxed_array ty hg
    exact slotsK_run hl hb h0

theorem made_simp : made c.simp g.simp = made c g := by
  funext b t; simp only [made, Term.simp_den]

theorem emitTask_simp : emitTask c.simp g.simp = emitTask c g := by unfold emitTask; rw [made_simp]

/-- **Accepted bytes fit the task**, for every condition, every body, every cut and all words. -/
theorem emit_fits {p : Plan} (hp : emitPlan name c g cut words = some p) {f k : Found} {bytes : List (BitVec 8)}
    (h : Keep.check p f k bytes = true) : Fits (emitTask c g) bytes := by
  rw [← emitTask_simp]
  unfold emitPlan at hp
  dsimp only at hp
  unfold Keep.check at h
  split at h
  case h_2 => cases h
  rename_i bs sv hb
  split at hp
  · next e =>
    rw [e]
    have done {m : Stmt} (hp : p = { name, guard := boxedGuard, base := slotsK name (mapLoops g.simp m) })
        (hm : ∀ {inp : Nat → ByteArray} {n : Nat}, n = (inp 0).size / 8 → (inp 0).size < 2 ^ 60 → Middle (Mapped g.simp (inp 0) n) inp n m) :
        Fits (emitTask (.bool true) g.simp) bytes := by
      subst hp
      simp only [Keep.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, h1, hb⟩ := hb
      cases hb
      exact ⟨_, _, slotsK_kernel (l := mapLoops g.simp m) (fun h0 hn hb sm ok => mapLoops_exec (hm hn sm) h0 hn hb sm ok) h1, fun _ e => (by cases e), h⟩
    split at hp
    · obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 hp
      exact done e.symm (mapRounds_middle hm)
    · exact done (Option.some.inj hp).symm fun hn sm => mapWords_middle hn sm
  · have base {is : Arm} (h1 : Keep.body (slotsK name (emitLoops c.simp g.simp (wordRounds (keptWord c.simp g.simp) words))) f = some is) :
        Kernel (emitTask c.simp g.simp) is :=
      slotsK_kernel (l := emitLoops c.simp g.simp (wordRounds (keptWord c.simp g.simp) words))
        (fun h0 hn hb sm ok => emitLoops_exec (keptWords_middle hn sm) h0 hn hb sm ok) h1
    split at hp
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hp
      simp only [Keep.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, h1, _, h2, hb⟩ := hb
      cases hb
      exact ⟨_, _, base h1, fun is e => by
        cases e
        exact slotsK_kernel (l := emitLoops c.simp g.simp m)
          (fun h0 hn hb sm ok => emitLoops_exec (emitRounds_middle hm hn sm) h0 hn hb sm ok) h2, h⟩
    · cases Option.some.inj hp
      simp only [Keep.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨_, h1, hb⟩ := hb
      cases hb
      exact ⟨_, _, base h1, fun _ e => (by cases e), h⟩

end Entry
