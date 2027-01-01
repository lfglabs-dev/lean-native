import Entry.CpuWordProof
import Plans.Computes

/-!
# The routine that makes the feature word, in a checked file

`cpuWord_true` is about bytes at an address. `MakesFeatureWord size bytes` says the same about every file that `Image.check` accepts, in the form of
`ComputesArray`. `cpuWord_installed` proves it for the bytes of `CpuWord.lean`, and `routine_makes` for one literal number.
-/

namespace Entry

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Insn X86.Sem Kernels X86Lower
open LeanNative.Loop hiding St
open Installed

/-- What a call without arguments owes: a place for the return address. -/
structure PlainCall (fp : Footprint) (v : View) (call : Bool) (back : U64) (a : Vec.Registers) (mem : Contents) : Prop where
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧ PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-- Back at the caller: RAX is a true feature word, and nothing is written but the return address. -/
structure WordDone (h : UserConfig) (v : View) (call : Bool) (site : Nat) (back : U64) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  word : FeatureWordTrue h (b.int.gpr.get .rax)
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  vec : ∀ r, b.vec.get r = a.vec.get r
  memory : ∀ c, (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c

/-- **The code `bytes` answers a true feature word**, at every call that `Image.check` reports in any file that it accepts. -/
def MakesFeatureWord (size bytes : Nat) : Prop :=
  ∀ (file symbol : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report),
    Image.check file symbol (bytesOf size bytes) allowed callers = .ok rep → rep.view.machine = .x86_64 →
  ∀ (P n : Nat) (m : Image.Memory), Image.Loaded P file rep.view n m →
  ∀ site ∈ rep.sites, ∀ (h : UserConfig) (e : Evidence), h.Valid e → ∀ (fp : Footprint) (v : View) (mem : Contents),
    Agree (Used (n + rep.addr) size (n + site)) m fp v mem →
  ∀ (a : Vec.Registers) (back : U64), a.int.rip = Bits.ofNat 64 (n + site) →
    PlainCall fp v (isCall m (n + site)) back a mem →
    Vec.Reaches h fp v (WordDone h v (isCall m (n + site)) (n + site) back a mem) a mem

variable {fp : Footprint} {v : View} {call : Bool} {back : U64} {a : Vec.Registers} {mem : Contents}

theorem PlainCall.held (s : PlainCall fp v call back a mem) (hc : call = true) :
    ∃ old, old.length = 8 ∧ PointsTo v.kernel.space fp mem .write (slot call a).toNat old := by
  refine ⟨(List.range 8).map fun i => match v.kernel.space.lookup .write ((slot call a).toNat + i) with
    | some c => mem.get c | none => 0#8, by simp, ⟨fun i b hi => ?_⟩⟩
  obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.1 hi
  have hlt : i < 8 := by simpa using hlt
  obtain ⟨-, c, found, st, wr⟩ := s.push hc i hlt
  rw [plus_toNat s.slotLow hlt] at found
  refine ⟨c, found, ?_, st, wr⟩
  rw [← hi]; simp [found]

theorem PlainCall.slotHolds {site base : Nat} (s : PlainCall fp v call back a mem) :
    PointsTo v.kernel.space fp (pushed call site v a mem) .read ((enter call base a).int.gpr.get .rsp).toNat
      (returnsTo call site back).toBytes := by
  rw [rsp_enter]
  cases call with
  | false => exact (s.tail rfl).2
  | true =>
    obtain ⟨old, size, held⟩ := s.held rfl
    have mapped := Kernels.PointsTo.mapped held
    rw [size] at mapped
    refine ⟨fun i b hi => ?_⟩
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    rw [size_toBytes] at hlt
    have hlt : i < 8 := hlt
    obtain ⟨⟨-, c, found, st⟩, c', found', -⟩ := s.push rfl i hlt
    rw [plus_toNat s.slotLow hlt] at found found'
    cases AddressSpace.address_unique found found'
    refine ⟨c, found, ?_, st⟩
    refine (store_at (by rw [size_toBytes]; exact mapped) (by rw [size_toBytes]; exact word_distinct s.slotAligned) i
      (by rw [size_toBytes]; exact hlt) c found').trans ?_
    exact congrArg (·.getD 0#8) hi

/-- For any literal that is the number of the routine's bytes. -/
theorem cpuWord_installed {size bytes : Nat} (made : cpuWordBytes = some (bits (bytesOf size bytes))) : MakesFeatureWord size bytes := by
  intro file symbol allowed callers rep hk hv P n m hl site hs h e valid fp v mem hm a back rip s
  have hm : Agree (Used (n + rep.addr) (bytesOf size bytes).size (n + site)) m fp v mem := (size_bytesOf size bytes).symm ▸ hm
  have inst := (Image.check_sound hk).2.2 hl
  rw [hv] at inst
  have pos : 0 < (bytesOf size bytes).size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  have uk : ∀ i, i < (bytesOf size bytes).size → Used (n + rep.addr) (bytesOf size bytes).size (n + site) (n + rep.addr + i) :=
    fun i hi => .inl ⟨by omega, by omega⟩
  have ub : ∀ i, i < 5 → Used (n + rep.addr) (bytesOf size bytes).size (n + site) (n + site + i) := fun i hi => .inr ⟨by omega, by omega⟩
  obtain ⟨w, text, goes⟩ := branch_bytes (inst.calls _ (List.mem_map_of_mem hs)) hm ub
  have low : n + site + 5 < 2 ^ 47 := by have := hm.low _ (ub 0 (by omega)); omega
  have high := hm.low _ (uk ((bytesOf size bytes).size - 1) (by omega))
  refine reach_branch rip text low (by omega) goes s.slotLow s.slotAligned s.held ?_
  refine (cpuWord_true made valid (base := n + rep.addr) (ret := returnsTo (isCall m (n + site)) (n + site) back)
    ((text_of_installed inst hm uk).congr fun i c hi found _ => pushed_other fun _ j _ w =>
      never_written inst hm (by rwa [bits_length] at hi) w found)
    (by rw [bits_length]; omega) rfl s.slotHolds (by rw [rsp_enter]; exact s.slotLow) (by rw [rsp_enter]; exact s.slotAligned) ?_).trans
    fun b mem' d => .done ?_
  · generalize isCall m (n + site) = call at s
    cases call with
    | false => exact (s.tail rfl).1
    | true => show (n + site + 5) % 2 ^ 64 < _; omega
  · refine ⟨d.rip, d.word, ?_, fun g hg => ?_, d.df, d.vec, fun c hp => (d.memory c).trans (pushed_other hp)⟩
    · rw [d.rsp, rsp_enter]
      cases isCall m (n + site)
      · rfl
      · exact BitVec.sub_add_cancel ..
    · rw [d.saved g hg]
      show (a.int.gpr.set .rsp _).get g = _
      rw [Table.get_set', ite_eq_right (by rintro rfl; exact absurd hg (by decide))]

/-- The routine as one literal number. -/
def featureWordNumber : Nat := 21161950919341141110422271017391724132348420074362655106456600276206125206891037284609661097959895858122348626073041225787182563231016934987670348609408409623880228034689722331903531989291220334406782179854079802014100213316854681023735184251537005114701547271958284586180362685128391124102371543969346245987364151336150407435639817370995233508130879901050481235135241215536413008880671546688651843906121416484375066413385

/-- The theorem that the product would rest on: 175 literal bytes, every checked file. -/
theorem routine_makes : MakesFeatureWord 175 21161950919341141110422271017391724132348420074362655106456600276206125206891037284609661097959895858122348626073041225787182563231016934987670348609408409623880228034689722331903531989291220334406782179854079802014100213316854681023735184251537005114701547271958284586180362685128391124102371543969346245987364151336150407435639817370995233508130879901050481235135241215536413008880671546688651843906121416484375066413385 :=
  cpuWord_installed (by decide +kernel)

/-! Bytes that are not those of the routine do not pass the premise: one bit changed, one byte less. -/
example : ¬ cpuWordBytes = some (bits (bytesOf 175 (featureWordNumber ^^^ 2 ^ 700))) := by decide +kernel
example : ¬ cpuWordBytes = some (bits (bytesOf 174 featureWordNumber)) := by decide +kernel

/-- info: 'Entry.routine_makes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms routine_makes

end Entry
