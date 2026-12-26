import Entry.Correct

/-!
# The feature word made from CPUID and XCR0

`FeatureWordTrue` is what the theorems about an entry assume of the CPU. Here it is proved for the word that a program makes at its
start with the rule `wordOf`: a feature gets its bit if CPUID reports it, and one of AVX-512 only if CPUID also shows OSXSAVE and
XGETBV shows that the operating system has switched on the five states SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM. The proof uses the
CPU model's own conditions on a machine (`UserConfig.Valid`): a reported feature works, and all processors report the same.
That a program follows the rule is not said here. `build-exe` uses the bytes of `CpuWord.lean`, and `cpuWord_true` is about them;
`test/feature.h` is the rule in C, for the tests.
-/

namespace Entry

open X86 X86.User Kernels X86Lower

/-- The features that need the operating system. -/
def needsOs (f : Feature) : Bool := [Feature.avx512f, .avx512dq, .avx512vl].contains f

/-- SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM in XCR0. -/
def states : U64 := 0xe6

/-- **The rule for the program start.** `reports f` is the bit of `f` in the answer of CPUID, `osxsave` bit 27 of ECX for leaf 1, and
`xcr0` the answer of XGETBV for ECX = 0, looked at only if `osxsave` is set. -/
def wordOf (reports : Feature → Bool) (osxsave : Bool) (xcr0 : U64) : U64 :=
  mask (table.filter fun f => reports f && (!needsOs f || osxsave && xcr0 &&& states == states))

theorem or_and (a b c : U64) : (a ||| b) &&& c = a &&& c ||| b &&& c := by
  ext i; simp [Bool.and_or_distrib_right]

/-- A bit of a mask belongs to one of its features. -/
theorem bit_of_mask {f : Feature} : ∀ {fs : List Feature}, (∀ g ∈ fs, g ∈ table) → mask fs &&& bit f ≠ 0 → f ∈ fs
  | [], _, h => absurd (by simp [mask]) h
  | g :: fs, hs, h => by
    by_cases e : f = g
    · exact e ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (bit_of_mask (fun g hg => hs g (List.mem_cons_of_mem _ hg)) fun z => h ?_)
      have apart : bit g &&& bit f = 0 := by
        by_cases hf : f ∈ table
        · have all : ∀ g ∈ table, ∀ f ∈ table, f ≠ g → bit g &&& bit f = 0 := by decide +kernel
          exact all g (hs g List.mem_cons_self) f hf e
        · rw [bit.eq_1 f, ite_eq_right hf]; exact BitVec.and_zero
      rw [mask, or_and, z, apart]; rfl

theorem reports_alike {h : UserConfig} {e : Evidence} (valid : h.Valid e) {f : Feature} (hf : f ∈ table) (j k) :
    (h.cfg.cpu j).reports f = (h.cfg.cpu k).reports f := by
  have s := valid.homogeneous j k 0
  simp only [featureLeaves, List.map_cons, List.cons.injEq, CpuidResult.mk.injEq] at s
  have one : ((h.cfg.cpu j).cpuid 1 0).ecx = ((h.cfg.cpu k).cpuid 1 0).ecx ∧
      ((h.cfg.cpu j).cpuid 1 0).edx = ((h.cfg.cpu k).cpuid 1 0).edx := ⟨s.1.2.2.1, s.1.2.2.2⟩
  have seven : (h.cfg.cpu j).cpuid 7 0 = (h.cfg.cpu k).cpuid 7 0 := s.2.2.2.2.1
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (·.bit 26) one.2
  · exact congrArg (·.bit 15) one.2
  · exact congrArg (·.bit 23) one.1
  · exact congrArg (·.ebx.bit 16) seven
  · exact congrArg (·.ebx.bit 17) seven
  · exact congrArg (·.ebx.bit 31) seven

theorem states_on {x : Xcr0} (h : x.toBits &&& states = states) :
    (x.sse && x.avx && x.opmask && x.zmmHi256 && x.hi16Zmm) = true := by
  obtain ⟨x87, sse, avx, r, c, o, z, i, p, t, d, a⟩ := x
  revert h
  revert x87 sse avx r c o z i p t d a
  decide +kernel

/-- **A word made by the rule is true**, whichever processor `j` answered CPUID. -/
theorem feature_word_true {h : UserConfig} {e : Evidence} (valid : h.Valid e) (j : Fin (h.lastCore + 1)) {xcr0 : U64}
    (read : h.osxsave = true → xcr0 = h.xcr0.toBits) :
    FeatureWordTrue h (wordOf (h.cfg.cpu j).reports h.osxsave xcr0) := by
  have found {f} (w : wordOf (h.cfg.cpu j).reports h.osxsave xcr0 &&& bit f ≠ 0) := List.mem_filter.1
    (bit_of_mask (fun g hg => (List.mem_filter.1 hg).1) w)
  refine ⟨fun f w k => ?_, fun w => ?_⟩
  · obtain ⟨t, r⟩ := found w
    rw [Bool.and_eq_true] at r
    exact valid.config.reportedWorks k f (reports_alike valid t j k ▸ r.1)
  · have r := (found w).2
    simp only [show needsOs .avx512f = true by decide, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at r
    obtain ⟨-, o, s⟩ := r
    exact ⟨o, states_on (read o ▸ s)⟩

end Entry
