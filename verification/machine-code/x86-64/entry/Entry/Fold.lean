import Entry.Emit
import Entry.Sum
import Rules.Fold

/-!
# One loop for every sum over an array

`foldRule g i`: the plan with the kernel of `Rules/Fold.lean`. The version with vectors is that of
`compileFast`, as in `Sum.lean`, and its proof is the one for all kernels.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-! ## The plan and its rule -/

/-- The plan for `total g i` with elements of `n` bits, with the choice `v` of the vectors. -/
def foldPlan (name : String) (n : Nat) (g : Term 64 .word) (i : Nat) (v : Nat × Nat) : Plan where
  name := name
  guard := []
  base := foldK name (foldExp n g) i
  needs := if shortBody n g then [.sse2, .cmov] else [.sse2, .cmov, .avx512f, .avx512dq]
  fast := some (X86Lower.vectors v.1 v.2 (foldK name (foldExp n g) i), [.sse2, .cmov, .avx512f, .avx512dq])

def foldRule (name : String) (n : Nat) (g : Term 64 .word) (i : Nat) (v : Nat × Nat) : Rule where
  toPlan := foldPlan name n g i v
  bounds h _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact (fold_run (g := (foldTerm n g).den) (foldExp_eval n g) i hb).1
  same k fs hk := by
    have e := vectors_same v.1 v.2 (foldK name (foldExp n g) i)
    simp only [foldPlan, Option.some.injEq, Prod.mk.injEq] at hk
    rw [← hk.1]
    refine ⟨e.1, e.2.1, fun h _ => e.2.2 ?_⟩
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact (fold_run (g := (foldTerm n g).den) (foldExp_eval n g) i hb).1

end Entry
