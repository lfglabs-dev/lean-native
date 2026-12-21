import LeanNative.Admission.Contract
import LeanNative.Roadmap.IR11MaxSegmentSum

namespace LeanNative.Admission
open IR11MaxSegmentSum

/-- The right scan needs only two of the four fields used for arbitrary joins. -/
private theorem segmentMaxima_eq (xs : List Int) :
    segmentMaxima xs = ((mssSummarize xs).maxPref, (mssSummarize xs).best) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := (mssSummarize xs).bounds
    unfold segmentMaxima at *
    rw [List.foldr_cons, ih, mss_cons]
    simp only [mssJoin, mssElem]
    apply Prod.ext <;> dsimp <;> omega

theorem maxSegmentSumClient_eq_ir11_summarize (xs : List Int) :
    maxSegmentSumClient xs = (mssSummarize xs).best.toNat.toUInt64 := by
  unfold maxSegmentSumClient
  rw [segmentMaxima_eq]

theorem maxSegmentSumClient_eq_ir11_ref (xs : List Int) :
    maxSegmentSumClient xs = (mssExhaustiveRef xs).toNat.toUInt64 := by
  rw [maxSegmentSumClient_eq_ir11_summarize, mss_best_eq_ref]

theorem maxSegmentSumClient_eq_ir11_join (xs ys : List Int) :
    maxSegmentSumClient (xs ++ ys) =
      (mssJoin (mssSummarize xs) (mssSummarize ys)).best.toNat.toUInt64 := by
  rw [maxSegmentSumClient_eq_ir11_summarize, mssSummarize, mssMonoid.summarize_append]
  rfl

end LeanNative.Admission
