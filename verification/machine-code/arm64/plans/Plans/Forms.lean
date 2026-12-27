import ArmLower.FormsProof
import Entry.Rule

/-! The kernels of a plan have no instruction of a form that is not in the list of `ArmLower/Forms.lean`. -/

namespace Entry

open ArmLower

theorem body_forms {k : LeanNative.Loop.K} {f : Found} {is : Arm} (h : body k f = some is) : Listed is := by
  unfold body at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact emit_forms hc.1.2
    · cases h
  · cases h

end Entry
