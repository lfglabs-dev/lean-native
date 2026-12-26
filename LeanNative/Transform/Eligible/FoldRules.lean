import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.Eligible.Scan

/-!
# `fold-scalar-init` and `scalar-join-args`

Both are rules of `FoldScalarInit.foldCode`. The declarations of the module only take rewrites away, so the tests
do not need them.
-/

namespace LeanNative.Transform.Eligible
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.FoldScalarInit

/-- `r` leaves every node without the shape alone. -/
structure Quiet (p : Code → Bool) (r : Rule) : Prop where
  alloc : ∀ ts d tag os ss k, p (.alloc d tag os ss k) = false → r.alloc ts d tag os ss k = .alloc d tag os ss k
  join : ∀ ts j ps b k, p (.jp j ps b k) = false → r.join ts j ps b k = .jp j ps b k

mutual
theorem foldCode_same {p r} (q : Quiet p r) (ts : Facts) : ∀ c, hit p c = false → foldCode r ts c = c
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h
  | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same q _ k h.2]
  | .alloc _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same q _ k h.2, q.alloc _ _ _ _ _ _ h.1]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldAlts_same q ts as h.2.1, foldOpt_same q ts df h.2.2]
  | .jp _ _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same q _ b h.2.1, foldCode_same q _ k h.2.2, q.join _ _ _ _ _ h.1]
  | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same q _ b h.2.1, foldCode_same q _ k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [foldCode]
theorem foldAlts_same {p r} (q : Quiet p r) (ts : Facts) : ∀ as, hitAlts p as = false → foldAlts r ts as = as
  | [], _ => by simp only [foldAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [foldAlts, foldCode_same q _ b h.1, foldAlts_same q ts as h.2]
theorem foldOpt_same {p r} (q : Quiet p r) (ts : Facts) : ∀ o, hitOpt p o = false → foldOpt r ts o = o
  | none, _ => by simp only [foldOpt]
  | some b, h => by simp only [foldOpt, foldCode_same q ts b (by simpa only [hitOpt] using h)]
end

theorem applyDecl_same {p : Code → Bool} {rules : Decl → Rule} {d : Decl} (q : Quiet p (rules d))
    (h : hit p d.body = false) : applyDecl rules d = d := by
  simp only [applyDecl, foldCode_same q _ d.body h]

namespace FoldScalarInit

/-- An object with scalar fields only, directly followed by an offset and a call. -/
def shape : Code → Bool
  | .alloc _ _ [] (_ :: _) (.letLit _ _ _ (.call ..)) => true
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem quiet (ds : List Decl) (d : Decl) : Quiet shape (initRule ds d) where
  alloc ts d tag os ss k h := by
    simp only [initRule, window]
    split
    next c =>
      obtain ⟨rfl, hs, _⟩ := c
      obtain _ | ⟨⟨z, s⟩, ss⟩ := ss
      · simp at hs
      · have : collect ds ts d 0 [d] ((z, s) :: ss) k = none := by
          unfold collect
          split
          · contradiction
          · simp [shape] at h
          · rfl
        rw [this]
    · rfl
  join _ _ _ _ _ _ := rfl

/-- Skipping loses no rewrite. -/
theorem complete (ds : List Decl) (d : Decl) (h : eligible d = false) : runDecl ds d = d :=
  applyDecl_same (quiet ds d) h

end FoldScalarInit

namespace ScalarJoinArgs
open LeanNative.Transform.ScalarJoinArgs

/-- A join with one parameter whose jumps build an object of two scalar fields. -/
def shape : Code → Bool
  | .jp _ [_] _ k => (layout k).isSome
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem quiet (ds : List Decl) (d : Decl) : Quiet shape (rules ds d) := by
  unfold rules
  split
  · refine ⟨fun _ _ _ _ _ _ _ => rfl, fun ts j ps b k h => ?_⟩
    simp only [factor]
    split
    next l e => simp [shape, e] at h
    · rfl
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- Skipping loses no rewrite. -/
theorem complete (ds : List Decl) (d : Decl) (h : eligible d = false) : applyDecl (rules ds) d = d :=
  applyDecl_same (quiet ds d) h

end ScalarJoinArgs
end LeanNative.Transform.Eligible
