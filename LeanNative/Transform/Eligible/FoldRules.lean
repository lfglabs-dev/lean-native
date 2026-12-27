import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.Eligible.Scan

/-!
# `fold-scalar-init` and `scalar-join-args`

The declarations of the module only take rewrites away, so the tests do not need them.
-/

namespace LeanNative.Transform.Eligible
open LeanNative.IR LeanNative.IR.LNIR0

namespace FoldScalarInit
open LeanNative.Transform.FoldScalarInit

/-- An object with a scalar field, directly followed by an offset and a call. -/
def shape : Code → Bool
  | .alloc _ _ _ (_ :: _) (.letLit _ _ _ (.call ..)) => true
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem window_same (free : List String) (d : VarId) (tag : Nat) (os : List VarId) (ss : Slots) (k : Code)
    (h : shape (.alloc d tag os ss k) = false) : window free d tag os ss k = .alloc d tag os ss k := by
  rw [window_eq]
  split
  next c =>
    obtain ⟨hk, hs, _⟩ := c
    exfalso
    unfold startsWrite at hk
    split at hk
    · cases ss
      · simp at hs
      · simp [shape] at h
    · contradiction
  · rfl

variable (free : List String)

mutual
theorem foldCode_same : ∀ c, hit shape c = false → foldCode free c = c
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h
  | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same k h.2]
  | .alloc _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same k h.2, window_same free _ _ _ _ _ h.1]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldAlts_same as h.2.1, foldOpt_same df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCode, foldCode_same b h.2.1, foldCode_same k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [foldCode]
theorem foldAlts_same : ∀ as, hitAlts shape as = false → foldAlts free as = as
  | [], _ => by simp only [foldAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [foldAlts, foldCode_same b h.1, foldAlts_same as h.2]
theorem foldOpt_same : ∀ o, hitOpt shape o = false → foldOpt free o = o
  | none, _ => by simp only [foldOpt]
  | some b, h => by simp only [foldOpt, foldCode_same b (by simpa only [hitOpt] using h)]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl free d = d := by
  simp only [runDecl, foldCode_same free d.body h]

end FoldScalarInit

namespace ScalarJoinArgs
open LeanNative.Transform.ScalarJoinArgs

/-- A join whose first steps drop a parameter that may be a fresh object. -/
def shape (fresh : VarId → Bool) : Code → Bool
  | .jp _ ps b _ => (candidate fresh ps b).isSome
  | _ => false

/-- The second half is the test of the fold that runs after the sinking. -/
def eligible (d : Decl) : Bool := hit (shape (freshNames d).testBit) d.body || FoldScalarInit.eligible d

variable {fresh : VarId → Bool}

theorem split_none {ps : List Param} {b k : Code} (h : (candidate fresh ps b).isSome = false) :
    split fresh ps b k = none := by
  simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  simp only [split_eq, h]

theorem set_none (j : JoinPointId) : Splits.set (fun _ => none) j none = fun _ => none := by
  funext i; simp only [Splits.set, ite_self]

mutual
theorem sink_same (n : Nat) : ∀ c, hit (shape fresh) c = false → sink fresh (fun _ => none) n c = (c, n)
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h
  | .rcDec _ _ k, h | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sink, sink_same n k h.2]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sink, sinkAlts_same n as h.2.1, sinkOpt_same n df h.2.2]
  | .jp _ _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sink, split_none h.1, set_none, sink_same n b h.2.1, sink_same n k h.2.2]
  | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sink, sink_same n b h.2.1, sink_same n k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [sink]
theorem sinkAlts_same (n : Nat) :
    ∀ as, hitAlts (shape fresh) as = false → sinkAlts fresh (fun _ => none) n as = (as, n)
  | [], _ => by simp only [sinkAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [sinkAlts, sink_same n b h.1, sinkAlts_same n as h.2]
theorem sinkOpt_same (n : Nat) : ∀ o, hitOpt (shape fresh) o = false → sinkOpt fresh (fun _ => none) n o = (o, n)
  | none, _ => by simp only [sinkOpt]
  | some b, h => by simp only [sinkOpt, sink_same n b (by simpa only [hitOpt] using h)]
end

theorem sinkDecls_same (d : Decl) (h : hit (shape (freshNames d).testBit) d.body = false) :
    ∀ n, sinkDecls n d = d
  | 0 => rfl
  | n + 1 => by
    have : sinkDecl d = d := by simp only [sinkDecl, sink_same _ d.body h]
    simp only [sinkDecls, this, sinkDecls_same d h n, ite_self]

/-- Skipping loses no rewrite. -/
theorem complete (free : List String) (d : Decl) (h : eligible d = false) :
    Transform.FoldScalarInit.runDecl free (sinkDecls rounds d) = d := by
  simp only [eligible, Bool.or_eq_false_iff] at h
  rw [sinkDecls_same d h.1, FoldScalarInit.complete free d h.2]

/-- The names of the declarations stay, so the setters that the module defines are the same after the sinking. -/
theorem sinkDecls_name : ∀ n d, (sinkDecls n d).name = d.name
  | 0, _ => rfl
  | n + 1, d => by
    simp only [sinkDecls]
    split
    · rfl
    · exact sinkDecls_name n _

theorem factorModule_eq (m : Module) : factorModule m = { m with
    decls := m.decls.map fun d =>
      Transform.FoldScalarInit.runDecl (Transform.FoldScalarInit.runtimeSetters m.decls) (sinkDecls rounds d) } := by
  have : Transform.FoldScalarInit.runtimeSetters (m.decls.map (sinkDecls rounds)) =
      Transform.FoldScalarInit.runtimeSetters m.decls := by
    simp only [Transform.FoldScalarInit.runtimeSetters, List.any_map, Function.comp_def, sinkDecls_name]
  simp only [factorModule, Transform.FoldScalarInit.runModule, sinkRounds, this, List.map_map, Function.comp_def]

end ScalarJoinArgs
end LeanNative.Transform.Eligible
