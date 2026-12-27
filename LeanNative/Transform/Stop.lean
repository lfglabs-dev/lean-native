import LeanNative.IR.LNIR0

/-! Reasons of the default passes.

A pass that decides by walking over code returns `Except Stop _`. On failure it hands back
the code from the instruction where it stopped. The pass itself keeps only
`Except.toOption`, so a reported reason and the decision come from one walk. -/
namespace LeanNative.Transform
open LeanNative.IR.LNIR0

/-- Where a walk stopped: the code from that instruction on. -/
abbrev Stop := Code

@[simp] theorem toOption_ok {ε α} (a : α) : (Except.ok a : Except ε α).toOption = some a := rfl
@[simp] theorem toOption_error {ε α} (e : ε) : (Except.error e : Except ε α).toOption = none := rfl

@[simp] theorem toOption_map {ε α β} (f : α → β) (e : Except ε α) :
    (e.map f).toOption = e.toOption.map f := by cases e <;> rfl

@[simp] theorem toOption_ite {ε α} (c : Prop) [Decidable c] (a b : Except ε α) :
    (if c then a else b).toOption = if c then a.toOption else b.toOption := by split <;> rfl

end LeanNative.Transform
