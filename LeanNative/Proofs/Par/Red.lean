import LeanNative.Transform.ParSum

/-! # The joining operations are associative and have 0 on the right as unit -/

namespace ThreadRules
open LeanNative.Replace (Exp)

theorem Red.exp_eval (o : Red) (vs : List LeanNative.Replace.Val) (i z : UInt64) (a b : Exp) :
    (o.exp a b).eval vs i z = o.eval (a.eval vs i z) (b.eval vs i z) := by
  cases o <;> first | rfl | simp [Red.exp, Red.eval, Exp.eval, _root_.LeanNative.Replace.Cmp.eval]

theorem Red.zero_right (o : Red) (a : UInt64) : o.eval a 0 = a := by cases o <;> simp [Red.eval]

theorem Red.assoc (o : Red) (a b c : UInt64) : o.eval (o.eval a b) c = o.eval a (o.eval b c) := by
  cases o with
  | add => exact UInt64.add_assoc a b c
  | or => exact UInt64.or_assoc a b c
  | xor => exact UInt64.xor_assoc a b c
  | max =>
    simp only [Red.eval, UInt64.lt_iff_toNat_lt]
    by_cases h₁ : a.toNat < b.toNat <;> by_cases h₂ : b.toNat < c.toNat <;> by_cases h₃ : a.toNat < c.toNat <;>
      simp only [h₁, h₂, h₃, ite_true, ite_false] <;> omega

theorem Red.comm (o : Red) (a b : UInt64) : o.eval a b = o.eval b a := by
  cases o with
  | add => exact UInt64.add_comm a b
  | or => exact UInt64.or_comm a b
  | xor => exact UInt64.xor_comm a b
  | max =>
    simp only [Red.eval, UInt64.lt_iff_toNat_lt]
    by_cases h₁ : a.toNat < b.toNat <;> by_cases h₂ : b.toNat < a.toNat <;>
      simp only [h₁, h₂, ite_true, ite_false] <;> first | omega | exact UInt64.toNat_inj.1 (by omega)

end ThreadRules
