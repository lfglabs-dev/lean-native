import Plans.Quick
import Plans.Slots

/-!
# Terms on one word, with the constants in registers

A term on the slots of Lean arrays as an expression of 64 bits. The constants of a list are in the 64-bit variables from 10 on, so that a
round of a loop does not make them again. This works for every term, also for one with a product or a quotient, which vectors do not have.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-- The first variable for a constant. -/
def held : Nat := 10

/-- The constants go into the variables from `held + i` on. -/
def holdAll : Nat → List Nat → Stmt
  | _, [] => .skip
  | i, v :: cs => .seq (.set .i64 (held + i) (c64 v)) (holdAll (i + 1) cs)

/-- Variable `held + i` has the constant `cs[i]`. -/
def Held (cs : List Nat) (env : Env) : Prop := ∀ i v, cs[i]? = some v → env.get (.i64, held + i) = BitVec.ofNat 64 v

theorem holdAll_exec {inp : Nat → ByteArray} (cs : List Nat) : ∀ (i : Nat) (s : St), ((holdAll i cs).exec inp s).ok = s.ok ∧
    ((holdAll i cs).exec inp s).bufs = s.bufs ∧
    (∀ v : Var, (∀ j, v ≠ (.i64, held + (i + j))) → ((holdAll i cs).exec inp s).vars.get v = s.vars.get v) ∧
    ∀ j u, cs[j]? = some u → ((holdAll i cs).exec inp s).vars.get (.i64, held + (i + j)) = BitVec.ofNat 64 u := by
  induction cs with
  | nil => intro i s; exact ⟨rfl, rfl, fun _ _ => rfl, fun j u h => by simp at h⟩
  | cons v cs ih =>
    intro i s
    let t := s.setVar (.i64, held + i) (BitVec.ofNat 64 v)
    have e : (holdAll i (v :: cs)).exec inp s = (holdAll (i + 1) cs).exec inp t := rfl
    obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) t
    rw [e]
    refine ⟨h1, h2, fun x hx => (h3 x fun j => ?_).trans (setVar_ne _ _ (hx 0)), fun j u hu => ?_⟩
    · rw [show i + 1 + j = i + (j + 1) by omega]; exact hx _
    · cases j with
      | zero =>
        cases Option.some.inj hu
        exact (h3 _ fun j e => by have : held + (i + 0) = held + (i + 1 + j) := congrArg Prod.snd e; omega).trans (setVar_same _ _ _)
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact h4 j u hu

theorem holdAll_assigned {k : Nat} (hk : k < held) : ∀ (cs : List Nat) (i : Nat), (Ty.i64, k) ∉ (holdAll i cs).assigned
  | [], _ => by simp [holdAll, Stmt.assigned]
  | _ :: cs, i => by
    have := holdAll_assigned hk cs (i + 1)
    simp only [holdAll, Stmt.assigned, List.mem_append, List.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => by omega, this⟩

def heldLit (cs : List Nat) (v : Nat) : Exp .i64 := if cs[cs.idxOf v]? = some v then v64 (held + cs.idxOf v) else c64 v

/-- `Term.exp` with the constants `cs` in variables, but not the distance of a shift. -/
def Term.held (cs : List Nat) (e : Exp .i64) : {k : Kind} → Term 64 k → Exp (k.width .i64)
  | _, .x => e
  | _, .lit v => heldLit cs v
  | _, .bin op a b => .bin (w := .i64) op.bin (a.held cs e) (if op = .shl ∨ op = .shr then b.exp (w := .i64) e else b.held cs e)
  | _, .ite c a b => .sel (w := .i64) (c.held cs e) (a.held cs e) (b.held cs e)
  | _, .bool b => .lit (w := .i1) (BitVec.ofBool b)
  | _, .cmp op a b => .cmp (w := .i64) op.op (a.held cs e) (b.held cs e)
  | _, .and a b => .bin (w := .i1) .and_ (a.held cs e) (b.held cs e)
  | _, .or a b => .bin (w := .i1) .or_ (a.held cs e) (b.held cs e)
  | _, .not a => .cmp (w := .i1) .eq (a.held cs e) (.lit (w := .i1) 0#1)

theorem Term.held_eval {cs : List Nat} {env : Env} (h : Held cs env) (e : Exp .i64) {k : Kind} (t : Term 64 k) :
    (t.held cs e).eval env = (t.exp (w := .i64) e).eval env := by
  induction t with
  | x | bool => rfl
  | lit v =>
    show (heldLit cs v).eval env = BitVec.ofNat 64 v
    unfold heldLit
    split
    · next hv => exact h _ _ hv
    · rfl
  | bin op a b ha hb =>
    simp only [Term.held, Term.exp, Exp.eval]
    rw [ha]
    split
    · rfl
    · rw [hb]
  | ite c a b hc ha hb => simp only [Term.held, Term.exp, Exp.eval, hc, ha, hb]
  | cmp op a b ha hb => simp only [Term.held, Term.exp, Exp.eval, ha, hb]; rfl
  | and a b ha hb | or a b ha hb => simp only [Term.held, Term.exp, Exp.eval, ha, hb]
  | not a ha => simp only [Term.held, Term.exp, Exp.eval, ha]; rfl

/-- A product of 32 bits compared with a constant: it is computed in the upper half of the word, so that nothing has to be cut off. -/
def Term.upper : {k : Kind} → Term 64 k → Term 64 k
  | _, .cmp op (.bin .and (.bin .mul a (.lit k)) (.lit m)) (.lit c) =>
    if m = 2 ^ 32 - 1 ∧ c < 2 ^ 32 then .cmp op (.bin .mul a (.lit (k * 2 ^ 32 % 2 ^ 64))) (.lit (c * 2 ^ 32))
    else .cmp op (.bin .and (.bin .mul a (.lit k)) (.lit m)) (.lit c)
  | _, .and a b => .and a.upper b.upper
  | _, .or a b => .or a.upper b.upper
  | _, .not a => .not a.upper
  | _, .ite c a b => .ite c.upper a.upper b.upper
  | _, .bin op a b => .bin op a.upper b.upper
  | _, t => t

theorem upper_product (a : BitVec 64) (k : Nat) : (a * BitVec.ofNat 64 (k * 2 ^ 32 % 2 ^ 64)).toNat =
    (a * BitVec.ofNat 64 k &&& BitVec.ofNat 64 (2 ^ 32 - 1)).toNat * 2 ^ 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_mod_mod,
    ← Nat.mul_assoc]
  generalize a.toNat * k = y
  omega

theorem Term.upper_den (x : BitVec 64) {k : Kind} (t : Term 64 k) : t.upper.den x = t.den x := by
  fun_induction Term.upper t with
  | case1 op a k m c h =>
    obtain ⟨rfl, hc⟩ := h
    have e := upper_product (a.den x) k
    have l : (BitVec.ofNat 64 (c * 2 ^ 32)).toNat = (BitVec.ofNat 64 c).toNat * 2 ^ 32 := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    show op.den (a.den x * BitVec.ofNat 64 (k * 2 ^ 32 % 2 ^ 64)) (BitVec.ofNat 64 (c * 2 ^ 32)) =
      op.den (a.den x * BitVec.ofNat 64 k &&& BitVec.ofNat 64 (2 ^ 32 - 1)) (BitVec.ofNat 64 c)
    refine Cmp.den_mono op ?_ ?_ <;> rw [e, l] <;> omega
  | case2 => rfl
  | case3 a b ha hb | case4 a b ha hb => simp only [Term.den, ha, hb]
  | case5 a ha => simp only [Term.den, ha]
  | case6 c a b hc ha hb => simp only [Term.den, hc, ha, hb]
  | case7 op a b ha hb => simp only [Term.den, ha, hb]
  | case8 => rfl

/-- A term for numbers of 32 bits, on the slot. -/
def slotCond (c : Term 32 .cond) : Term 64 .cond := (c.widen 64 true).simp.quick.onSlot.upper.once
def slotWord (g : Term 32 .word) : Term 64 .word := (g.widen 64 true).simp.quick.toSlot.upper.once

end Entry
