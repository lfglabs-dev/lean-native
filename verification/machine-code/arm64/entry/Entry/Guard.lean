import LeanNative.Roadmap.Loop.Mach.Main

/-!
# Guards

A guard is a list of comparisons of an argument with a constant. The argument of a comparison is a word, extended with
zeros to 64 bits, or the size of a byte array.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Mach

/-- `parameter op bound`, on 64 bits. -/
structure Atom where
  param : Nat
  op : CmpOp
  bound : BitVec 64
  deriving Repr, DecidableEq

/-- All of the comparisons hold. -/
abbrev Guard := List Atom

/-- Argument `j`, as the guard sees it. -/
def value (xs : List Arg) (j : Nat) : BitVec 64 :=
  match xs[j]? with
  | some (.word _ v) => v.setWidth 64
  | some (.bytes b) => BitVec.ofNat 64 b.size
  | none => 0

def Atom.holds (a : Atom) (xs : List Arg) : Bool := a.op.eval (value xs a.param) a.bound

def Guard.holds (g : Guard) (xs : List Arg) : Bool := g.all (·.holds xs)

/-- The arguments have the declared types, and every size fits in a register. -/
def Typed : List PTy → List Arg → Prop
  | [], [] => True
  | .word w :: ps, .word w' _ :: xs => w' = w ∧ Typed ps xs
  | .bytes :: ps, .bytes b :: xs => b.size < 2 ^ 64 ∧ Typed ps xs
  | _, _ => False

/-! ## Arguments in registers -/

/-- The arguments `xs` are in the registers `A p, A (p + 1), ..`, in the way of the AAPCS64: a word with open upper bits;
a byte array as pointer and size. Nothing is said about the pointer or about memory. -/
inductive Regs (A : Nat → BitVec 64) : Nat → List PTy → List Arg → Prop where
  | nil {p} : Regs A p [] []
  | word {p w v ps xs} (hv : (A p).setWidth w.bits = v) (h : Regs A (p + 1) ps xs) :
      Regs A p (.word w :: ps) (.word w v :: xs)
  | bytes {p b ps xs} (hs : (A (p + 1)).toNat = b.size) (h : Regs A (p + 2) ps xs) :
      Regs A p (.bytes :: ps) (.bytes b :: xs)

theorem Regs.typed {A : Nat → BitVec 64} {p : Nat} {ps : List PTy} {xs : List Arg} (h : Regs A p ps xs) :
    Typed ps xs := by
  induction h with
  | nil => trivial
  | word _ _ ih => exact ⟨rfl, ih⟩
  | bytes hs _ ih => exact ⟨hs ▸ (A _).isLt, ih⟩

/-- The register that the guard reads for parameter `j`, and its width. -/
def place : List PTy → Nat → Nat → Option (IntWidth × Nat)
  | [], _, _ => none
  | .word w :: _, 0, p => some (w, p)
  | .bytes :: _, 0, p => some (.i64, p + 1)
  | .word _ :: ps, j + 1, p => place ps j (p + 1)
  | .bytes :: ps, j + 1, p => place ps j (p + 2)

theorem place_value {A : Nat → BitVec 64} {p : Nat} {ps : List PTy} {xs : List Arg} (h : Regs A p ps xs) :
    ∀ {j w q}, place ps j p = some (w, q) →
      ((A q).setWidth w.bits).setWidth 64 = value xs j ∧ q < p + argCount ps := by
  induction h with
  | nil => intro j w q h; cases h
  | word hv _ ih =>
    intro j w q h
    cases j with
    | zero => cases h; exact ⟨by rw [hv]; rfl, by simp only [argCount]; omega⟩
    | succ j => exact ⟨(ih h).1, by have := (ih h).2; simp only [argCount]; omega⟩
  | @bytes p b ps xs hs _ ih =>
    intro j w q h
    cases j with
    | zero =>
      cases h
      refine ⟨?_, by simp only [argCount]; omega⟩
      show ((A (p + 1)).setWidth 64).setWidth 64 = BitVec.ofNat 64 b.size
      rw [← hs]; simp
    | succ j => exact ⟨(ih h).1, by have := (ih h).2; simp only [argCount]; omega⟩

theorem Regs.congr {A B : Nat → BitVec 64} {p : Nat} {ps : List PTy} {xs : List Arg} (h : Regs A p ps xs) :
    (∀ q, q < p + argCount ps → B q = A q) → Regs B p ps xs := by
  induction h with
  | nil => intro _; exact .nil
  | word hv _ ih =>
    intro e
    simp only [argCount] at e
    exact .word (by rw [e _ (by omega)]; exact hv) (ih fun q hq => e q (by omega))
  | bytes hs _ ih =>
    intro e
    simp only [argCount] at e
    exact .bytes (by rw [e _ (by omega)]; exact hs) (ih fun q hq => e q (by omega))

theorem args_congr {rd wr : BitVec 64 → Prop} {A B : Nat → BitVec 64} {m : FlatMem} {p : Nat} {ps : List PTy}
    {xs : List Arg} (h : Args rd wr A m p ps xs) : (∀ q, q < p + argCount ps → B q = A q) → Args rd wr B m p ps xs := by
  induction h with
  | nil => intro _; exact .nil
  | word hv _ ih =>
    intro e
    simp only [argCount] at e
    exact .word (by rw [e _ (by omega)]; exact hv) (ih fun q hq => e q (by omega))
  | bytes h1 h2 h3 _ ih =>
    intro e
    simp only [argCount] at e
    exact .bytes (by rw [e _ (by omega)]; exact h1) (by rw [e _ (by omega)]; exact h2)
      (by rw [e _ (by omega)]; exact h3) (ih fun q hq => e q (by omega))

end Entry
