import X86Lower.Fast

/-!
# Guards

A guard is a list of comparisons of an argument with a constant. The argument of a comparison is a word, extended with
zeros to 64 bits, or the size of a byte array. A `Rule` is a kernel in one or two versions with a guard, and with proofs
that the guard is enough.
-/

namespace Entry

open X86 LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Mach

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

/-- What the stub is made from: a kernel, and perhaps one for more CPU features, each with the features that its code
needs. The checker compares the features with the code. -/
structure Plan where
  name : String
  guard : Guard
  base : K
  needs : List Feature := []
  fast : Option (K × List Feature) := none
  /-- The code leaves the start contents of the output buffer as they are, and the proofs of the rule allow any. If this is
  false, the code clears the buffer or writes all of it. -/
  anyStart : Bool := false
  /-- Numbers that the code first adds to arguments, given by their places in the calling convention. So a caller can pass the
  pointer to an object, and the kernel gets a pointer into it. -/
  moves : List (Nat × BitVec 64) := []

/-- For the arguments `xs` the kernel is in bounds, and its result satisfies `post`; if `any`, for all start contents of the
output buffer. -/
structure Meets (any : Bool) (k : K) (xs : List Arg) (post : Res → Prop) : Prop where
  bounds : k.inBounds xs = true
  denote : post (k.denote xs)
  start : any = true → ∀ B, B.size = ((k.start xs).bufs.get 0).size →
    let t := k.body.exec (inputBuf xs) { k.start xs with bufs := Bufs.put #[] 0 B }
    t.ok = true ∧ post (.buf (t.bufs.get 0))

/-- A plan with its proofs. `meets` cannot be left out: no rule without a guard that is enough. -/
structure Rule extends Plan where
  /-- What the result is. -/
  post : List Arg → Res → Prop := fun xs r => r = base.denote xs
  /-- **Guard true → in bounds, with the right result.** -/
  meets : ∀ {xs}, Typed base.params xs → guard.holds xs = true → Meets anyStart base xs (post xs)
  /-- The same for the fast version; it has the same interface. -/
  same : ∀ k fs, fast = some (k, fs) → k.params = base.params ∧ k.out = base.out ∧
    ∀ {xs}, Typed base.params xs → guard.holds xs = true → Meets anyStart k xs (post xs)

/-! ## Arguments in registers -/

/-- The arguments `xs` are in the registers `A p, A (p + 1), ..`, in the way of the System V convention: a word with open upper bits;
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

end Entry
