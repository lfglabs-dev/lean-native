import LeanNative.IR.LNIR0

/-!
# Ranges and relations between variables (`LeanNative.Analysis.RangeFacts`)

The fact language of `Transform.RangeSpec`. A fact speaks about the number a variable holds: the value
of an immediate `Nat`, or the unsigned value of a machine word of any width. All arithmetic on bounds is
exact `Nat` arithmetic, so a derived bound never wraps. `Proofs.Passes.RangeFactsProofs` proves that
every rule here keeps the facts true.
-/

namespace LeanNative.Analysis.RangeFacts
open LeanNative.IR LeanNative.IR.LNIR0

inductive Cmp where
  | lt | le | eq
  deriving Repr, DecidableEq, BEq, Inhabited

def Cmp.eval : Cmp → Nat → Nat → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)

/-- What is known of the order of two numbers: the outcomes that are still possible. A test is the set of
    outcomes on which it answers yes, so one rule covers every test and its negation. -/
structure Rel where
  lt : Bool
  eq : Bool
  gt : Bool
  deriving Repr, DecidableEq, Inhabited

def Rel.eval (r : Rel) (a b : Nat) : Bool := if a < b then r.lt else if a = b then r.eq else r.gt

def Rel.not (r : Rel) : Rel := ⟨!r.lt, !r.eq, !r.gt⟩
def Rel.inter (r s : Rel) : Rel := ⟨r.lt && s.lt, r.eq && s.eq, r.gt && s.gt⟩
def Rel.none (r : Rel) : Bool := !r.lt && !r.eq && !r.gt

def Cmp.rel : Cmp → Rel
  | .lt => ⟨true, false, false⟩
  | .le => ⟨true, true, false⟩
  | .eq => ⟨false, true, false⟩

/-- `nat x`: an immediate `Nat` below `2^63` whose word is also held by the shadow variable of `x`.
    `rng x lo hi`: `lo ≤ x ≤ hi`. `le x y k`: `x + k ≤ y`. `cmp b r x y`: `b` is not 0 exactly when the
    order of `x` and `y` is in `r`. `fld x i hi`: field `i` of the object `x` holds an immediate `Nat` of at most
    `hi`, below `2^63`. It speaks about the heap, so `calm` drops it where the heap may change. -/
inductive Fact where
  | nat (x : VarId)
  | rng (x : VarId) (lo hi : Nat)
  | le  (x y : VarId) (k : Nat)
  | cmp (b : VarId) (r : Rel) (x y : VarId)
  | fld (x : VarId) (i hi : Nat)
  deriving Repr, DecidableEq, Inhabited

def Fact.uses (z : VarId) : Fact → Bool
  | .nat x | .rng x .. | .fld x .. => x == z
  | .le x y _ => x == z || y == z
  | .cmp b _ x y => b == z || x == z || y == z

abbrev Facts := List Fact

def kill (Γ : Facts) (z : VarId) : Facts := Γ.filter fun f => !f.uses z

/-- The facts that a change of the heap leaves true. -/
def calm (Γ : Facts) : Facts := Γ.filter fun | .fld .. => false | _ => true

/-- A bound on the immediate `Nat` in field `i` of `x`. -/
def fieldOf : Facts → VarId → Nat → Option Nat
  | [], _, _ => none
  | .fld y j hi :: Γ, x, i => if y = x ∧ j = i then some hi else fieldOf Γ x i
  | _ :: Γ, x, i => fieldOf Γ x i

def isNat (Γ : Facts) (x : VarId) : Bool := decide (Fact.nat x ∈ Γ)

/-- The intersection of every range recorded for `x`. -/
def rngOf : Facts → VarId → Option (Nat × Nat)
  | [], _ => none
  | .rng y lo hi :: Γ, x =>
    if y = x then
      match rngOf Γ x with
      | some (l, h) => some (max lo l, min hi h)
      | none => some (lo, hi)
    else rngOf Γ x
  | _ :: Γ, x => rngOf Γ x

def best : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | a, none => a
  | none, b => b

/-- The largest `k` with a recorded `x + k ≤ y`. -/
def direct : Facts → VarId → VarId → Option Nat
  | [], _, _ => none
  | .le a b k :: Γ, x, y => if a = x ∧ b = y then best (some k) (direct Γ x y) else direct Γ x y
  | _ :: Γ, x, y => direct Γ x y

/-- As `direct Γ x y`, also through one intermediate variable. `all` is the whole context. -/
def through (all : Facts) : Facts → VarId → VarId → Option Nat
  | [], _, _ => none
  | .le a b k :: Γ, x, y =>
    if a = x then best ((direct all b y).map (k + ·)) (through all Γ x y) else through all Γ x y
  | _ :: Γ, x, y => through all Γ x y

def apart (Γ : Facts) (x y : VarId) : Option Nat :=
  match rngOf Γ x, rngOf Γ y with
  | some (_, h), some (l, _) => if h ≤ l then some (l - h) else none
  | _, _ => none

def gap (Γ : Facts) (x y : VarId) : Option Nat :=
  best (direct Γ x y) (best (through Γ Γ x y) (apart Γ x y))

def atLeast (k : Nat) : Option Nat → Bool
  | some g => decide (k ≤ g)
  | none => false

/-- The outcomes that the recorded distances leave open. -/
def known (Γ : Facts) (x y : VarId) : Rel :=
  let up := gap Γ x y
  let down := gap Γ y x
  ⟨!atLeast 0 down, !(atLeast 1 up || atLeast 1 down), !atLeast 0 up⟩

/-- Yes if every open outcome is in the set, no if none is. -/
def decided (Γ : Facts) (r : Rel) (x y : VarId) : Option Bool :=
  let k := known Γ x y
  if (k.inter r.not).none then some true else if (k.inter r).none then some false else none

/-- `x + k ≤ y`, with the ranges it narrows. -/
def close (Γ : Facts) (x y : VarId) (k : Nat) : Facts :=
  .le x y k :: match rngOf Γ x, rngOf Γ y with
    | some (lx, hx), some (ly, hy) => [.rng x lx (min hx (hy - k)), .rng y (max ly (lx + k)) hy]
    | _, _ => []

/-- What it says that the order of `x` and `y` is in `r`. -/
def learn (Γ : Facts) (r : Rel) (x y : VarId) : Facts :=
  let r := r.inter (known Γ x y)
  let strict := if r.eq then 0 else 1
  (if r.gt then [] else close Γ x y strict) ++ if r.lt then [] else close Γ y x strict

/-- Facts of the branch taken when `b` equals the literal `l`; `all` is the whole context. -/
def refine (all : Facts) (b : VarId) (l : Lit) : Facts → Facts
  | [] => []
  | .cmp c r x y :: Γ =>
    if c = b then
      match l with
      | .word s w => learn all (if (s.clamp w).toNat = 0 then r.not else r) x y ++ refine all b l Γ
      | _ => refine all b l Γ
    else refine all b l Γ
  | _ :: Γ => refine all b l Γ

/-- Facts of `a` that also hold of `d` when both hold the same number. -/
def carry (a d : VarId) : Facts → Facts
  | [] => []
  | .rng x lo hi :: Γ => if x = a then .rng d lo hi :: carry a d Γ else carry a d Γ
  | .cmp b op x y :: Γ => if b = a then .cmp d op x y :: carry a d Γ else carry a d Γ
  | _ :: Γ => carry a d Γ

def entails1 (Γ : Facts) : Fact → Bool
  | .nat x => isNat Γ x
  | .rng x lo hi => match rngOf Γ x with | some (l, h) => decide (lo ≤ l ∧ h ≤ hi) | none => false
  | .le x y k => atLeast k (gap Γ x y)
  | .cmp .. => false
  | .fld x i hi => decide (Fact.fld x i hi ∈ Γ)

def Fact.rename (ρ : VarId → VarId) : Fact → Fact
  | .nat x => .nat (ρ x)
  | .rng x lo hi => .rng (ρ x) lo hi
  | .le x y k => .le (ρ x) (ρ y) k
  | .cmp b op x y => .cmp (ρ b) op (ρ x) (ρ y)
  | .fld x i hi => .fld (ρ x) i hi

/-- The certificate facts that `Γ` does not give, after renaming parameters to arguments. -/
def missing (Γ C : Facts) (ρ : VarId → VarId) : Facts := C.filter fun f => !entails1 Γ (f.rename ρ)

end LeanNative.Analysis.RangeFacts
