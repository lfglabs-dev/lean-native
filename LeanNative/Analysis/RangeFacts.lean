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

/-- `nat x`: an immediate `Nat` below `2^63` whose word is also held by the shadow variable of `x`.
    `rng x lo hi`: `lo ≤ x ≤ hi`. `le x y k`: `x + k ≤ y`. `cmp b op x y`: `b` is the outcome of `op x y`. -/
inductive Fact where
  | nat (x : VarId)
  | rng (x : VarId) (lo hi : Nat)
  | le  (x y : VarId) (k : Nat)
  | cmp (b : VarId) (op : Cmp) (x y : VarId)
  deriving Repr, DecidableEq, Inhabited

def Fact.uses (z : VarId) : Fact → Bool
  | .nat x | .rng x .. => x == z
  | .le x y _ => x == z || y == z
  | .cmp b _ x y => b == z || x == z || y == z

abbrev Facts := List Fact

def kill (Γ : Facts) (z : VarId) : Facts := Γ.filter fun f => !f.uses z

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

def decided (Γ : Facts) (op : Cmp) (x y : VarId) : Option Bool :=
  match op with
  | .lt => if atLeast 1 (gap Γ x y) then some true else if atLeast 0 (gap Γ y x) then some false else none
  | .le => if atLeast 0 (gap Γ x y) then some true else if atLeast 1 (gap Γ y x) then some false else none
  | .eq =>
    if atLeast 1 (gap Γ x y) || atLeast 1 (gap Γ y x) then some false
    else if atLeast 0 (gap Γ x y) && atLeast 0 (gap Γ y x) then some true else none

/-- `x + k ≤ y`, with the ranges it narrows. -/
def close (Γ : Facts) (x y : VarId) (k : Nat) : Facts :=
  .le x y k :: match rngOf Γ x, rngOf Γ y with
    | some (lx, hx), some (ly, hy) => [.rng x lx (min hx (hy - k)), .rng y (max ly (lx + k)) hy]
    | _, _ => []

/-- What the outcome `t` of `op x y` says. -/
def learn (Γ : Facts) (op : Cmp) (x y : VarId) (t : Bool) : Facts :=
  match op, t with
  | .lt, true => close Γ x y 1
  | .lt, false => close Γ y x 0
  | .le, true => close Γ x y 0
  | .le, false => close Γ y x 1
  | .eq, true => close Γ x y 0 ++ close Γ y x 0
  | .eq, false =>
    if atLeast 0 (apart Γ y x) then close Γ y x 1 else if atLeast 0 (apart Γ x y) then close Γ x y 1 else []

/-- Facts of the branch taken when `b` equals the literal `l`; `all` is the whole context. -/
def refine (all : Facts) (b : VarId) (l : Lit) : Facts → Facts
  | [] => []
  | .cmp c op x y :: Γ =>
    if c = b then
      match l with
      | .word s w => learn all op x y (decide ((s.clamp w).toNat ≠ 0)) ++ refine all b l Γ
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

def Fact.rename (ρ : VarId → VarId) : Fact → Fact
  | .nat x => .nat (ρ x)
  | .rng x lo hi => .rng (ρ x) lo hi
  | .le x y k => .le (ρ x) (ρ y) k
  | .cmp b op x y => .cmp (ρ b) op (ρ x) (ρ y)

/-- The certificate facts that `Γ` does not give, after renaming parameters to arguments. -/
def missing (Γ C : Facts) (ρ : VarId → VarId) : Facts := C.filter fun f => !entails1 Γ (f.rename ρ)

end LeanNative.Analysis.RangeFacts
