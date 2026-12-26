import LeanNative.Transform.Replace.Kernel

/-! # Reductions over the numbers below a word

`U` is the syntax of one turn of a loop over `i < n.toNat` with a `UInt64` accumulator, as the source writes it.
`U.split o` finds the term of the reduction: if it gives `e`, then the turn joins `e` to the accumulator with the
operation `o`, on every path, and `e` does not depend on the accumulator. This is all that the threads need, `e` may be
any function of `i` and `n`.
The theorems are in `Proofs/Par/Sum`. -/

namespace ThreadRules
open LeanNative.Replace (Exp Op Cmp)

/-- How the turns of a loop over numbers are joined. All are associative with 0 on the right as unit, so a chunk may
    start from 0. -/
inductive Red where | add | or | xor | max
  deriving DecidableEq, Repr

def Red.eval : Red → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .max, a, b => if a < b then b else a

def Red.exp : Red → Exp → Exp → Exp
  | .add, a, b => .bin .add a b
  | .or, a, b => .bin .or a b
  | .xor, a, b => .bin .xor a b
  | .max, a, b => .ite .lt a b b a

/-- The conditions of `if`. `beq` and `bne` are the tests with a `Bool` result, `eq` and `ne` the propositions. -/
inductive Cnd where | eq | ne | beq | bne | lt | le
  deriving DecidableEq, Repr

def Cnd.eval : Cnd → UInt64 → UInt64 → Bool
  | .eq, a, b | .beq, a, b => a == b
  | .ne, a, b | .bne, a, b => !(a == b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

deriving instance DecidableEq for LeanNative.Replace.Op

/-- `n`: the parameter; `shl`, `shr`: by a literal. -/
inductive U where
  | acc
  | idx
  | n
  | lit (k : Nat)
  | bin (op : Op) (a b : U)
  | shl (a : U) (k : Nat)
  | shr (a : U) (k : Nat)
  | ite (c : Cnd) (a b t e : U)
  deriving DecidableEq

/-- Meaning, given the parameter, the index and the accumulator. -/
def U.val (n i acc : UInt64) : U → UInt64
  | .acc => acc
  | .idx => i
  | .n => n
  | .lit k => UInt64.ofNat k
  | .bin op a b => op.eval (a.val n i acc) (b.val n i acc)
  | .shl a k => a.val n i acc <<< UInt64.ofNat k
  | .shr a k => a.val n i acc >>> UInt64.ofNat k
  | .ite c a b t e => if c.eval (a.val n i acc) (b.val n i acc) then t.val n i acc else e.val n i acc

/-- The value as a word expression of the loop language. -/
def U.exp : U → Exp
  | .acc => .acc
  | .idx => .idx
  | .n => .param 0
  | .lit k => .lit k
  | .bin op a b => .bin op a.exp b.exp
  | .shl a k => .bin .mul a.exp (.lit (2 ^ (k % 64)))
  | .shr a k => .bin .div a.exp (.lit (2 ^ (k % 64)))
  | .ite c a b t e => match c with
    | .eq | .beq => .ite .eq a.exp b.exp t.exp e.exp
    | .ne | .bne => .ite .eq a.exp b.exp e.exp t.exp
    | .lt => .ite .lt a.exp b.exp t.exp e.exp
    | .le => .ite .le a.exp b.exp t.exp e.exp

/-- The accumulator does not occur. -/
def U.free : U → Bool
  | .acc => false
  | .idx | .n | .lit _ => true
  | .bin _ a b => a.free && b.free
  | .shl a _ | .shr a _ => a.free
  | .ite _ a b t e => a.free && b.free && t.free && e.free

/-- The operation of the loop language that joins, where there is one. -/
def Red.op? : Red → Option Op
  | .add => some .add
  | .or => some .or
  | .xor => some .xor
  | .max => none

/-- `a` joined with `b`, without a 0 that `split` made. -/
def U.join (o : Red) : U → U → U
  | .lit 0, b => b
  | a, b => match o with
    | .add => .bin .add a b
    | .or => .bin .or a b
    | .xor => .bin .xor a b
    | .max => .ite .lt a b b a

/-- The accumulator is on one side of the operation; `a'` and `b'` are the terms of the sides. -/
def U.side (o : Red) (a b : U) (a' b' : Option U) : Option U :=
  if b.free then a'.map (·.join o b) else if a.free then b'.map (·.join o a) else none

/-- `some e`: the value is `acc` joined with `e`. The larger of two is written as `if a < b then b else a`, also with `≤`. -/
def U.split (o : Red) : U → Option U
  | .acc => some (.lit 0)
  | .bin op a b =>
    if o.op? = some op then U.side o a b (a.split o) (b.split o)
    else if o = .add ∧ op = .sub ∧ b.free = true then (a.split o).map (.bin .sub · b) else none
  | .ite c a b t e =>
    if a.free && b.free then do return .ite c a b (← t.split o) (← e.split o)
    else if o = .max ∧ (c = .lt ∨ c = .le) ∧ t = b ∧ e = a then U.side o a b (a.split o) (b.split o) else none
  | _ => none

/-- One turn of a `for` loop: `if`s whose branches go on with a new accumulator. -/
inductive Turn where
  | yield (u : U)
  | ite (c : Cnd) (a b : U) (t e : Turn)

def Turn.u : Turn → U
  | .yield u => u
  | .ite c a b t e => .ite c a b t.u e.u

/-- The loops of the library that are read. -/
inductive Loop where
  /-- `n.toNat.fold (fun i _ acc => u) 0` -/
  | fold (u : U)
  /-- `(List.range n.toNat).foldl (fun acc i => u) 0` -/
  | range (u : U)
  /-- `for i in [0:n.toNat] do` with one variable that starts at 0 and is the result -/
  | forIn (t : Turn)

def Loop.turn : Loop → U
  | .fold u | .range u => u
  | .forIn t => t.u

/-- The operation and the term of the reduction, a word expression without the accumulator. -/
def Loop.term? (l : Loop) : Option (Red × Exp) :=
  [.add, .or, .xor, .max].findSome? fun o => (l.turn.split o).map fun u => (o, u.exp)

end ThreadRules
