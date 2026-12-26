import LeanNative.Roadmap.Loop.Lang

/-!
# Loops with many rounds at a time

`widen` maps a program without vectors to one that runs its innermost loops over 64-bit words with vectors of eight
lanes, one or more vectors for each variable: lane `l` of copy `c` is round `x + 8 * c + l`. A loop is taken if its step
is 1, its body is a straight line of assignments and loads `src[x]`, and each variable of the body is either set before
it is read or only added to. At least one round at the end stays as it is, so every variable gets its last value there.
`WidenProof.lean` proves that the meaning is kept, for any choice of `Plan`.
-/

namespace X86Lower.Wide

open LeanNative.Loop LeanNative.Backend.TargetIR

abbrev V8 := VExp 8 .i64

def lit (n : Nat) : Exp .i64 := .lit (w := .i64) (BitVec.ofNat 64 n)

/-- A word with one value during the loop. -/
inductive Leaf
  | lit (v : BitVec 64)
  | var (i : Nat)
  deriving DecidableEq

def Leaf.exp : Leaf → Exp .i64
  | .lit v => .lit (w := .i64) v
  | .var i => .var i

/-- What the search chooses for a loop. -/
structure Plan where
  /-- There are `2 ^ log` copies of the body. -/
  log : Nat
  /-- Variables that the body only adds to. -/
  sums : List Nat
  /-- Words that get a vector register before the loop. -/
  pool : List Leaf
  /-- Copy `c` of variable `y` is vector variable `y + c * base`. After all copies there is one for each word of
  `pool`, then one for 0, 1, .., 7. -/
  base : Nat

variable (p : Plan) (W : List Nat) (x : Nat)

abbrev Plan.copies : Nat := 2 ^ p.log
def Plan.at (c y : Nat) : Nat := y + c * p.base
def Plan.words : Nat := p.copies * p.base
def Plan.iota : Nat := p.words + p.pool.length

/-- The word variables of width i64 that a straight line of code sets. -/
def sets : Stmt → List Nat
  | .seq a b => sets a ++ sets b
  | .set .i64 y _ | .load .i64 y _ _ => [y]
  | _ => []

def leaf (l : Leaf) : V8 := if l ∈ p.pool then .var (p.words + p.pool.idxOf l) else .splat l.exp

def lanewise : BinOp → Option VBin
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .and_ => some .and_ | .or_ => some .or_ | .xor => some .xor
  | _ => none

def shifts : BinOp → Option VBin
  | .shl => some .shl | .lshr => some .lshr | .ashr => some .ashr
  | _ => none

/-- Can `e` be computed lane by lane? `W`: the variables that change in a round. `D`: those of them that are set. -/
def okE (D : List Nat) : {w : IntWidth} → Exp w → Bool
  | .i64, .lit _ => true
  | .i64, .var y => decide (y ∈ D ∨ y ∉ W)
  | .i64, .bin op a b =>
    okE D a && match shifts op, b with
      | some _, .lit _ => true
      | _, b => (lanewise op).isSome && okE D b
  | .i64, .sel (.cmp (w := .i64) _ a b) t e => okE D a && okE D b && okE D t && okE D e
  | _, _ => false

/-- `e` in the lanes of copy `c`. -/
def exp (c : Nat) : {w : IntWidth} → Exp w → V8
  | .i64, .lit v => leaf p (.lit v)
  | .i64, .var y => if y ∈ W then .var (p.at c y) else leaf p (.var y)
  | .i64, .bin op a b =>
    match shifts op, b with
    | some op, .lit v => .bin op (exp c a) (.splat (.lit (w := .i64) v))
    | _, b => .bin ((lanewise op).getD .add) (exp c a) (exp c b)
  | .i64, .sel (.cmp (w := .i64) op a b) t e => .sel op (exp c a) (exp c b) (exp c t) (exp c e)
  | _, _ => .splat (lit 0)

def block : List Stmt → Stmt
  | [] => .skip
  | s :: ss => .seq s (block ss)

/-- One statement for each copy. -/
def each (f : Nat → Stmt) : Stmt := block ((List.range p.copies).map f)

/-- The variables set after `s`, if `D` are set before it and it can be computed lane by lane. -/
def okS : Stmt → List Nat → Option (List Nat)
  | .skip, D => some D
  | .seq a b, D => (okS a D).bind (okS b)
  | .set .i64 y e, D =>
    if y ∈ p.sums then
      match e with
      | .bin .add (.var z) e => if z = y ∧ okE W D e then some D else none
      | _ => none
    else if okE W D e then some (y :: D) else none
  | .load .i64 y _ (.bin .shl (.var z) (.lit c)), D =>
    if y ∉ p.sums ∧ z = x ∧ c.toNat = 3 then some (y :: D) else none
  | _, _ => none

/-- `s` in all lanes. -/
def wide : Stmt → Stmt
  | .seq a b => .seq (wide a) (wide b)
  | .set .i64 y e =>
    if y ∈ p.sums then
      match e with
      | .bin .add _ e => each p fun c => .vset 8 .i64 (p.at c y) (.bin .add (.var (p.at c y)) (exp p W c e))
      | _ => .skip
    else each p fun c => .vset 8 .i64 (p.at c y) (exp p W c e)
  | .load .i64 y src _ => each p fun c =>
    .vload 8 .i64 (p.at c y) src (.bin .shl (.bin .add (.var x) (lit (8 * c))) (lit 3))
  | _ => .skip

/-- The lanes from lane `n` on, first of `a`, then of `b`. -/
def window (n : Nat) (a b : V8) : V8 := .shuffle ((List.range 8).map (· + n)) a b

/-- 0, 1, .., 7. -/
def count : V8 := (List.range 8).foldl (fun v i => window 1 v (.splat (lit i))) (.splat (lit 0))

/-- The words `ls` in the vector variables from `n` on. -/
def fill : Nat → List Leaf → Stmt
  | _, [] => .skip
  | n, l :: ls => .seq (.vset 8 .i64 n (.splat l.exp)) (fill (n + 1) ls)

/-- Before the loop. -/
def pre : Stmt :=
  .seq (fill p.words p.pool) (.seq (.vset 8 .i64 p.iota count)
    (block (p.sums.map fun a => each p fun c => .vset 8 .i64 (p.at c a) (.splat (lit 0)))))

/-- The numbers of the rounds. -/
def counters : Stmt :=
  each p fun c => .vset 8 .i64 (p.at c x) (.bin .add (.splat (.bin .add (.var x) (lit (8 * c)))) (.var p.iota))

/-- Add all lanes of variable `a` to word `a`. -/
def total (a : Nat) : Stmt :=
  let turn (n : Nat) : Stmt := .vset 8 .i64 a (.bin .add (.var a) (window n (.var a) (.var a)))
  .seq (block ((List.range (p.copies - 1)).map fun c => .vset 8 .i64 a (.bin .add (.var a) (.var (p.at (c + 1) a)))))
    (.seq (turn 4) (.seq (turn 2) (.seq (turn 1) (.lane 8 .i64 a (.bin .add (.var a) (.splat (.var a))) 0))))

/-- The word variables of an expression. -/
def reads : {w : IntWidth} → Exp w → List Nat
  | _, .lit _ => []
  | _, .var i => [i]
  | _, .bin _ a b | _, .cmp _ a b => reads a ++ reads b
  | _, .sel c a b => reads c ++ (reads a ++ reads b)
  | _, .conv _ _ a | _, .popcount a => reads a

/-- Where the last rounds begin: at least one is left. -/
def middle (lo hi : Exp .i64) : Exp .i64 :=
  let last := .bin .sub hi (lit 1)
  .bin .sub last (.bin .and_ (.bin .sub last lo) (lit (2 ^ (3 + p.log) - 1)))

/-- There are many rounds, and `8 * hi` does not wrap. -/
def long (lo hi : Exp .i64) : Exp .i1 :=
  .bin .and_ (.cmp .ult lo hi)
    (.bin .and_ (.cmp .ult hi (lit (2 ^ 60))) (.cmp .ult (lit (2 ^ (3 + p.log))) (.bin .sub hi lo)))

/-- Is `for x = lo; x < hi; x += 1` with body `s` a loop for the plan? -/
def fits (lo hi : Exp .i64) (s : Stmt) : Bool :=
  let W := sets s
  match okS p (x :: W) x s [x] with
  | some D => decide (x ∉ W ∧ x < p.base ∧ p.sums.Nodup ∧ p.log ≤ 3 ∧ (∀ a ∈ p.sums, a ∈ W) ∧
      (∀ y ∈ W, y < p.base ∧ (y ∈ p.sums ∨ y ∈ D)) ∧ (∀ y ∈ reads lo ++ reads hi, y ∉ W))
  | none => false

def fast (lo hi : Exp .i64) (s : Stmt) : Stmt :=
  .ite (long p lo hi)
    (.seq (pre p) (.seq (.for_ x lo (middle p lo hi) (lit (2 ^ (3 + p.log))) (.seq (counters p x) (wide p (x :: sets s) x s)))
      (.seq (block (p.sums.map (total p))) (.for_ x (middle p lo hi) hi (lit 1) s))))
    (.for_ x lo hi (lit 1) s)

/-! ## The search -/

/-- `y` is set only by `y := y + e`. -/
def onlyAdds (y : Nat) : Stmt → Bool
  | .seq a b => onlyAdds y a && onlyAdds y b
  | .set .i64 z (.bin .add (.var u) _) => z != y || u == y
  | .set .i64 z _ | .load .i64 z _ _ => z != y
  | _ => true

def leavesE : {w : IntWidth} → Exp w → List Leaf
  | .i64, .lit v => [.lit v]
  | .i64, .var y => if y ∈ W then [] else [.var y]
  | _, .bin op a b => leavesE a ++ if (shifts op).isSome then [] else leavesE b
  | _, .cmp _ a b => leavesE a ++ leavesE b
  | _, .sel c a b => leavesE c ++ (leavesE a ++ leavesE b)
  | _, _ => []

def leaves : Stmt → List Leaf
  | .seq a b => leaves a ++ leaves b
  | .set _ _ e => leavesE W e
  | _ => []

/-- `2 ^ log` copies, and at most `limit` words in registers. -/
def plan (log limit : Nat) (s : Stmt) : Plan where
  log := log
  sums := (sets s).eraseDups.filter fun y => onlyAdds y s
  pool := ((leaves (x :: sets s) s).eraseDups.filter (· ≠ .lit 0)).take limit
  base := (x :: sets s).foldl max 0 + 1

/-- All loops of a statement. -/
def stmt (log limit : Nat) : Stmt → Stmt
  | .seq a b => .seq (stmt log limit a) (stmt log limit b)
  | .ite c a b => .ite c (stmt log limit a) (stmt log limit b)
  | .while_ f c s => .while_ f c (stmt log limit s)
  | .for_ x lo hi (.lit d) s =>
    let p := plan x log limit s
    if d.toNat = 1 ∧ fits p x lo hi s then fast p x lo hi s else .for_ x lo hi (.lit (w := .i64) d) (stmt log limit s)
  | .for_ x lo hi d s => .for_ x lo hi d (stmt log limit s)
  | .alloc b n s => .alloc b n (stmt log limit s)
  | s => s

/-- Has the statement no vectors? -/
def scalar : Stmt → Bool
  | .seq a b | .ite _ a b => scalar a && scalar b
  | .for_ _ _ _ _ s | .while_ _ _ s | .alloc _ _ s => scalar s
  | .vset .. | .vload .. | .vstore .. | .lane .. => false
  | _ => true

end X86Lower.Wide

namespace X86Lower

open LeanNative.Loop

/-- `k` with many rounds at a time where that is possible: vectors of eight words, `2 ^ log` for each variable, and at
most `limit` constant words in registers. -/
def widen (log limit : Nat) (k : K) : K :=
  if Wide.scalar k.body then { k with body := Wide.stmt log limit k.body } else k

end X86Lower
