import LeanNative.Roadmap.Loop.Mach.Assign

/-!
# Fewer instructions, before registers are assigned

`optimize` rewrites the code of any program. Every value gets a name of its own, `VR.new n`, that is written at one
place. So an equal value need not be computed again, and a move is only a new entry in a table. A register that a
loop or a branch changes gets a name for its value at the head of the loop or after the branch, with copies there;
the register assignment gives most copies one place.

Before a loop, `scan` computes the values that do not change in it. Then `wanted` looks at a first result for the
loop and adds constants, and sums of a base and a constant. They may choose any values: a value that is computed too
early is only a value that is not needed.

No condition is needed for the proof, except that the code has no name `VR.new` before (`Code.old`). `W` is the width of
the vectors.
-/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

variable {W : Nat}

/-! ## The table -/

/-- What is known at a point of the code. Registers without an entry have their first value. -/
structure Env (W : Nat) where
  /-- The CPU has `sha`, `count`, `test` and `nz`. -/
  more : Bool := true
  /-- The next free name. -/
  n : Nat := 0
  /-- Where the value of a register of the source is now. -/
  x : List (VR × VOpd) := []
  v : List (VR × VR) := []
  /-- The values of new names. No loads: memory changes. -/
  fx : List (VR × Rhs VR) := []
  fv : List (VR × VRhs VR) := []

def Env.reg (e : Env W) (r : VR) : VOpd := (e.x.lookup r).getD (.reg r)
def Env.vec (e : Env W) (r : VR) : VR := (e.v.lookup r).getD r

def Env.opd (e : Env W) : VOpd → VOpd
  | .reg r => e.reg r
  | .imm v => .imm v

def Env.cond (e : Env W) (c : Cond VR) : Cond VR := ⟨c.op, e.opd c.a, e.opd c.b⟩

/-- `r` on the values of now. A load is not changed. -/
def Env.rhs (e : Env W) : Rhs VR → Rhs VR
  | .opd a => .opd (e.opd a)
  | .bin op a b => .bin op (e.opd a) (e.opd b)
  | .ext s w a => .ext s w (e.opd a)
  | .cset c => .cset (e.cond c)
  | .csel c a b => .csel (e.cond c) (e.opd a) (e.opd b)
  | .pop a => .pop (e.opd a)
  | .lane k i a => .lane k i (e.vec a)
  | .sha n a b => .sha n (e.opd a) (e.opd b)
  | .count k c => .count k (e.vec c)
  | .load w b o => .load w b o

def Env.vrhs (e : Env W) : VRhs VR → VRhs VR
  | .mov a => .mov (e.vec a)
  | .splat k a => .splat k (e.opd a)
  | .bin k op a b => .bin k op (e.vec a) (e.vec b)
  | .cmp k op a b => .cmp k op (e.vec a) (e.vec b)
  | .blend c a b => .blend (e.vec c) (e.vec a) (e.vec b)
  | .sel k op x y a b => .sel k op (e.vec x) (e.vec y) (e.vec a) (e.vec b)
  | .ext n a b => .ext n (e.vec a) (e.vec b)
  | .compress k c a => .compress k (e.vec c) (e.vec a)
  | .shift k op a c => .shift k op (e.vec a) c
  | .zip k hi a b => .zip k hi (e.vec a) (e.vec b)
  | .test k op a b => .test k op (e.vec a) (e.vec b)
  | .nz k a => .nz k (e.vec a)
  | .load b o => .load b o

/-! ## Names for values -/

/-- A place with the value `r`: the operand itself, a name that has it, or a new name. -/
def numX (e : Env W) (r : Rhs VR) : List VInstr × VOpd × Env W :=
  match r with
  | .opd a => ([], a, e)
  | r =>
    match e.fx.find? (·.2 == r) with
    | some p => ([], .reg p.1, e)
    | none => ([.set (.new e.n) r], .reg (.new e.n), { e with n := e.n + 1, fx := (.new e.n, r) :: e.fx })

def numV (e : Env W) (r : VRhs VR) : List VInstr × VR × Env W :=
  match r with
  | .mov a => ([], a, e)
  | r =>
    match e.fv.find? (·.2 == r) with
    | some p => ([], p.1, e)
    | none => ([.vset (.new e.n) r], .new e.n, { e with n := e.n + 1, fv := (.new e.n, r) :: e.fv })

/-- The constant `v` in a register. -/
def numK (e : Env W) (v : BitVec 64) : List VInstr × Env W :=
  if e.fx.any (·.2 == .opd (.imm v)) then ([], e)
  else ([.set (.new e.n) (.opd (.imm v))], { e with n := e.n + 1, fx := (.new e.n, .opd (.imm v)) :: e.fx })

/-! ## Simpler forms -/

/-- `k` with `v = 2 ^ k`. -/
def pow2 (v : BitVec 64) : Option Nat := if v = BitVec.ofNat 64 (2 ^ v.toNat.log2) ∧ v ≠ 0 then some v.toNat.log2 else none

/-- Constants are computed; a power of two is multiplied or divided by a shift. -/
def simpBin (op : BinOp) (a b : VOpd) : Rhs VR :=
  match op, a, b with
  | op, .imm a, .imm b => .opd (.imm (op.eval a b))
  | .add, .imm a, b => .bin .add b (.imm a)
  | .mul, .imm a, b => (pow2 a).elim (.bin .mul b (.imm a)) fun k => .bin .shl b (.imm (.ofNat 64 k))
  | .mul, a, .imm b => (pow2 b).elim (.bin .mul a (.imm b)) fun k => .bin .shl a (.imm (.ofNat 64 k))
  | .udiv, a, .imm b => (pow2 b).elim (.bin .udiv a (.imm b)) fun k => .bin .lshr a (.imm (.ofNat 64 k))
  | op, a, b => .bin op a b

/-- `b` as `c * 2 ^ n`, for an `n` that the addition can take in. -/
def Env.scaled (e : Env W) : VOpd → Option (Nat × VOpd)
  | .reg b =>
    match e.fx.lookup b with
    | some (.bin .shl c (.imm n)) => if e.more = true ∧ 0 < n.toNat ∧ n.toNat ≤ 4 then some (n.toNat, c) else none
    | _ => none
  | .imm _ => none

/-- Lane `i` of `a` as a sum of lanes, from the additions and rotations that made `a`. -/
def Env.addends (e : Env W) (k : Nat) : Nat → VR → Nat → List (VR × Nat)
  | 0, a, i => [(a, i)]
  | f + 1, a, i =>
    match e.fv.lookup a with
    | some (.bin k' .add p q) => if k' = k then e.addends k f p i ++ e.addends k f q i else [(a, i)]
    | some (.ext n p q) =>
      if n % (k / 8) = 0 ∧ n < 16 then
        if i + n / (k / 8) < 128 / k then e.addends k f p (i + n / (k / 8))
        else e.addends k f q (i + n / (k / 8) - 128 / k)
      else [(a, i)]
    | _ => [(a, i)]

def Env.nameV (e : Env W) (r : VRhs VR) : Option VR := (e.fv.find? (·.2 == r)).map (·.1)

/-- A name that has the lanes with `x op y` marked by `test` or `nz` already. `x` may be the mask of a comparison. -/
def Env.markOf (e : Env W) (k : Nat) (op : CmpOp) (x y : VR) : Option VR :=
  match e.nameV (.test k op x y) with
  | some c => some c
  | none =>
    if op = .ne ∧ e.fv.lookup y = some (.splat k (.imm 0)) then
      match e.fv.lookup x with
      | some (.cmp k' op' a b) => if k' = k then e.nameV (.test k op' a b) else e.nameV (.nz k x)
      | _ => e.nameV (.nz k x)
    else none

/-- The vector `c`, if lane `i` of `a` is the number of its lanes that are not 0: the sum of all lanes of a vector of
ones that was packed by `c`, or that has 1 in the lanes marked by `c` and 0 in the others. Only for vectors of 128 bits. -/
def Env.countOf (e : Env W) (k i : Nat) (a : VR) : Option VR :=
  let l := e.addends k 4 a i
  match l with
  | [] => none
  | (z, _) :: _ =>
    if (e.more = true ∧ W = 128) ∧ (k = 32 ∨ k = 64) ∧ i < 128 / k ∧ l.all (·.1 == z) ∧ (l.map (·.2)).isPerm (List.range (128 / k)) then
      match e.fv.lookup z with
      | some (.compress k' c o) => if k' = k ∧ e.fv.lookup o = some (.splat k (.imm 1)) then some c else none
      | some (.blend m o z) =>
        if e.fv.lookup o = some (.splat k (.imm 1)) ∧ e.fv.lookup z = some (.splat k (.imm 0)) then
          match e.fv.lookup m with
          | some (.cmp k' op x y) => if k' = k then e.markOf k op x y else none
          | _ => none
        else none
      | _ => none
    else none

/-- `a + b`. If `a` is itself a sum with a constant, the two constants become one. -/
def Env.sum (e : Env W) : VOpd → VOpd → Rhs VR
  | .reg r, .imm c =>
    match e.fx.lookup r with
    | some (.bin .add a (.imm c')) => .bin .add a (.imm (c' + c))
    | _ => .bin .add (.reg r) (.imm c)
  | a, b => .bin .add a b

def Env.simp (e : Env W) : Rhs VR → Rhs VR
  | .bin op a b =>
    match simpBin op a b with
    | .bin .add a b =>
      match e.scaled b, e.scaled a with
      | some (n, c), _ => .sha n a c
      | none, some (n, c) => .sha n b c
      | none, none => e.sum a b
    | r => r
  | .ext s w (.imm v) => .opd (.imm (extend s w.bits v))
  | .lane k i a => (e.countOf k i a).elim (.lane k i a) (.count k)
  | r => r

/-! ## Constants in registers

`numK` is used before a loop only. In the loop a constant that does not fit into the instruction is then
read from its register. What fits is a matter of speed, not of correctness. -/

/-- The operation can have the constant `b` in the instruction. -/
def inPlace (op : BinOp) : VOpd → Bool
  | .imm v => match op with
    | .add | .sub => decide (v.toNat < 4096)
    | .shl | .lshr | .ashr => true
    | _ => v == 0
  | .reg _ => true

def Env.pool (e : Env W) : VOpd → VOpd
  | .imm v => ((e.fx.find? (·.2 == .opd (.imm v))).map (.reg ·.1)).getD (.imm v)
  | .reg r => .reg r

def Env.poolBin (e : Env W) (op : BinOp) (b : VOpd) : VOpd := if inPlace op b then b else e.pool b

def Env.poolC (e : Env W) (c : Cond VR) : Cond VR := ⟨c.op, e.pool c.a, e.poolBin .sub c.b⟩

def Env.poolR (e : Env W) : Rhs VR → Rhs VR
  | .bin op a b => .bin op (e.pool a) (e.poolBin op b)
  | .cset c => .cset (e.poolC c)
  | .csel c a b => .csel (e.poolC c) (e.pool a) (e.pool b)
  | .sha n a b => .sha n (e.pool a) (e.pool b)
  | r => r

def constO : VOpd → List (BitVec 64)
  | .imm v => if v = 0 then [] else [v]
  | .reg _ => []

def constB (op : BinOp) (b : VOpd) : List (BitVec 64) := if inPlace op b then [] else constO b
def constC (c : Cond VR) : List (BitVec 64) := constO c.a ++ constB .sub c.b

/-- The constants of `r` that need a register. -/
def constR : Rhs VR → List (BitVec 64)
  | .bin op a b => constO a ++ constB op b
  | .cset c => constC c
  | .csel c a b => constC c ++ constO a ++ constO b
  | .sha _ a b => constO a ++ constO b
  | _ => []

/-- The same for an offset. -/
def constF (e : Env W) : Off VR → List (BitVec 64)
  | .opd o => constB .add (e.opd o)
  | .idx .. => []

/-! ## Single instructions -/

def optX (e : Env W) (r : Rhs VR) : List VInstr × VOpd × Env W := numX e (e.poolR (e.simp (e.rhs r)))

/-- A register that is only asked which lanes of `c` are not 0. -/
def maskOf (e : Env W) (k : Nat) (c : VR) : List VInstr × VR × Env W :=
  if e.more then
    match e.fv.lookup c with
    | some (.cmp k' op a b) => numV e (if k' = k then .test k op a b else .nz k c)
    | _ => numV e (.nz k c)
  else ([], c, e)

/-- The low halves of 64-bit products are 32-bit products: `a &&& m` is `x * c` in lanes of 32 bits, if `a` is `x * c` in lanes
of 64 bits, each lane of `m` is `2 ^ 32 - 1` and those of `c` are a constant below `2 ^ 32`. -/
def Env.lowMul (e : Env W) (k : Nat) (a m : VR) : Option (VR × VR) :=
  match e.fv.lookup a, e.fv.lookup m with
  | some (.bin k' .mul x c), some (.splat k'' (.imm l)) =>
    match e.fv.lookup c with
    | some (.splat k3 (.imm v)) =>
      if e.more = true ∧ W = 128 ∧ k = 64 ∧ k' = 64 ∧ k'' = 64 ∧ k3 = 64 ∧ l = 0xffffffff#64 ∧ v.toNat < 2 ^ 32 then
        some (x, c)
      else none
    | _ => none
  | _, _ => none

def optV (e : Env W) (r : VRhs VR) : List VInstr × VR × Env W :=
  match e.vrhs r with
  | .compress k c a =>
    let (is, m, e) := maskOf e k c
    let (js, d, e) := numV e (.compress k m a)
    (is ++ js, d, e)
  | .bin k .and_ a b =>
    match e.lowMul k a b with
    | some (x, c) => numV e (.bin 32 .mul x c)
    | none => numV e (.bin k .and_ a b)
  | r => numV e r

/-- The value of `b` in a register. -/
def base (e : Env W) (b : VR) : List VInstr × VR × Env W :=
  match e.reg b with
  | .reg q => ([], q, e)
  | .imm v => ([.set (.new e.n) (.opd (.imm v))], .new e.n, { e with n := e.n + 1 })

/-- An access to `b + (i + c)` is one to `(b + c) + i`, if a register holds `b + c`. -/
def Env.shift (e : Env W) (b : VR) : Off VR → VR × Off VR
  | .opd (.reg r) =>
    match e.fx.lookup r with
    | some (.bin .add i (.imm c)) =>
      match e.fx.find? (·.2 == .bin .add (.reg b) (.imm c)) with
      | some p => (p.1, .opd i)
      | none => (b, .opd (.reg r))
    | _ => (b, .opd (.reg r))
  | o => (b, o)

def Env.off (e : Env W) : Off VR → Off VR
  | .opd o => .opd (e.pool (e.opd o))
  | .idx i k d =>
    match e.reg i with
    | .reg q => .idx q k d
    | .imm v => .opd (.imm ((v <<< k) + d))

/-- The base and the offset of an access. -/
def access (e : Env W) (b : VR) (o : Off VR) : List VInstr × (VR × Off VR) × Env W :=
  let B := base e b
  (B.1, B.2.2.shift B.2.1 (e.off o), B.2.2)

def optIns (e : Env W) : VInstr → List VInstr × Env W
  | .set d (.load w b o) =>
    let (is, (b, o), e) := access e b o
    (is ++ [.set (.new e.n) (.load w b o)], { e with n := e.n + 1, x := (d, .reg (.new e.n)) :: e.x })
  | .set d r =>
    let (is, a, e) := optX e r
    (is, { e with x := (d, a) :: e.x })
  | .store w b o a =>
    let a := e.pool (e.opd a)
    let (is, (b, o), e) := access e b o
    (is ++ [.store w b o a], e)
  | .vset d (.load b o) =>
    let (is, (b, o), e) := access e b o
    (is ++ [.vset (.new e.n) (.load b o)], { e with n := e.n + 1, v := (d, .new e.n) :: e.v })
  | .vset d r =>
    let (is, a, e) := optV e r
    (is, { e with v := (d, a) :: e.v })
  | .vstore b o a =>
    let a := e.vec a
    let (is, (b, o), e) := access e b o
    (is ++ [.vstore b o a], e)

/-! ## Registers that change -/

def both (a b : List VR) : List VR := a.filter (!b.elem ·) ++ b

/-- The word and the vector registers that `c` sets. -/
def Code.sets : Code VR → List VR × List VR
  | .skip => ([], [])
  | .ins (.set d _) => ([d], [])
  | .ins (.vset d _) => ([], [d])
  | .ins _ => ([], [])
  | .seq a b | .ite _ a b | .loop a _ b => (both a.sets.1 b.sets.1, both a.sets.2 b.sets.2)

/-- Copy `as` to the names from `n` on. -/
def copyX : Nat → List VOpd → List VInstr
  | _, [] => []
  | n, a :: as => .set (.new n) (.opd a) :: copyX (n + 1) as

def copyV : Nat → List VR → List VInstr
  | _, [] => []
  | n, a :: as => .vset (.new n) (.mov a) :: copyV (n + 1) as

/-- The names from `n` on, for the registers `rs`. -/
def names : Nat → List VR → List (VR × VR)
  | _, [] => []
  | n, r :: rs => (r, .new n) :: names (n + 1) rs

/-- Give the registers `xs` and `vs` the names from `n` on. -/
def Env.rename (e : Env W) (n : Nat) (xs vs : List VR) : Env W :=
  { e with
    n := n + xs.length + vs.length
    x := (names n xs).map (fun p => (p.1, .reg p.2)) ++ e.x
    v := names (n + xs.length) vs ++ e.v }

/-- Copy the values that `xs` and `vs` have in `e` to these names. -/
def Env.copy (e : Env W) (n : Nat) (xs vs : List VR) : List VInstr :=
  copyX n (xs.map e.reg) ++ copyV (n + xs.length) (vs.map e.vec)

/-! ## Values that a loop does not change -/

def constants (e : Env W) : List (BitVec 64) → List VInstr × Env W
  | [] => ([], e)
  | v :: vs =>
    let (is, e) := numK e v
    let (js, e) := constants e vs
    (is ++ js, e)

/-- No register of `xs` or `vs` is used. -/
def apart (xs vs : List VR) (l : Live VR) : Bool := l.all fun r => !(if r.1 then vs else xs).elem r.2

def Env.forget (e : Env W) (s : List VR × List VR) : Env W :=
  { e with x := s.1.map (fun r => (r, .reg r)) ++ e.x, v := s.2.map (fun r => (r, r)) ++ e.v }

/-- Definitions for the values of `c` that do not depend on `xs` and `vs`, and for its constants. -/
def scan (xs vs : List VR) : Code VR → Env W → List VInstr × Env W
  | .skip, e => ([], e)
  | .ins (.set d (.load _ _ o)), e =>
    let (is, e) := constants e (constF e o)
    (is, e.forget ([d], []))
  | .ins (.set d r), e =>
    let r := e.rhs r
    let (is, e) := constants e (constR (e.simp r))
    if apart xs vs r.uses then
      let (js, a, e) := numX e (e.poolR (e.simp r))
      (is ++ js, { e with x := (d, a) :: e.x })
    else (is, e.forget ([d], []))
  | .ins (.store _ _ o a), e => constants e (constF e o ++ constO (e.opd a))
  | .ins (.vset d (.load _ o)), e =>
    let (is, e) := constants e (constF e o)
    (is, e.forget ([], [d]))
  | .ins (.vset d r), e =>
    if apart xs vs (e.vrhs r).uses then
      let (is, a, e) := optV e r
      (is, { e with v := (d, a) :: e.v })
    else ([], e.forget ([], [d]))
  | .ins (.vstore _ o _), e => constants e (constF e o)
  | .seq a b, e =>
    let (is, e) := scan xs vs a e
    let (js, e) := scan xs vs b e
    (is ++ js, e)
  | .ite c a b, e =>
    let (hs, e) := constants e (constC (e.cond c))
    let (is, e) := scan xs vs a e
    let e := e.forget a.sets
    let (js, e) := scan xs vs b e
    (hs ++ (is ++ js), e.forget b.sets)
  | .loop a c b, e =>
    let e := (e.forget a.sets).forget b.sets
    let (is, e) := scan xs vs a e
    let (hs, e) := constants e (constC (e.cond c))
    let (js, e) := scan xs vs b e
    (is ++ (hs ++ js), (e.forget a.sets).forget b.sets)

def VR.below (n : Nat) : VR → Bool
  | .new i => decide (i < n)
  | _ => true

/-- `b + c`, if the offset `o` is a sum with the constant `c` in the table `t` and `b` does not change. -/
def wantedAt (t e : Env W) (b : VR) : Off VR → List VInstr × Env W
  | .opd (.reg r) =>
    match t.fx.lookup r with
    | some (.bin .add _ (.imm c)) =>
      if b.below e.n && !r.below e.n then
        let (is, _, e) := numX e (.bin .add (.reg b) (.imm c))
        (is, e)
      else ([], e)
    | _ => ([], e)
  | _ => ([], e)

/-- Definitions that save instructions in the code that `opt` made with the table `t`. -/
def wanted (t : Env W) : Code VR → Env W → List VInstr × Env W
  | .skip, e => ([], e)
  | .ins (.set _ (.load _ b o)), e | .ins (.store _ b o _), e | .ins (.vset _ (.load b o)), e | .ins (.vstore b o _), e =>
    wantedAt t e b o
  | .ins (.set _ r), e => constants e (constR r)
  | .ins (.vset _ _), e => ([], e)
  | .seq a b, e | .ite _ a b, e | .loop a _ b, e =>
    let (is, e) := wanted t a e
    let (js, e) := wanted t b e
    (is ++ js, e)

/-! ## Code -/

def opt (early : Bool) : Code VR → Env W → Code VR × Env W
  | .skip, e => (.skip, e)
  | .ins i, e =>
    let (is, e) := optIns e i
    (block is, e)
  | .seq a b, e =>
    let (a, e) := opt early a e
    let (b, e) := opt early b e
    (.seq a b, e)
  | .ite c a b, e =>
    let (xs, vs) := (Code.ite c a b).sets
    let (a, ea) := opt early a e
    let (b, eb) := opt early b { e with n := ea.n }
    (.ite (e.poolC (e.cond c)) (.seq a (block (ea.copy eb.n xs vs))) (.seq b (block (eb.copy eb.n xs vs))),
      e.rename eb.n xs vs)
  | .loop a c b, e =>
    let (xs, vs) := (Code.loop a c b).sets
    let (is, h) :=
      if early then
        let (is, h) := scan xs vs (.loop a c b) e
        -- a first result, to see what it lacks
        let (a, t) := opt false a (({ h with x := e.x, v := e.v } : Env W).rename h.n xs vs)
        let (b, t) := opt false b t
        let (js, h) := wanted t (.seq a b) h
        (is ++ js, h)
      else ([], e)
    -- the table of `scan` is only good for its facts
    let e := { h with x := e.x, v := e.v }
    let (a, ea) := opt early a (e.rename e.n xs vs)
    let (b, eb) := opt early b ea
    let m := eb.n + xs.length + vs.length
    (.seq (block (is ++ e.copy e.n xs vs))
      (.loop a (ea.poolC (ea.cond c))
        (.seq b (.seq (block (eb.copy eb.n xs vs)) (block ((eb.rename eb.n xs vs).copy e.n xs vs))))),
      { ea with n := m })

/-! ## All together -/

def VR.old : VR → Bool
  | .new _ => false
  | _ => true

def Live.old (l : Live VR) : Bool := l.all (·.2.old)

def Code.old : Code VR → Bool
  | .skip => true
  | .ins (.set d r) => d.old && Live.old r.uses
  | .ins (.vset d r) => d.old && Live.old r.uses
  | .ins (.store _ b o a) => b.old && Live.old (o.uses ++ a.uses)
  | .ins (.vstore b o a) => b.old && a.old && Live.old o.uses
  | .seq a b => a.old && b.old
  | .ite c a b | .loop a c b => Live.old c.uses && a.old && b.old

/-- Level 0 is `c` itself. Level 1 computes equal values once. Level 2 also computes values before a loop. `more`: the
CPU has `sha`, `count`, `test` and `nz`. -/
def optimize (W : Nat) (more : Bool) (level : Nat) (c : Code VR) : Code VR :=
  if level ≠ 0 ∧ c.old then
    let (c, e) := opt (level != 1) c ({ more } : Env W)
    .seq c (.ins (.set .res (.opd (e.reg .res))))
  else c

end LeanNative.Loop.Mach
