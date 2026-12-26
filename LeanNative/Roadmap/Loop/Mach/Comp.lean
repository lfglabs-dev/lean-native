import LeanNative.Roadmap.Loop.Mach.Code

/-!
# From `K` to structured code over virtual registers

A word of width `w ≤ 64` is kept zero-extended in a register. Registers have structured names, so no
fresh numbers are drawn: the body of a `for_` lives one level deeper and gives its counter variable a
name of that level. Shadowing, and the old value after the loop, then need no code.

A vector fills its register: `n` lanes of `W / n` bits. A mask, of width `i1`, has all ones or 0 in a lane.
-/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

inductive VR where
  /-- Word variable `i` of width `w`, bound at level `l`. -/
  | var (l : Nat) (w : IntWidth) (i : Nat)
  /-- Counter, bound and step of the loop at level `l`. -/
  | ctl (l k : Nat)
  | tmp (n : Nat)
  /-- The pointer of input `j`, and that of the output buffer. -/
  | inp (j : Nat)
  | out
  /-- Argument register `p` of the calling convention, and the result register. -/
  | arg (p : Nat)
  | res
  /-- Vector variable `i` with `n` lanes of width `w`, and a vector for a short time. -/
  | vec (n : Nat) (w : IntWidth) (i : Nat)
  | vtmp (n : Nat)
  deriving Repr, DecidableEq

abbrev VOpd := Opd VR
abbrev VInstr := Instr VR

/-- The level at which each `i64` variable is bound; only those can be loop counters. -/
abbrev Lv := Nat → Nat

def Lv.bind (lv : Lv) (x l : Nat) : Lv := fun i => if i = x then l else lv i

def nm (lv : Lv) (w : IntWidth) (i : Nat) : VR := .var (if w = .i64 then lv i else 0) w i

def fits (w : IntWidth) : Bool := decide (w.bits ≤ 64)

/-! ## Expressions -/

/-- The value of an expression: an operand, or a comparison not yet turned into a word. -/
inductive Val where
  | opd (o : VOpd)
  | cond (c : Cond VR)

def Val.rhs : Val → Rhs VR
  | .opd o => .opd o
  | .cond c => .cset c

/-- As an operand; a comparison goes to `tmp n`. -/
def Val.toOpd (n : Nat) : Val → List VInstr × VOpd
  | .opd o => ([], o)
  | .cond c => ([.set (.tmp n) (.cset c)], .reg (.tmp n))

def Val.toCond : Val → Cond VR
  | .opd o => ⟨.ne, o, .imm 0⟩
  | .cond c => c

/-- Cut register `r` to the width `w`. -/
def norm (w : IntWidth) (r : VR) : List VInstr :=
  if w = .i64 then [] else [.set r (.ext false w (.reg r))]

/-- A shift amount modulo the width, in `tmp n` if it needs code. -/
def amount (w : IntWidth) (n : Nat) : VOpd → List VInstr × VOpd
  | .imm v => ([], .imm (BitVec.ofNat 64 (v.toNat % w.bits)))
  | .reg r =>
    if w = .i64 then ([], .reg r)
    else ([.set (.tmp n) (.bin .and_ (.reg r) (.imm (BitVec.ofNat 64 (w.bits - 1))))], .reg (.tmp n))

/-- `a op b` in `tmp n`; `tmp (n + 1)` is free for use. -/
def compBin (op : BinOp) (w : IntWidth) (a b : VOpd) (n : Nat) : List VInstr :=
  let t : VR := .tmp n
  match op with
  | .add | .sub | .mul => .set t (.bin op a b) :: norm w t
  | .and_ | .or_ | .xor | .udiv | .urem => [.set t (.bin op a b)]
  | .shl =>
    let (is, k) := amount w (n + 1) b
    is ++ .set t (.bin op a k) :: norm w t
  | .lshr =>
    let (is, k) := amount w (n + 1) b
    is ++ [.set t (.bin op a k)]
  | .ashr =>
    let (is, k) := amount w (n + 1) b
    if w = .i64 then is ++ [.set t (.bin op a k)]
    else is ++ .set t (.ext true w a) :: .set t (.bin op (.reg t) k) :: norm w t

def signedCmp : CmpOp → Bool
  | .slt | .sle => true
  | _ => false

/-- The operands of a comparison at width `w`; `tmp n` and `tmp (n + 1)` are free for use. -/
def compCmp (op : CmpOp) (w : IntWidth) (a b : VOpd) (n : Nat) : List VInstr × Cond VR :=
  if signedCmp op ∧ w ≠ .i64 then
    ([.set (.tmp n) (.ext true w a), .set (.tmp (n + 1)) (.ext true w b)],
      ⟨op, .reg (.tmp n), .reg (.tmp (n + 1))⟩)
  else ([], ⟨op, a, b⟩)

/-- Code for `e` that changes only `tmp n` and later ones. An operand uses `tmp n` at most, a
comparison also `tmp (n + 1)`. -/
def compExp (lv : Lv) : {w : IntWidth} → Exp w → Nat → List VInstr × Val
  | _, .lit v, _ => ([], .opd (.imm (v.setWidth 64)))
  | w, .var i, _ => ([], .opd (.reg (nm lv w i)))
  | w, .bin op a b, n =>
    let (is, a) := compExp lv a n
    let (is', a) := (is ++ (a.toOpd n).1, (a.toOpd n).2)
    let (js, b) := compExp lv b (n + 1)
    let (js', b) := (js ++ (b.toOpd (n + 1)).1, (b.toOpd (n + 1)).2)
    (is' ++ (js' ++ compBin op w a b n), .opd (.reg (.tmp n)))
  | _, .cmp (w := w) op a b, n =>
    let (is, a) := compExp lv a n
    let (is', a) := (is ++ (a.toOpd n).1, (a.toOpd n).2)
    let (js, b) := compExp lv b (n + 1)
    let (js', b) := (js ++ (b.toOpd (n + 1)).1, (b.toOpd (n + 1)).2)
    let (ks, c) := compCmp op w a b n
    (is' ++ (js' ++ ks), .cond c)
  | _, .sel c a b, n =>
    let (hs, c) := compExp lv c n
    let (is, a) := compExp lv a (n + 2)
    let (is', a) := (is ++ (a.toOpd (n + 2)).1, (a.toOpd (n + 2)).2)
    let (js, b) := compExp lv b (n + 3)
    let (js', b) := (js ++ (b.toOpd (n + 3)).1, (b.toOpd (n + 3)).2)
    (hs ++ (is' ++ (js' ++ [.set (.tmp n) (.csel c.toCond a b)])), .opd (.reg (.tmp n)))
  | _, .conv (w := w) signed w' a, n =>
    let (is, a) := compExp lv a n
    let (is', a) := (is ++ (a.toOpd n).1, (a.toOpd n).2)
    if w'.bits ≤ w.bits then
      if w' = w then (is', .opd a) else (is' ++ [.set (.tmp n) (.ext false w' a)], .opd (.reg (.tmp n)))
    else if signed then
      (is' ++ .set (.tmp n) (.ext true w a) :: norm w' (.tmp n), .opd (.reg (.tmp n)))
    else (is', .opd a)
  | _, .popcount a, n =>
    let (is, a) := compExp lv a n
    let (is', a) := (is ++ (a.toOpd n).1, (a.toOpd n).2)
    (is' ++ [.set (.tmp n) (.pop a)], .opd (.reg (.tmp n)))

/-- `e` as an operand. -/
def compOpd (lv : Lv) {w : IntWidth} (e : Exp w) (n : Nat) : List VInstr × VOpd :=
  let (is, v) := compExp lv e n
  (is ++ (v.toOpd n).1, (v.toOpd n).2)

/-! ## Vectors -/

/-- The first lane of the window of `n` lanes that a shuffle takes from its two operands. -/
def window (n : Nat) (idx : List Nat) : Option Nat :=
  if (List.range n).all fun i => maskAt idx n i == maskAt idx n 0 + i then some (maskAt idx n 0) else none

/-- The same for a rotation of the first operand. -/
def rotation (n : Nat) (idx : List Nat) : Option Nat :=
  if (List.range n).all fun i => maskAt idx n i == (maskAt idx n 0 + i) % n then some (maskAt idx n 0) else none

/-- The half whose lanes a shuffle takes from its two operands in turn: `true` for the high one. -/
def zipOf (n : Nat) (idx : List Nat) : Option Bool :=
  [false, true].find? fun hi => (List.range n).all fun i =>
    maskAt idx n i == i / 2 + (if hi then n / 2 else 0) + if i % 2 = 0 then 0 else n

/-- A shuffle of two operands that is no rotation. -/
def merge (W n : Nat) (idx : List Nat) (x y : VR) : VRhs VR :=
  match window n idx, zipOf n idx with
  | none, some hi => .zip (W / n) hi x y
  | s, _ => .ext (s.getD 0 * (W / n) / 8) x y

/-- Both of `t` and `e` are constants, 1 and 0, as in a comparison that gives a mask. -/
def isMask {n : Nat} {w : IntWidth} (t e : VExp n w) : Bool :=
  match t, e with
  | .splat (.lit a), .splat (.lit b) => w == .i1 && a == 1 && b == 0
  | _, _ => false

/-- The amount, modulo the width, if `op` is a shift by a constant. -/
def shiftBy {n : Nat} {w : IntWidth} (op : VBin) (b : VExp n w) : Option Nat :=
  match op, b with
  | .shl, .splat (.lit v) | .lshr, .splat (.lit v) | .ashr, .splat (.lit v) => some (v.toNat % w.bits)
  | _, _ => none

/-- Where the arms of a `sel` begin. Vectors of more than 128 bits leave the operands of the comparison as they are, so
that an instruction set with masks can compare and choose at once; for 128 bits the numbers are dense. -/
def above (W k : Nat) : Nat := if W = 128 then k + 1 else k + 2

theorem lt_above (W k : Nat) : k < above W k := by unfold above; split <;> omega

/-- Code for `e` and the register with its value. It changes `vtmp k`, later ones and any `tmp`. -/
def compVExp (W : Nat) (lv : Lv) : {n : Nat} → {w : IntWidth} → VExp n w → Nat → List VInstr × VR
  | n, w, .splat e, k =>
    let (is, o) := compOpd lv e 0
    if w = .i1 then
      (is ++ [.set (.tmp 0) (.bin .sub (.imm 0) o), .vset (.vtmp k) (.splat (W / n) (.reg (.tmp 0)))], .vtmp k)
    else (is ++ [.vset (.vtmp k) (.splat (W / n) o)], .vtmp k)
  | n, w, .var i, _ => ([], .vec n w i)
  | n, _, .bin op a b, k =>
    let (is, x) := compVExp W lv a k
    match shiftBy op b with
    | some c => (is ++ [.vset (.vtmp k) (.shift (W / n) op x c)], .vtmp k)
    | none =>
      let (js, y) := compVExp W lv b (k + 1)
      (is ++ (js ++ [.vset (.vtmp k) (.bin (W / n) op x y)]), .vtmp k)
  | n, _, .sel op a b t e, k =>
    let (is, x) := compVExp W lv a k
    let (js, y) := compVExp W lv b (k + 1)
    let c : VInstr := .vset (.vtmp k) (.cmp (W / n) op x y)
    if isMask t e then (is ++ (js ++ [c]), .vtmp k)
    else
      let (hs, u) := compVExp W lv t (above W k)
      let (ks, v) := compVExp W lv e (above W k + 1)
      (is ++ (js ++ c :: (hs ++ (ks ++ [.vset (.vtmp k) (.blend (.vtmp k) u v)]))), .vtmp k)
  | n, _, .shuffle idx a b, k =>
    let (is, x) := compVExp W lv a k
    match rotation n idx with
    | some s => (is ++ [.vset (.vtmp k) (.ext (s * (W / n) / 8) x x)], .vtmp k)
    | none =>
      let (js, y) := compVExp W lv b (k + 1)
      (is ++ (js ++ [.vset (.vtmp k) (merge W n idx x y)]), .vtmp k)
  | n, _, .compress c v, k =>
    let (is, x) := compVExp W lv c k
    let (js, y) := compVExp W lv v (k + 1)
    (is ++ (js ++ [.vset (.vtmp k) (.compress (W / n) x y)]), .vtmp k)

/-! ## Statements -/

def ptr : Src → VR
  | .inp j => .inp j
  | .priv _ => .out

/-- Keep an operand for the time of a loop: a constant as it is, a register as a copy in `r`. -/
def hold (r : VR) : Val → List VInstr × VOpd
  | .opd (.imm v) => ([], .imm v)
  | v => ([.set r v.rhs], .reg r)

/-- `is`, then the value `v` in `r`. If the last instruction of `is` puts the value in the temporary 0, it writes to `r` at once:
no copy. Only for temporaries that nothing reads later. -/
def into (r : VR) (is : List VInstr) (v : Val) : List VInstr :=
  match v, is.getLast? with
  | .opd (.reg (.tmp 0)), some (.set (.tmp 0) e) => is.dropLast ++ [.set r e]
  | _, _ => is ++ [.set r v.rhs]

/-- The same for a vector and `vtmp 0`. Only for 128 bits: the code for longer vectors stays as it was measured. -/
def vinto (W : Nat) (r : VR) (is : List VInstr) (v : VR) : List VInstr :=
  match v, is.getLast? with
  | .vtmp 0, some (.vset (.vtmp 0) e) => if W = 128 then is.dropLast ++ [.vset r e] else is ++ [.vset r (.mov v)]
  | _, _ => is ++ [.vset r (.mov v)]

def compStmt (W : Nat) : Lv → Nat → Stmt → Code VR
  | _, _, .skip => .skip
  | lv, l, .seq a b => .seq (compStmt W lv l a) (compStmt W lv l b)
  | lv, _, .set w x e =>
    let (is, v) := compExp lv e 0
    block (into (nm lv w x) is v)
  | lv, _, .load w x src off =>
    let (is, o) := compOpd lv off 0
    block (is ++ [.set (nm lv w x) (.load w (ptr src) o)])
  | lv, _, .store w _ off e =>
    let (is, o) := compOpd lv off 0
    let (js, a) := compOpd lv e 1
    block (is ++ (js ++ [.store w .out o a]))
  | lv, l, .ite c a b =>
    let (is, v) := compExp lv c 0
    .seq (block is) (.ite v.toCond (compStmt W lv l a) (compStmt W lv l b))
  | lv, l, .for_ x lo hi step body =>
    let c : VR := .ctl (l + 1) 0
    let (is, v) := compExp lv lo 0
    let (js, u) := compExp lv hi 0
    let (js', h) := hold (.ctl (l + 1) 1) u
    let (ks, t) := compExp lv step 0
    let (ks', d) := hold (.ctl (l + 1) 2) t
    .seq (block (is ++ (.set c v.rhs :: (js ++ (js' ++ (ks ++ ks'))))))
      (.loop .skip ⟨.ult, .reg c, h⟩
        (.seq (.ins (.set (nm (lv.bind x (l + 1)) .i64 x) (.opd (.reg c))))
          (.seq (compStmt W (lv.bind x (l + 1)) (l + 1) body)
            (.ins (.set c (.bin .add (.reg c) d))))))
  | lv, l, .while_ _ c body =>
    let (is, v) := compExp lv c 0
    .loop (block is) v.toCond (compStmt W lv l body)
  | lv, _, .vset n w x e =>
    let (is, r) := compVExp W lv e 0
    block (vinto W (.vec n w x) is r)
  | lv, _, .vload n w x src off =>
    let (is, o) := compOpd lv off 0
    block (is ++ [.vset (.vec n w x) (.load (ptr src) o)])
  | lv, _, .vstore _ _ _ off e =>
    let (is, r) := compVExp W lv e 0
    let (js, o) := compOpd lv off 0
    block (is ++ (js ++ [.vstore .out o r]))
  | lv, _, .lane n w x e i =>
    let (is, r) := compVExp W lv e 0
    block (is ++ [.set (nm lv w x) (.lane (W / n) i r)])
  | _, _, .alloc _ _ _ => .skip

/-! ## The supported subset -/

def expSup : {w : IntWidth} → Exp w → Bool
  | w, .lit _ | w, .var _ => fits w
  | w, .bin _ a b => fits w && expSup a && expSup b
  | _, .cmp _ a b => expSup a && expSup b
  | _, .sel c a b => expSup c && expSup a && expSup b
  | _, .conv _ w' a => fits w' && expSup a
  | _, .popcount a => expSup a

/-- `n` lanes of 32 or 64 bits fill a register. -/
def full (W n : Nat) : Bool := n * (W / n) == W && (W / n == 32 || W / n == 64)
/-- The shapes of `W` bits, and their masks. -/
def wide (W n : Nat) (w : IntWidth) : Bool := full W n && w.bits == W / n
def shape (W n : Nat) (w : IntWidth) : Bool := full W n && (w.bits == W / n || w == .i1)

def vexpSup (W : Nat) : {n : Nat} → {w : IntWidth} → VExp n w → Bool
  | n, w, .splat e => shape W n w && expSup e
  | n, w, .var _ => shape W n w
  | n, w, .bin op a b => vexpSup W a && vexpSup W b &&
    (op == .and_ || op == .or_ || op == .xor || (op == .add || op == .sub || op == .mul || (shiftBy op b).isSome) && wide W n w)
  | _, _, .sel _ a b t e => vexpSup W a && vexpSup W b && vexpSup W t && vexpSup W e
  | n, _, .shuffle (m := m) idx a b => m == n && vexpSup W a && vexpSup W b &&
    ((rotation n idx).isSome || (window n idx).isSome || (zipOf n idx).isSome)
  | _, _, .compress c v => vexpSup W c && vexpSup W v

/-- Inputs and the caller's buffer. -/
def srcSup : Src → Bool
  | .inp _ => true
  | .priv b => b == 0

def stmtSup (W : Nat) : Stmt → Bool
  | .skip => true
  | .seq a b => stmtSup W a && stmtSup W b
  | .set _ _ e => expSup e
  | .load w _ src off => w != .i1 && fits w && srcSup src && expSup off
  | .store w b off e => w != .i1 && b == 0 && expSup off && expSup e
  | .ite c a b => expSup c && stmtSup W a && stmtSup W b
  | .for_ _ lo hi step body => expSup lo && expSup hi && expSup step && stmtSup W body
  | .while_ _ c body => expSup c && stmtSup W body
  | .vset _ _ _ e => vexpSup W e
  | .vload n w _ src off => wide W n w && srcSup src && expSup off
  | .vstore n w b off e => wide W n w && b == 0 && expSup off && vexpSup W e
  | .lane n w _ e i => wide W n w && decide (i < n) && vexpSup W e
  | .alloc _ _ _ => false

/-! ## Programs -/

/-- Copy the arguments to their variables. Parameter `j` starts at argument register `p`. A narrow
word is cut to its width: the calling convention leaves the upper bits open. -/
def entry : Nat → Nat → List PTy → List VInstr
  | _, _, [] => []
  | j, p, .word w :: ps =>
    .set (nm (fun _ => 0) w j) (if w = .i64 then .opd (.reg (.arg p)) else .ext false w (.reg (.arg p)))
      :: entry (j + 1) (p + 1) ps
  | j, p, .bytes :: ps =>
    .set (.inp j) (.opd (.reg (.arg p))) :: .set (nm (fun _ => 0) .i64 j) (.opd (.reg (.arg (p + 1))))
      :: entry (j + 1) (p + 2) ps

/-- The number of argument registers. -/
def argCount : List PTy → Nat
  | [] => 0
  | .word _ :: ps => argCount ps + 1
  | .bytes :: ps => argCount ps + 2

/-- Zero the `n` bytes of buffer 0: words of 8 bytes, then single bytes. `x` is the counter. -/
def clear (x : Nat) (n : Exp .i64) : Stmt :=
  let words : Exp .i64 := .bin .and_ n (.lit (BitVec.ofInt 64 (-8)))
  .seq (.for_ x (.lit 0) words (.lit 8) (.store .i64 0 (.var x) (.lit 0)))
    (.for_ x words n (.lit 1) (.store .i8 0 (.var x) (.lit 0)))

/-- A register name with its file: `true` for vectors. -/
abbrev Live (R : Type) := List (Bool × R)

/-- Set a register to 0. -/
def clean : Bool × VR → VInstr
  | (false, r) => .set r (.opd (.imm 0))
  | (true, r) => .vset r (.splat 64 (.imm 0))

/-- Clear `zs`, take the arguments, run the statement and set the result. The pointer of the
caller's buffer is also the result. -/
def comp (W : Nat) (zs : Live VR) (k : K) : Code VR :=
  let lv : Lv := fun _ => 0
  let start := entry 0 0 k.params
  let zero := zs.map clean
  match k.out with
  | .word _ e =>
    let (is, v) := compExp lv e 0
    .seq (block (zero ++ start)) (.seq (compStmt W lv 0 k.body) (block (into .res is v)))
  | .into size =>
    .seq (block (zero ++ (start ++ [.set .out (.opd (.reg (.arg (argCount k.params))))])))
      (.seq (compStmt W lv 0 (.seq (clear 0 size) k.body)) (.ins (.set .res (.opd (.reg .out)))))
  | .buf _ => .skip

def sup (W : Nat) (k : K) : Bool :=
  k.params.all (fun | .word w => fits w | .bytes => true) && stmtSup W k.body &&
  match k.out with
  | .word _ e => expSup e
  | .into size => expSup size
  | .buf _ => false

end LeanNative.Loop.Mach
