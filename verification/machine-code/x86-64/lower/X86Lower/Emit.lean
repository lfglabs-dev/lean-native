import X86Lower.VecIns

/-!
# From assigned code to x86-64 instructions

Word register `n < 12` is `R n`; RAX, RCX and RDX are scratch inside one operation, and RSP is not used.
`emit` is total. It is correct for code that `fit` accepts.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-- The first four are never kept for the caller; the arguments that arrive in RDX and RCX move to R10 and
R11. RBX, RBP and R12 to R15 are kept. -/
def R : Nat → Gpr
  | 0 => .rdi | 1 => .rsi | 2 => .r10 | 3 => .r11 | 4 => .r8 | 5 => .r9
  | 6 => .rbx | 7 => .rbp | 8 => .r12 | 9 => .r13 | 10 => .r14 | _ => .r15

abbrev plain (i : X86.Instr) : Item := enc [] i

/-! ## Operands -/

def cp (d g : Gpr) : Items := if d = g then [] else [plain (movRR d g)]

def movI (d : Gpr) (v : U64) : Items :=
  if v = (v.setWidth 32).setWidth 64 then [plain (movI32 d (v.setWidth 32))] else [plain (movI64 d v)]

def put (d : Gpr) : Opd Nat → Items
  | .reg n => cp d (R n)
  | .imm v => movI d v

/-- A constant that fits the instructions with a sign-extended 32-bit constant. -/
def small (v : U64) : Bool := v == (v.setWidth 32).signExtend 64

/-- An operand in a register, `k` for a constant. -/
def reg (k : Gpr) : Opd Nat → Items × Gpr
  | .reg n => ([], R n)
  | .imm v => (movI k v, k)

/-- A second operand. -/
def src (k : Gpr) : Opd Nat → Items × Src
  | .reg n => ([], .r (R n))
  | .imm v => if small v then ([], .i v) else (movI k v, .r k)

/-! ## Operations -/

/-- `d := a op b` with an instruction that overwrites its first operand. -/
def two (d : Nat) (a b : Opd Nat) (p : Items × Src) (f : Gpr → Src → X86.Instr) : Items :=
  let g := if b = .reg d ∧ a ≠ .reg d then Gpr.rax else R d
  p.1 ++ (put g a ++ (plain (f g p.2) :: cp (R d) g))

def isImm : Opd Nat → Bool
  | .imm _ => true
  | .reg _ => false

/-- A constant is better as the second operand: often it is a part of the instruction. -/
def comm (d : Nat) (a b : Opd Nat) (p : Opd Nat → Items × Src) (f : Gpr → Src → X86.Instr) : Items :=
  if b = .reg d ∨ isImm a then two d b a (p a) f else two d a b (p b) f

def imulS (g : Gpr) : Src → X86.Instr
  | .r h => imul g h
  | .i _ => imul g g

def srcR (o : Opd Nat) : Items × Src := ((reg .rcx o).1, .r (reg .rcx o).2)

def shift (op : ShiftOp) (d : Nat) (a : Opd Nat) : Opd Nat → Items
  | .reg n => put .rcx (.reg n) ++ (put (R d) a ++ [plain (sh op (R d) .cl)])
  | .imm v => put (R d) a ++ [plain (sh op (R d) (.imm (BitVec.ofNat 8 (v.toNat % 64))))]

/-- A jump over `n` bytes. -/
def over (n : Nat) : Item := plain (jmp (BitVec.ofNat 64 n))
def branch (c : Insn.Cond) (n : Nat) : Item := plain (jcc c (BitVec.ofNat 64 n))

/-- RAX := a / b and RDX := a % b; 0 and a if b is 0. -/
def divide (a b : Opd Nat) : Items :=
  let core := cp .rax .rdx ++ (movI .rdx 0 ++ [plain div])
  put .rcx b ++ (put .rdx a ++ (movI .rax 0 ++ (plain (testRR .rcx .rcx) :: (branch .equal (size core) :: core))))

/-- The same for a constant other than 0. -/
def divideC (a : Opd Nat) (v : U64) : Items := movI .rcx v ++ (put .rax a ++ (movI .rdx 0 ++ [plain div]))

def quot (a : Opd Nat) : Opd Nat → Items
  | .imm v => if v = 0 then divide a (.imm v) else divideC a v
  | b => divide a b

def extW (d : Nat) (signed : Bool) (w : IntWidth) (a : Opd Nat) : Items :=
  match signed, w with
  | false, .i32 => (reg .rcx a).1 ++ [plain (mov32 (R d) (reg .rcx a).2)]
  | _, _ =>
    let k := ShiftCount.imm (BitVec.ofNat 8 (64 - w.bits))
    put (R d) a ++ [plain (sh .shl (R d) k), plain (sh (if signed then .sar else .shr) (R d) k)]

/-- The low 32 bits are one instruction. -/
def conj (d : Nat) (a b : Opd Nat) : Items :=
  if b = .imm 0xffffffff then extW d false .i32 a else if a = .imm 0xffffffff then extW d false .i32 b
  else comm d a b (src .rcx) (alu .and)

def bin (d : Nat) (op : BinOp) (a b : Opd Nat) : Items :=
  match op with
  | .add => comm d a b (src .rcx) (alu .add)
  | .sub => two d a b (src .rcx b) (alu .sub)
  | .mul => comm d a b srcR imulS
  | .udiv => quot a b ++ cp (R d) .rax
  | .urem => quot a b ++ cp (R d) .rdx
  | .and_ => conj d a b
  | .or_ => comm d a b (src .rcx) (alu .or)
  | .xor => comm d a b (src .rcx) (alu .xor)
  | .shl => shift .shl d a b
  | .lshr => shift .shr d a b
  | .ashr => shift .sar d a b

/-- The condition of `op` after `cmp`, and its negation. -/
def code : CmpOp → Insn.Cond × Insn.Cond
  | .eq => (.equal, .notEqual)
  | .ne => (.notEqual, .equal)
  | .ult => (.below, .aboveOrEqual)
  | .ule => (.belowOrEqual, .above)
  | .slt => (.less, .greaterOrEqual)
  | .sle => (.lessOrEqual, .greater)

def cmp (c : Mach.Cond Nat) : Items :=
  (reg .rax c.a).1 ++ ((src .rcx c.b).1 ++ [plain (cmpR (reg .rax c.a).2 (src .rcx c.b).2)])

/-- `d := if c then a else b` after a comparison. -/
def choose (d : Nat) (c : Insn.Cond × Insn.Cond) (a b : Opd Nat) : Items :=
  if a = .reg d then (reg .rcx b).1 ++ [enc [.cmov] (cmov c.2 (R d) (reg .rcx b).2)]
  else (reg .rcx a).1 ++ (put (R d) b ++ [enc [.cmov] (cmov c.1 (R d) (reg .rcx a).2)])

def scale : Nat → Scale
  | 0 => .x1 | 1 => .x2 | 2 => .x4 | _ => .x8

/-- The address `b + o`. -/
def address (b : Nat) : Off Nat → Items × Address
  | .opd (.reg i) => ([], adr (R b) (some (R i, .x1)) 0)
  | .opd (.imm v) => if small v then ([], adr (R b) none v) else (movI .rcx v, adr (R b) (some (.rcx, .x1)) 0)
  | .idx i k d => ([], adr (R b) (some (R i, scale k)) d)

/-! ## Vectors -/

def vi (L : Length) (i : X86.Instr) : Item := enc (needV L) i

def vset (L : Length) (d : Nat) : VRhs Nat → Items
  | .mov a => if d = a then [] else [vi L (vmovI L (V d) (V a))]
  | .splat k a =>
    if a = .imm 0 then [vi L (vbinI L .pxor 64 (V d) (V d) (V d))]
    else (reg .rcx a).1 ++ [vi L (vsplatI L k (V d) (reg .rcx a).2)]
  | .bin k op a b =>
    let op := (packed op).getD .pand
    [enc (needB L op k) (vbinI L op k (V d) (V a) (V b))]
  | .shift k op a c => [vi L (vshiftI L ((shiftOp op).getD .shl) k (V d) (V a) c)]
  | .cmp k op a b => [vi L (vcmpI L (pred op) k (V a) (V b)),
      enc (needDQ L) (vfillI L k (V d))]
  | .blend c a b => [vi L (vbinI L .pand 64 T (V a) (V c)), vi L (vbinI L .pandn 64 (V d) (V c) (V b)),
      vi L (vbinI L .por 64 (V d) T (V d))]
  | .sel k op x y a b =>
    -- `if x < y then y else x` and `if x < y then x else y` are one instruction.
    if op = .ult ∧ a = y ∧ b = x then [vi L (vbinI L (.pmax .unsigned) k (V d) (V x) (V y))]
    else if op = .ult ∧ a = x ∧ b = y then [vi L (vbinI L (.pmin .unsigned) k (V d) (V x) (V y))]
    else [vi L (vcmpI L (pred op) k (V x) (V y)), vi L (vblendI L k (V d) (V b) (V a))]
  | .ext n a b => [vi L (valignI L (V d) (V a) (V b) (n / 4))]
  | .compress k c a => [vi L (vcmpI L .overlap k (V c) (V c)), vi L (vcompressI L k (V d) (V a))]
  | .compressOp k op x y a => [vi L (vcmpI L (pred op) k (V x) (V y)), vi L (vcompressI L k (V d) (V a))]
  | .zip .. => []
  | .load b o => (address b o).1 ++ [vi L (vloadI L (V d) (address b o).2)]

/-- Lane `i` of `a`. -/
def lane (L : Length) (k i : Nat) (g : Gpr) (a : Nat) : Items :=
  if i = 0 then [vi .v512 (vlowI k g (V a))]
  else [vi L (valignI L T (V a) (V a) (i * k / 8 / 4)), vi .v512 (vlowI k g T)]

/-- `d :=` the number of lanes where `a` and `b` compare as `p`. -/
def maskCount (L : Length) (p : IntPredicate) (k d a b : Nat) : Items :=
  [vi L (vcmpI L p k (V a) (V b)), vi .v512 (kmovI .rcx), enc [.popcnt] (popcnt (R d) .rcx)]

/-- Bits of a vector; `none` for a program without vectors. -/
def width : Option Length → Nat
  | some L => L.bits
  | none => 128

def ins (L : Option Length) : Mach.Instr Nat → Items
  | .set d r =>
    match r with
    | .opd a => put (R d) a
    | .bin op a b => bin d op a b
    | .ext signed w a => extW d signed w a
    | .cset c => cmp c ++ choose d (code c.op) (.imm 1) (.imm 0)
    | .csel c a b => cmp c ++ choose d (code c.op) a b
    | .pop a => (reg .rcx a).1 ++ [enc [.popcnt] (popcnt (R d) (reg .rcx a).2)]
    | .load w b o => (address b o).1 ++ [plain (loadIns w (R d) (address b o).2)]
    | .lane k i a => match L with | some L => lane L k i (R d) a | none => []
    | .count k a => match L with | some L => maskCount L .overlap k d a a | none => []
    | .countOp k op a b => match L with | some L => maskCount L (pred op) k d a b | none => []
  | .store w b o a =>
    (reg .rax a).1 ++ ((address b o).1 ++ [plain (storeReg (szOf w) (address b o).2 (reg .rax a).2)])
  | .vset d r => match L with | some L => vset L d r | none => []
  | .vstore b o a => match L with | some L => (address b o).1 ++ [vi L (vstoreI L (address b o).2 (V a))] | none => []

/-! ## Branches -/

/-- A jump back over `n` bytes and itself, for an instruction of `l` bytes. -/
def backN (c : Insn.Cond) (n l : Nat) : Item := plain (jcc c (-BitVec.ofNat 64 (n + l)))

def back (c : Insn.Cond) (n : Nat) : Item :=
  if (backN c n 2).bytes.length = 2 then backN c n 2 else backN c n 6

/-- `backN` with 2 or 6 bytes is right about its own length. -/
def backOk (c : Insn.Cond) (n : Nat) : Bool :=
  (backN c n 2).bytes.length == 2 || (backN c n 6).bytes.length == 6

deriving instance DecidableEq for IntPredicate

/-- The comparison whose lanes `r` counts: `(k, p, x, y)`. -/
def counts : Rhs Nat → Option (Nat × IntPredicate × Nat × Nat)
  | .count k a => some (k, .overlap, a, a)
  | .countOp k op x y => some (k, pred op, x, y)
  | _ => none

/-- The comparison by which `r` compresses, and what. -/
def packs : VRhs Nat → Option ((Nat × IntPredicate × Nat × Nat) × Nat)
  | .compress k c a => some ((k, .overlap, c, c), a)
  | .compressOp k op x y a => some ((k, pred op, x, y), a)
  | _ => none

/-- A count and the compression by the same comparison: `V n` is compressed, `R d` is the count, and the comparison is made once. -/
def together (L : Length) (m : Nat × IntPredicate × Nat × Nat) (d n c : Nat) : Items :=
  [vi L (vcmpI L m.2.1 m.1 (V m.2.2.1) (V m.2.2.2)), vi L (vcompressI L m.1 (V n) (V c)), vi .v512 (kmovI .rcx),
    enc [.popcnt] (popcnt (R d) .rcx)]

def both : Option Length → Code Nat → Code Nat → Option Items
  | some L, .ins (.set d r), .ins (.vset n q) =>
    match counts r, packs q with
    | some m, some (m', c) => if m = m' then some (together L m d n c) else none
    | _, _ => none
  | _, _, _ => none

def emit (L : Option Length) : Code Nat → Items
  | .skip => []
  | .ins i => ins L i
  | .seq a b => (both L a b).getD (emit L a ++ emit L b)
  | .ite c a b =>
    let a := emit L a
    let b := emit L b
    if b.isEmpty then cmp c ++ (branch (code c.op).2 (size a) :: a)
    else
      let j := over (size b)
      cmp c ++ (branch (code c.op).2 (size a + j.bytes.length) :: (a ++ (j :: b)))
  | .loop pre c body =>
    let p := emit L pre ++ cmp c
    let b := emit L body
    over (size b) :: (b ++ (p ++ [back (code c.op).1 (size b + size p)]))

/-! ## The code that is covered -/

def okO : Opd Nat → Bool
  | .reg n => decide (n < 12)
  | .imm _ => true

def okF : Off Nat → Bool
  | .opd a => okO a
  | .idx i k d => decide (i < 12) && decide (k ≤ 3) && small d

def okC (c : Mach.Cond Nat) : Bool := okO c.a && okO c.b

def okV (n : Nat) : Bool := decide (n < 15)

/-- The lanes with instructions. -/
def okK (k : Nat) : Bool := k == 32 || k == 64

def okR (L : Option Length) : Rhs Nat → Bool
  | .opd a => okO a
  | .bin _ a b => okO a && okO b
  | .ext _ w a => decide (w.bits ≤ 64) && okO a
  | .cset c => okC c
  | .csel c a b => okC c && okO a && okO b
  | .pop a => okO a
  | .load w b o => okW w && decide (b < 12) && okF o
  | .lane k i a => match L with | some L => okK k && okV a && decide ((i + 1) * k ≤ L.bits) | none => false
  | .count k a => match L with | some _ => okK k && okV a | none => false
  | .countOp k _ a b => match L with | some _ => okK k && okV a && okV b | none => false

def okVR (L : Length) : VRhs Nat → Bool
  | .mov a => okV a
  | .splat k a => okK k && okO a
  | .bin k op a b => okK k && (packed op).isSome && okV a && okV b
  | .shift k op a c => okK k && (shiftOp op).isSome && decide (c < k) && okV a
  | .cmp k _ a b => okK k && okV a && okV b
  | .blend c a b => okV c && okV a && okV b
  | .sel k _ x y a b => okK k && okV x && okV y && okV a && okV b
  | .ext n a b => decide (n % 4 = 0) && decide (n < L.bits / 8) && okV a && okV b
  | .compress k c a => okK k && okV c && okV a
  | .compressOp k _ x y a => okK k && okV x && okV y && okV a
  | .zip .. => false
  | .load b o => decide (b < 12) && okF o

/-- `D` are the word registers that may be written. -/
def okI (L : Option Length) (D : List Nat) : Mach.Instr Nat → Bool
  | .set d r => decide (d < 12) && D.contains d && okR L r
  | .store w b o a => okW w && decide (b < 12) && okF o && okO a
  | .vset d r => match L with | some L => okV d && okVR L r | none => false
  | .vstore b o a => L.isSome && decide (b < 12) && okF o && okV a

def fit (L : Option Length) (D : List Nat) : Code Nat → Bool
  | .skip => true
  | .ins i => okI L D i
  | .seq a b => fit L D a && fit L D b
  | .ite c a b => okC c && fit L D a && fit L D b
  | .loop p c b => fit L D p && okC c && fit L D b &&
      backOk (code c.op).1 (size (emit L b) + size (emit L p ++ cmp c))

/-- The word registers that are written. -/
def written : Code Nat → List Nat
  | .ins (.set d _) => [d]
  | .seq a b | .ite _ a b | .loop a _ b => (written a ++ written b).eraseDups
  | _ => []

end X86Lower
