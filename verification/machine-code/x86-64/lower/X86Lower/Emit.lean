import X86Lower.Mem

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

def comm (d : Nat) (a b : Opd Nat) (p : Opd Nat → Items × Src) (f : Gpr → Src → X86.Instr) : Items :=
  if b = .reg d then two d b a (p a) f else two d a b (p b) f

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

def bin (d : Nat) (op : BinOp) (a b : Opd Nat) : Items :=
  match op with
  | .add => comm d a b (src .rcx) (alu .add)
  | .sub => two d a b (src .rcx b) (alu .sub)
  | .mul => comm d a b srcR imulS
  | .udiv => quot a b ++ cp (R d) .rax
  | .urem => quot a b ++ cp (R d) .rdx
  | .and_ => comm d a b (src .rcx) (alu .and)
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

def extW (d : Nat) (signed : Bool) (w : IntWidth) (a : Opd Nat) : Items :=
  match signed, w with
  | false, .i32 => (reg .rcx a).1 ++ [plain (mov32 (R d) (reg .rcx a).2)]
  | _, _ =>
    let k := ShiftCount.imm (BitVec.ofNat 8 (64 - w.bits))
    put (R d) a ++ [plain (sh .shl (R d) k), plain (sh (if signed then .sar else .shr) (R d) k)]

/-- The address `b + o`. -/
def address (b : Nat) : Opd Nat → Items × Address
  | .reg i => ([], adr (R b) (some (R i)) 0)
  | .imm v => if small v then ([], adr (R b) none v) else (movI .rcx v, adr (R b) (some .rcx) 0)

def ins : Mach.Instr Nat → Items
  | .set d r =>
    match r with
    | .opd a => put (R d) a
    | .bin op a b => bin d op a b
    | .ext signed w a => extW d signed w a
    | .cset c => cmp c ++ choose d (code c.op) (.imm 1) (.imm 0)
    | .csel c a b => cmp c ++ choose d (code c.op) a b
    | .pop a => (reg .rcx a).1 ++ [enc [.popcnt] (popcnt (R d) (reg .rcx a).2)]
    | .load w b o => (address b o).1 ++ [plain (loadIns w (R d) (address b o).2)]
    | .lane _ _ _ => []
  | .store w b o a =>
    (reg .rax a).1 ++ ((address b o).1 ++ [plain (storeReg (szOf w) (address b o).2 (reg .rax a).2)])
  | .vset _ _ => []
  | .vstore _ _ _ => []

/-! ## Branches -/

/-- A jump back over `n` bytes and itself, for an instruction of `l` bytes. -/
def backN (c : Insn.Cond) (n l : Nat) : Item := plain (jcc c (-BitVec.ofNat 64 (n + l)))

def back (c : Insn.Cond) (n : Nat) : Item :=
  if (backN c n 2).bytes.length = 2 then backN c n 2 else backN c n 6

/-- `backN` with 2 or 6 bytes is right about its own length. -/
def backOk (c : Insn.Cond) (n : Nat) : Bool :=
  (backN c n 2).bytes.length == 2 || (backN c n 6).bytes.length == 6

def emit : Code Nat → Items
  | .skip => []
  | .ins i => ins i
  | .seq a b => emit a ++ emit b
  | .ite c a b =>
    let a := emit a
    let b := emit b
    if b.isEmpty then cmp c ++ (branch (code c.op).2 (size a) :: a)
    else
      let j := over (size b)
      cmp c ++ (branch (code c.op).2 (size a + j.bytes.length) :: (a ++ (j :: b)))
  | .loop pre c body =>
    let p := emit pre ++ cmp c
    let b := emit body
    over (size b) :: (b ++ (p ++ [back (code c.op).1 (size b + size p)]))

/-! ## The code that is covered -/

def okO : Opd Nat → Bool
  | .reg n => decide (n < 12)
  | .imm _ => true

def okC (c : Mach.Cond Nat) : Bool := okO c.a && okO c.b

def okV (n : Nat) : Bool := decide (n < 16)

def okR : Rhs Nat → Bool
  | .opd a => okO a
  | .bin _ a b => okO a && okO b
  | .ext _ w a => decide (w.bits ≤ 64) && okO a
  | .cset c => okC c
  | .csel c a b => okC c && okO a && okO b
  | .pop a => okO a
  | .load w b o => okW w && decide (b < 12) && okO o
  | .lane _ _ _ => false

/-- `D` are the word registers that may be written. -/
def okI (D : List Nat) : Mach.Instr Nat → Bool
  | .set d r => decide (d < 12) && D.contains d && okR r
  | .store w b o a => okW w && decide (b < 12) && okO o && okO a
  | .vset _ _ => false
  | .vstore _ _ _ => false

def fit (D : List Nat) : Code Nat → Bool
  | .skip => true
  | .ins i => okI D i
  | .seq a b => fit D a && fit D b
  | .ite c a b => okC c && fit D a && fit D b
  | .loop p c b => fit D p && okC c && fit D b &&
      backOk (code c.op).1 (size (emit b) + size (emit p ++ cmp c))

/-- The word registers that are written. -/
def written : Code Nat → List Nat
  | .ins (.set d _) => [d]
  | .seq a b | .ite _ a b | .loop a _ b => (written a ++ written b).eraseDups
  | _ => []

end X86Lower
