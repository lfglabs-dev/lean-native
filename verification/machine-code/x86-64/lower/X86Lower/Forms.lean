import X86Lower.Main

/-!
# The instruction forms that the compiler emits

A finite list. A form fixes everything but registers, constants and displacements; `Form.ok` says which of those
occur. `FormsProof.lean` proves that the list is complete; `test/Hardware.lean` builds its cases from the same
`Form.insn`, so the instructions that are compared with a processor are those of the theorem.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Backend.TargetIR

/-- `ix`: the scale of the index register, if the address has one. `k`: bits of a lane. -/
inductive Form
  | movRR | movI32 | movI64 | mov32
  | alu (op : AluOp) (imm : Bool)
  | imul | div | popcnt
  | sh (op : ShiftOp) (cl : Bool)
  | test | cmp (imm : Bool)
  | cmov (c : Insn.Cond) | jcc (c : Insn.Cond) | jmp | ret
  | load (w : IntWidth) (ix : Option Scale) | store (w : IntWidth) (ix : Option Scale)
  | save | restore
  | vmov (L : Length) | vsplat (L : Length) (k : Nat)
  | vbin (L : Length) (op : PackedOp) (k : Nat) | vbinm (L : Length) (op : PackedOp) (k : Nat)
  | vshift (L : Length) (op : ShiftOp) (k : Nat)
  | vcmp (L : Length) (p : IntPredicate) (k : Nat)
  | vfill (L : Length) (k : Nat) | vblend (L : Length) (k : Nat) | valign (L : Length) | vcompress (L : Length) (k : Nat)
  | vlow (k : Nat) | kmov
  | vload (L : Length) (ix : Option Scale) | vstore (L : Length) (ix : Option Scale)

/-- Operands; each form uses some of them. -/
structure Ops where
  d : Gpr := .rdi
  a : Gpr := .rdi
  b : Gpr := .rdi
  v : U64 := 0
  n : BitVec 8 := 0
  x : VReg := 16
  y : VReg := 16
  z : VReg := 16

def Ops.addr (o : Ops) (ix : Option Scale) : Address := adr o.b (ix.map (o.a, ·)) o.v
def Ops.src (o : Ops) (imm : Bool) : Src := if imm then .i o.v else .r o.a

def Form.insn (o : Ops) : Form → X86.Instr
  | .movRR => X86Lower.movRR o.d o.a
  | .movI32 => X86Lower.movI32 o.d (o.v.setWidth 32)
  | .movI64 => X86Lower.movI64 o.d o.v
  | .mov32 => X86Lower.mov32 o.d o.a
  | .alu op imm => X86Lower.alu op o.d (o.src imm)
  | .imul => X86Lower.imul o.d o.a
  | .div => X86Lower.div
  | .popcnt => X86Lower.popcnt o.d o.a
  | .sh op cl => X86Lower.sh op o.d (if cl then .cl else .imm o.n)
  | .test => testRR .rcx .rcx
  | .cmp imm => cmpR o.d (o.src imm)
  | .cmov c => X86Lower.cmov c o.d o.a
  | .jcc c => X86Lower.jcc c o.v
  | .jmp => X86Lower.jmp o.v
  | .ret => Kernels.ret
  | .load w ix => loadIns w o.d (o.addr ix)
  | .store w ix => storeReg (szOf w) (o.addr ix) o.d
  | .save => .simdMove (.movFromInt .legacy .b64 o.x (.reg o.d))
  | .restore => .simdMove (.movToInt .legacy .b64 (.reg o.d) o.x)
  | .vmov L => vmovI L o.x o.y
  | .vsplat L k => vsplatI L k o.x o.d
  | .vbin L op k => vbinI L op k o.x o.y o.z
  | .vbinm L op k => vbinmI L op k o.x o.y o.z
  | .vshift L op k => vshiftI L op k o.x o.y o.n.toNat
  | .vcmp L p k => vcmpI L p k o.y o.z
  | .vfill L k => vfillI L k o.x
  | .vblend L k => vblendI L k o.x o.y o.z
  | .valign L => valignI L o.x o.y o.z o.n.toNat
  | .vcompress L k => vcompressI L k o.x o.y
  | .vlow k => vlowI k o.d o.y
  | .kmov => kmovI o.d
  | .vload L ix => vloadI L o.x (o.addr ix)
  | .vstore L ix => vstoreI L (o.addr ix) o.x

/-- The CPU features beyond x86-64 without SSE. -/
def Form.need : Form → List Feature
  | .popcnt => [.popcnt]
  | .cmov _ => [.cmov]
  | .save | .restore => [.sse2]
  | .vfill L _ => needDQ L
  | .vbin L op k | .vbinm L op k => needB L op k
  | .vlow _ | .kmov => [.avx512f]
  | .vmov L | .vsplat L _ | .vshift L _ _ | .vcmp L _ _ | .vblend L _ | .valign L | .vcompress L _ | .vload L _ | .vstore L _ => needV L
  | _ => []

/-- The word registers that occur: all but RSP. -/
def words : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- A displacement fits 32 bits. -/
def Ops.okAddr (o : Ops) (ix : Option Scale) : Bool :=
  words.contains o.b && (ix.isNone || words.contains o.a) && small o.v

def Ops.okSrc (o : Ops) (imm : Bool) : Bool := if imm then small o.v else words.contains o.a

/-- A vector register of the compiler: ZMM16 to ZMM31. -/
def high (x : VReg) : Bool := decide (16 ≤ x.toNat)

def Form.ok (o : Ops) : Form → Bool
  | .movRR | .mov32 | .imul | .popcnt | .cmov _ => words.contains o.d && words.contains o.a
  | .movI32 | .movI64 | .kmov => words.contains o.d
  | .alu _ imm | .cmp imm => words.contains o.d && o.okSrc imm
  | .sh _ cl => words.contains o.d && (cl || decide (o.n.toNat < 64))
  | .div | .test | .jcc _ | .jmp | .ret => true
  | .load _ ix | .store _ ix => words.contains o.d && o.okAddr ix
  | .save | .restore => words.contains o.d && decide (o.x.toNat < 6)
  | .vmov _ | .vcompress _ _ => high o.x && high o.y
  | .vsplat _ _ => high o.x && words.contains o.d
  | .vbin _ _ _ | .vbinm _ _ _ | .vblend _ _ => high o.x && high o.y && high o.z
  | .vshift _ _ k => high o.x && high o.y && decide (o.n.toNat < k)
  | .vcmp _ _ _ => high o.y && high o.z
  | .vfill _ _ => high o.x
  | .valign L => high o.x && high o.y && high o.z && decide (o.n.toNat < L.bits / 32)
  | .vlow _ => words.contains o.d && high o.y
  | .vload _ ix | .vstore _ ix => high o.x && o.okAddr ix

/-- The conditions of `code`. -/
def conds : List Insn.Cond :=
  [.equal, .notEqual, .below, .aboveOrEqual, .belowOrEqual, .above, .less, .greaterOrEqual, .lessOrEqual, .greater]

def packedOps : List PackedOp :=
  [.padd, .psub, .pmull, .pand, .por, .pxor, .pmin .unsigned, .pmax .unsigned, .pmin .signed, .pmax .signed]

def predicates : List IntPredicate := [.equal, .notEqual, .below, .belowOrEqual, .less, .lessOrEqual, .overlap, .disjoint]

/-- No index, or one with each scale. -/
def indices : List (Option Scale) := [none, some .x1, some .x2, some .x4, some .x8]

def wordForms : List Form :=
  [.movRR, .movI32, .movI64, .mov32, .imul, .div, .popcnt, .test, .cmp false, .cmp true, .jmp, .ret, .save, .restore] ++
  [AluOp.add, .sub, .and, .or, .xor].flatMap (fun op => [.alu op false, .alu op true]) ++
  [ShiftOp.shl, .shr, .sar].flatMap (fun op => [.sh op false, .sh op true]) ++
  conds.flatMap (fun c => [.cmov c, .jcc c]) ++
  [IntWidth.i8, .i16, .i32, .i64].flatMap fun w => indices.map (.load w) ++ indices.map (.store w)

def vectorForms (L : Length) : List Form :=
  [.vmov L, .vbin L .pandn 64, .valign L] ++ indices.map (.vload L) ++ indices.map (.vstore L) ++
  [32, 64].flatMap (fun k => packedOps.map (.vbinm L · k)) ++
  [32, 64].flatMap fun k => [.vsplat L k, .vfill L k, .vblend L k, .vcompress L k] ++
    packedOps.map (.vbin L · k) ++ [ShiftOp.shl, .shr, .sar].map (.vshift L · k) ++ predicates.map (.vcmp L · k)

/-- **All forms that the compiler emits**: see `emit_forms`. -/
def forms : List Form :=
  wordForms ++ [.vlow 32, .vlow 64, .kmov] ++ [Length.v128, .v256, .v512].flatMap vectorForms

/-- An instance of a listed form, with the bytes of the model's encoder. -/
def Listed (i : Item) : Prop := ∃ f ∈ forms, ∃ o, f.ok o = true ∧ i = enc f.need (f.insn o)

end X86Lower
