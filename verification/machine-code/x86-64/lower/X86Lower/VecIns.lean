import X86Lower.Mem
import Kernels.CompressRules

/-!
# Vector instructions

AVX-512 instructions with vectors of `L.bits` bits: 128, 256 or 512. Vector register `n < 15` is `V n`;
`T` is scratch, and so is the mask K1. They are all among ZMM16 to ZMM31, so the caller's upper halves of
ZMM0 to ZMM15 stay.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-- The vector register `n < 15`; 15 is the scratch register. -/
def V (n : Nat) : VReg := BitVec.ofNat 5 (16 + n)

abbrev T : VReg := V 15

def laneK (k : Nat) : Lane := if k = 32 then .b32 else .b64

def sizeK (k : Nat) : Size := if k = 32 then .b32 else .b64
def size16K (k : Nat) : Size16Up := if k = 32 then .b32 else .b64

def vmovI (L : Length) (d a : VReg) : X86.Instr := .simdMove (.mov .unaligned .b32 (.evex L .none) d (.reg a))
def vsplatI (L : Length) (k : Nat) (d : VReg) (g : Gpr) : X86.Instr :=
  .simdShuffle (.vpbroadcastGpr (sizeK k) L .none d (.reg g))
def vbinI (L : Length) (op : PackedOp) (k : Nat) (d a b : VReg) : X86.Instr :=
  .simdInt (.binary op (sizeK k) (.vec (.evex L .none d a (.reg b))))
/-- The same in the lanes with a one in K1; the others keep the lane of `d`. -/
def vbinmI (L : Length) (op : PackedOp) (k : Nat) (d a b : VReg) : X86.Instr :=
  .simdInt (.binary op (sizeK k) (.vec (.evex L (.merge .k1) d a (.reg b))))
def vshiftI (L : Length) (op : ShiftOp) (k : Nat) (d a : VReg) (c : Nat) : X86.Instr :=
  .simdInt (.shiftImm op (size16K k) (.evex L .none d (.reg a)) (BitVec.ofNat 8 c))
/-- A comparison into K1. -/
def vcmpI (L : Length) (p : IntPredicate) (k : Nat) (a b : VReg) : X86.Instr :=
  .simdCompare (.vpcmp p (sizeK k) ⟨L, none, ⟨1#3⟩, a, .reg b⟩)
/-- All ones in the lanes with a one in K1. -/
def vfillI (L : Length) (k : Nat) (d : VReg) : X86.Instr := .opmask (.maskToLanes (sizeK k) L d ⟨1#3⟩)
/-- The lanes of `b` with a one in K1, and those of `a` with a zero. -/
def vblendI (L : Length) (k : Nat) (d a b : VReg) : X86.Instr :=
  .simdShuffle (.vblendm (laneK k) (.evex L (.merge .k1) d a (.reg b)))
/-- `a` and `b` in a row, from the 32-bit lane `n` of `a` on. -/
def valignI (L : Length) (d a b : VReg) (n : Nat) : X86.Instr :=
  .simdShuffle (.valign .b32 (.evex L .none d b (.reg a)) (BitVec.ofNat 8 n))
def vcompressI (L : Length) (k : Nat) (d a : VReg) : X86.Instr :=
  .simdShuffle (.vcompress (laneK k) (.reg (.evex L (.zero .k1)) d a))
def vlowI (k : Nat) (g : Gpr) (a : VReg) : X86.Instr := .simdMove (.movToInt .evex (size16K k) (.reg g) a)
/-- The low 16 bits of K1. -/
def kmovI (g : Gpr) : X86.Instr := .opmask (.kmov .b16 (.toGpr g ⟨1#3⟩))
def vloadI (L : Length) (d : VReg) (a : Address) : X86.Instr := .simdMove (.mov .unaligned .b32 (.evex L .none) d (.mem a))
def vstoreI (L : Length) (a : Address) (d : VReg) : X86.Instr := .simdMove (.movStore .unaligned .b32 (.evex L none) a d)

/-- A test as a predicate of the instruction. -/
def pred : Test → IntPredicate
  | .cmp .eq => .equal | .cmp .ne => .notEqual | .cmp .ult => .below | .cmp .ule => .belowOrEqual | .cmp .slt => .less | .cmp .sle => .lessOrEqual
  | .overlap => .overlap | .disjoint => .disjoint

/-- The operations on lanes that are one instruction. -/
def packed : VBin → Option PackedOp
  | .add => some .padd | .sub => some .psub | .mul => some .pmull | .and_ => some .pand | .or_ => some .por | .xor => some .pxor
  | .umin => some (.pmin .unsigned) | .umax => some (.pmax .unsigned)
  | .smin => some (.pmin .signed) | .smax => some (.pmax .signed)
  | _ => none

def shiftOp : VBin → Option ShiftOp
  | .shl => some .shl | .lshr => some .shr | .ashr => some .sar
  | _ => none

/-- The CPU features of a vector instruction. -/
def needV (L : Length) : List Feature := if L = .v512 then [.avx512f] else [.avx512f, .avx512vl]
/-- The same if it is one of AVX512DQ. -/
def needDQ (L : Length) : List Feature := if L = .v512 then [.avx512f, .avx512dq] else [.avx512f, .avx512dq, .avx512vl]
/-- VPMULLQ is one of AVX512DQ. -/
def needB (L : Length) : PackedOp → Nat → List Feature
  | .pmull, 64 => needDQ L
  | _, _ => needV L

end X86Lower
