import ArmLower.Compress

/-!
# Every instruction form that the lowering emits

`form i` is `i` without its register numbers and without the immediates that vary. `forms` is computed by
running `emit` on small examples; `emitAll_forms` proves that no accepted program gives any other form. The
difference test must cover each of them (`difftest/emitted.py`).
-/

namespace ArmLower

open Arm64 LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-! ## Forms -/

/-- The zero register is a form of its own. -/
def Forms.reg : Reg → Reg
  | .gpr _ => .gpr 0
  | r => r

/-- The same for a register field that names a word register. -/
def Forms.fld (r : BitVec 5) : BitVec 5 := if r = 31 then 31 else 0

def Forms.addr : AddrMode → AddrMode
  | .Offset b _ => .Offset (reg b) 0
  | .RegOffset b i e s => .RegOffset (reg b) (reg i) e s
  | a => a

/-- Shifts right by a constant are one form, shifts left another; the rest are extensions, each its own. -/
def Forms.shift (r s : Nat) : Nat × Nat := if s = 63 then (1, 63) else if r = s + 1 then (63, 62) else (r, s)

open Forms in
def form : Arm64.Instr → Arm64.Instr
  | .addSubImm w op d n _ sh => .addSubImm w op (reg d) (reg n) 0 sh
  | .addSubShift w op d n m t k => .addSubShift w op (reg d) (reg n) (reg m) t k
  | .logicalShift w op d n m t k => .logicalShift w op (reg d) (reg n) (reg m) t k
  | .moveWide w op d _ hw => .moveWide w op (reg d) 0 hw
  | .bitfield w op d n r s => .bitfield w op (reg d) (reg n) (Forms.shift r s).1 (Forms.shift r s).2
  | .dataProc2 w op d n m => .dataProc2 w op (reg d) (reg n) (reg m)
  | .dataProc3 w op d n m a => .dataProc3 w op (reg d) (reg n) (reg m) (reg a)
  | .condSelect w op d n m c => .condSelect w op (reg d) (reg n) (reg m) c
  | .ldr w sz sg t a => .ldr w sz sg (reg t) (addr a)
  | .str sz t a => .str sz (reg t) (addr a)
  | .b _ => .b 0
  | .bCond c _ => .bCond c 0
  | .ret n => .ret (reg n)
  | .fmovGprVec q ty mode op n _ => .fmovGprVec q ty mode op (if op = 7 then fld n else 0) 0
  | .simdTwoRegMisc q u sz op _ _ => .simdTwoRegMisc q u sz op 0 0
  | .simdAcrossLanes q u sz op _ _ => .simdAcrossLanes q u sz op 0 0
  | .simdThreeSame q u sz _ op _ _ => .simdThreeSame q u sz 0 op 0 0
  | .simdInsDup q u i j n _ => .simdInsDup q u i j (if j = 1 then fld n else 0) 0
  | .simdExt q _ _ _ _ => .simdExt q 0 0 0 0
  | .simdImmShift q u h _ op _ _ => .simdImmShift q u (if h.toNat < 8 then 4 else 8) 0 op 0 0
  | .simdPermute q sz _ op _ _ => .simdPermute q sz 0 op 0 0
  | .ldrSimd sz _ a => .ldrSimd sz 0 (addr a)
  | .strSimd sz _ a => .strSimd sz 0 (addr a)
  | .sve (.ptrue sz st p _) => .sve (.ptrue sz st p 0)
  | .sve (.intCmpImm sz op _ _ i _) => .sve (.intCmpImm sz op 0 0 i 0)
  | .sve (.intCmpVec sz op _ _ _ _) => .sve (.intCmpVec sz op 0 0 0 0)
  | .sve (.compact w _ _ _) => .sve (.compact w 0 0 0)
  | .sve (.cntp sz _ _ _) => .sve (.cntp sz 0 0 0)
  | i => i

/-! ## Examples with every shape -/

namespace Forms

/-- A register, zero, one constant for each way to load a constant, and the ends of the 12-bit ones. -/
def opds : List (Opd Nat) := [.reg 1, .imm 0, .imm 1, .imm 0xfffffffffffffffe, .imm 0x4444333322221111]

def binOps : List LeanNative.Loop.BinOp := [.add, .sub, .mul, .udiv, .urem, .and_, .or_, .xor, .shl, .lshr, .ashr]
def cmpOps : List LeanNative.Loop.CmpOp := [.eq, .ne, .ult, .ule, .slt, .sle]
def widths : List IntWidth := [.i8, .i16, .i32, .i64]

def pairs {α β : Type} (l : List α) (m : List β) : List (α × β) := l.flatMap fun a => m.map (a, ·)

def rhs : List (Rhs Nat) :=
  opds.map .opd ++ (pairs binOps (pairs opds opds)).map (fun (o, a, b) => .bin o a b) ++
  (pairs [true, false] (pairs (.i1 :: widths) opds)).map (fun (s, w, a) => .ext s w a) ++
  (pairs cmpOps (pairs opds opds)).flatMap (fun (o, a, b) => [.cset ⟨o, a, b⟩, .csel ⟨o, a, b⟩ a b]) ++
  opds.map .pop ++ (pairs widths opds).map (fun (w, o) => .load w 0 o) ++
  (List.range 4).map (.lane 32 · 0) ++ (List.range 2).map (.lane 64 · 0)

def vrhs : List (VRhs Nat) :=
  [.mov 0, .blend 0 1 2, .ext 4 0 1, .bin 32 .mul 0 1] ++ opds.map (.load 0 ·) ++ [32, 64].flatMap fun k =>
    opds.map (.splat k) ++ [VBin.and_, .or_, .xor, .add, .sub].map (.bin k · 0 1) ++
    cmpOps.map (.cmp k · 0 1) ++ [.compress k 0 1, .shift k .lshr 0 1, .zip k false 0 1, .zip k true 0 1]

/-- Additions of a shifted operand, and what predicates are made and used for. -/
def more : List (Mach.Instr Nat) :=
  (pairs [1, 2, 3, 4] (pairs opds opds)).map (fun (n, a, b) => .set 0 (.sha n a b)) ++
  (pairs [(32, 16), (64, 18)] cmpOps).map (fun ((k, p), op) => .vset p (.test k op 0 1)) ++
  [(32, 16), (64, 18)].flatMap fun (k, p) =>
    [.set 0 (.count k p), .vset p (.nz k 0), .vset 0 (.compress k p 1)]

def instrs : List (Mach.Instr Nat) :=
  rhs.map (.set 0) ++ (pairs widths (pairs opds opds)).map (fun (w, o, a) => .store w 0 o a) ++
  vrhs.map (.vset 0) ++ opds.map (.vstore 0 · 0) ++ more

def codes : List (Code Nat) :=
  instrs.map .ins ++ (pairs cmpOps (pairs opds opds)).flatMap fun (o, a, b) =>
    [.ite ⟨o, a, b⟩ (.ins (.set 0 (.opd (.reg 1)))) .skip,
      .ite ⟨o, a, b⟩ .skip (.ins (.set 0 (.opd (.reg 1)))), .loop .skip ⟨o, a, b⟩ .skip]

end Forms

/-- All forms, each once; the return to the caller comes after the code. -/
def forms : List Arm64.Instr :=
  ((Forms.codes.flatMap emit ++ [Arm64.Instr.ret (x 30)]).map form).eraseDups

end ArmLower
