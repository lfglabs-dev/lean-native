import ArmLower.Compress

/-!
# Every instruction form that the lowering emits

`form i` is `i` without its register numbers and without the immediates that vary. `forms` is computed by
running `emit` on small examples; `emit_forms` proves that no accepted program gives any other form. The
difference test must cover each of them (`difftest/emitted.py`), and `FormsTested.lean` compares the list with
the one that ran on hardware.
-/

namespace ArmLower

open Arm64 LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-! ## Forms -/

/-- A register number is erased. The zero register, SP and the number 31, which is no general register, stay. -/
def Forms.reg : Reg → Reg
  | .gpr r => if r = 31 then .gpr 31 else .gpr 0
  | r => r

/-- The same for a register field that names a general register. -/
def Forms.fld (r : BitVec 5) : BitVec 5 := if r = 31 then 31 else 0

def Forms.bytes : MemWidth → Nat
  | .B8 => 1 | .H16 => 2 | .W32 => 4 | .X64 => 8

/-- An address in an access of `n` bytes. Only the offsets that the scaled 12-bit field holds are one form. -/
def Forms.addr (n : Nat) : AddrMode → AddrMode
  | .Offset b o => .Offset (reg b) (if o.toNat % n = 0 ∧ o.toNat / n < 4096 then 0 else o)
  | .RegOffset b i e s => .RegOffset (reg b) (reg i) e s
  | a => a

/-- The register that is loaded or stored: erased (`e`) under the two address forms of `emit`, kept (`t`) under any other.
Where the address changes the base register, it matters whether the two are the same. -/
def Forms.data {α : Type} : AddrMode → α → α → α
  | .Offset _ _, _, e => e
  | .RegOffset _ _ _ _, _, e => e
  | _, t, _ => t

/-- On 64 bits, shifts right by a constant are one form and shifts left another. Every other bit field is its own. -/
def Forms.shift (w : RegWidth) (op : BitfieldOp) (r s : Nat) : Nat × Nat :=
  if w = .W64 ∧ op ≠ .BFM ∧ r < 64 ∧ s = 63 then (1, 63)
  else if w = .W64 ∧ op = .UBFM ∧ s < 63 ∧ r = s + 1 then (63, 62)
  else (r, s)

/-- The amount field of `USHR` on 128 bits, `16 * lane bytes - amount`: one form for the amounts 1 to 31 of 32-bit lanes
and one for 1 to 63 of 64-bit lanes. The word of the form has the field 32 or 64, which is the shift by the whole lane;
so that one, which `emit` does not give, moves to a value that no form has. -/
def Forms.amount (h : BitVec 4) (b : BitVec 3) : BitVec 4 × BitVec 3 :=
  if (h = 4 ∨ h = 8) ∧ b = 0 then (h, 1)
  else if h.toNat < 4 then (h, b)
  else if h.toNat < 8 then (4, 0) else (8, 0)

open Forms in
/-- Where a field decides what an instruction does or what another field means, only the values that `emit` uses are
erased, and any other instruction stays as it is. -/
def form : Arm64.Instr → Arm64.Instr
  | .addSubImm w op d n _ sh => .addSubImm w op (reg d) (reg n) 0 sh
  | .addSubShift w op d n m t k => .addSubShift w op (reg d) (reg n) (reg m) t k
  | .logicalShift w op d n m t k => .logicalShift w op (reg d) (reg n) (reg m) t k
  | .moveWide w op d _ hw => .moveWide w op (reg d) 0 hw
  | .bitfield w op d n r s => .bitfield w op (reg d) (reg n) (Forms.shift w op r s).1 (Forms.shift w op r s).2
  | .dataProc2 w op d n m => .dataProc2 w op (reg d) (reg n) (reg m)
  | .dataProc3 w op d n m a => .dataProc3 w op (reg d) (reg n) (reg m) (reg a)
  | .condSelect w op d n m c => .condSelect w op (reg d) (reg n) (reg m) c
  | .ldr w sz sg t a => .ldr w sz sg (data a t (reg t)) (addr (bytes sz) a)
  | .str sz t a => .str sz (data a t (reg t)) (addr (bytes sz) a)
  | .b _ => .b 0
  | .bCond c _ => .bCond c 0
  | .ret n => .ret (reg n)
  | .fmovGprVec q ty mode op n d =>
    if q = true ∧ ty = 1 ∧ mode = 0 ∧ op = 7 then .fmovGprVec q ty mode op (fld n) 0
    else if q = true ∧ ty = 1 ∧ mode = 0 ∧ op = 6 then .fmovGprVec q ty mode op 0 (fld d)
    else .fmovGprVec q ty mode op n d
  | .simdTwoRegMisc q u sz op _ _ => .simdTwoRegMisc q u sz op 0 0
  | .simdAcrossLanes q u sz op _ _ => .simdAcrossLanes q u sz op 0 0
  | .simdThreeSame q u sz _ op _ _ => .simdThreeSame q u sz 0 op 0 0
  | .simdInsDup q u i j n d =>
    if u = false ∧ j = 1 then .simdInsDup q u i j (fld n) 0
    else if u = false ∧ j = 7 then .simdInsDup q u i j 0 (fld d)
    else .simdInsDup q u i j n d
  | .simdExt q m i n d => if q = true then .simdExt q 0 0 0 0 else .simdExt q m i n d
  | .simdImmShift q u h b op n d =>
    -- with `h = 0` these words are `MVNI` and the like, and `n` is a part of the constant
    if q = true ∧ u = true ∧ op = 0 ∧ h ≠ 0 then .simdImmShift q u (amount h b).1 (amount h b).2 op 0 0
    else .simdImmShift q u h b op n d
  | .simdPermute q sz _ op _ _ => .simdPermute q sz 0 op 0 0
  | .ldrSimd .Q128 t a => .ldrSimd .Q128 (data a t 0) (addr 16 a)
  | .strSimd .Q128 t a => .strSimd .Q128 (data a t 0) (addr 16 a)
  | .sve (.ptrue sz st p _) => .sve (.ptrue sz st p 0)
  | .sve (.intCmpImm sz op _ _ i _) => .sve (.intCmpImm sz op 0 0 i 0)
  | .sve (.compact w _ _ _) => .sve (.compact w 0 0 0)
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

def instrs : List (Mach.Instr Nat) :=
  rhs.map (.set 0) ++ (pairs widths (pairs opds opds)).map (fun (w, o, a) => .store w 0 o a) ++
  vrhs.map (.vset 0) ++ opds.map (.vstore 0 · 0)

def codes : List (Code Nat) :=
  instrs.map .ins ++ (pairs cmpOps (pairs opds opds)).flatMap fun (o, a, b) =>
    [.ite ⟨o, a, b⟩ (.ins (.set 0 (.opd (.reg 1)))) .skip,
      .ite ⟨o, a, b⟩ .skip (.ins (.set 0 (.opd (.reg 1)))), .loop .skip ⟨o, a, b⟩ .skip]

end Forms

/-- All forms, each once; the return to the caller comes after the code. -/
def forms : List Arm64.Instr :=
  ((Forms.codes.flatMap emit ++ [Arm64.Instr.ret (x 30)]).map form).eraseDups

end ArmLower
