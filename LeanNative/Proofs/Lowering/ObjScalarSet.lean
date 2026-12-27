import LeanNative.Proofs.Lowering.ObjScalar
import LeanNative.Proofs.Lowering.ObjAlloc

/-!
# Track B (object lowering 10/n): scalar set shim (`ShimSSet`)

`emitCtorInitSeq` initialises each scalar field with
`call void @lean_native_rt_ctor_set_uintN(ptr dst, i32 byteCursor, iN val)`, where `byteCursor` starts at
`nObjs * 8`. `ShimSSet` is the separate clause for these calls, in the same style as `ShimProj` and
`ShimSGet`. It says the call writes the little-endian encoding of `val` at `p + 8 + off`, keeps
`nextAlloc`, and leaves every byte outside that range unchanged. What `<lean/lean.h>` asks of the caller is a
premise: `p` is an allocated constructor (`CtorBlock`), `off` is past the object fields and aligned to the width,
and the field ends inside the block. `rtOracleSS` extends `rtOracleS` with
the set branches and satisfies `ShimSSet` and `ShimSGet`.

`setBytes_clamp` links the written bytes to the `ScalarsAt` layout of `HeapMemS`: the bytes written for
`ValLL (.scalar s) (.word s bv) lv` are `encodeLE s.byteSize (s.clamp bv).toNat`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

theorem encodeLE_length : ∀ k x, (encodeLE k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [encodeLE, encodeLE_length k]

/-- `encodeLE k` only sees `x mod 256^k`. -/
theorem encodeLE_mod : ∀ k x, encodeLE k (x % 256 ^ k) = encodeLE k x
  | 0, _ => rfl
  | k + 1, x => by
    have e : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [encodeLE, e]
    congr 1
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_mul_right_mod x 256 (256 ^ k)
    · rw [Nat.mod_mul_right_div_self, encodeLE_mod k]

/-- The scalar set shims: name ↦ (value width, byte count). -/
def scSet? : String → Option (IntWidth × Nat)
  | "lean_native_rt_ctor_set_uint8" => some (.i8, 1)
  | "lean_native_rt_ctor_set_uint16" => some (.i16, 2)
  | "lean_native_rt_ctor_set_uint32" => some (.i32, 4)
  | "lean_native_rt_ctor_set_uint64" => some (.i64, 8)
  | _ => none

/-- Model of a scalar set: write `k` little-endian bytes of `v` at `p + 8 + off`. -/
def setSc (k : Nat) (args : List LLVMVal) (σ : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p, .bits .i32 off, .bits _ v] =>
    some { dst := none, mem := σ.writeBytesAt (p.toNat + 8 + off.toNat) (encodeLE k v.toNat) }
  | _ => none

/-- `rtOracleS` plus the scalar set shims. -/
def rtOracleSS : Oracle := fun f args σ =>
  match scSet? f with
  | some (_, k) => setSc k args σ
  | none => rtOracleS f args σ

/-- The header at `a` is a constructor with `k` object fields. -/
def CtorHdr (a k : Nat) (σ : ByteMem) : Prop :=
  ∃ rc tag mid, tag < 244 ∧ k < 256 ∧ σ.readBytesAt a 8 = bytes8 (hdrWord rc k tag mid)

/-- A block a field write may go to: the allocator handed out `sz` bytes at `a`, and the header there is a
constructor with `k` object fields. Only the first and the last part speak of the memory. -/
def CtorBlock (R : AllocState) (B : Blocks) (n a k sz : Nat) (σ : ByteMem) : Prop :=
  R σ B n ∧ (B a sz ∧ 0 < a ∧ a % 8 = 0 ∧ a + sz < 2 ^ 63) ∧ CtorHdr a k σ

/-- A step that keeps the eight header bytes keeps the header. -/
theorem CtorHdr.step {a k : Nat} {σ σ' : ByteMem} (H : CtorHdr a k σ)
    (hr : σ'.readBytesAt a 8 = σ.readBytesAt a 8) : CtorHdr a k σ' := by
  obtain ⟨rc, tag, mid, ht, hk, hh⟩ := H
  exact ⟨rc, tag, mid, ht, hk, hr.trans hh⟩

/-- **`ShimSSet oracle R`**: for an allocated constructor `p` and an aligned scalar field inside its block,
`lean_native_rt_ctor_set_uintN p off v` writes `encodeLE s.byteSize v` at `p + 8 + off`, keeps `nextAlloc`
and the allocator state, and frames every disjoint byte range. -/
def ShimSSet (oracle : Oracle) (R : AllocState) : Prop :=
  ∀ σ B n k sz (p : BitVec 64) off s sym w (v : BitVec w.bits), ctorSetScalarShim? s = some (sym, w) →
    CtorBlock R B n p.toNat k sz σ → off < 2 ^ 31 → 8 * k ≤ off → off % s.byteSize = 0 →
    8 + off + s.byteSize ≤ sz →
    ∃ σ', oracle sym [.ptr p, .bits .i32 (BitVec.ofNat 32 off), .bits w v] σ = some { dst := none, mem := σ' } ∧
      σ'.readBytesAt (p.toNat + 8 + off) s.byteSize = encodeLE s.byteSize v.toNat ∧
      σ'.nextAlloc = σ.nextAlloc ∧ R σ' B n ∧
      ∀ x n, rangesDisjoint (p.toNat + 8 + off) s.byteSize x n = true → σ'.readBytesAt x n = σ.readBytesAt x n

theorem set_info {s : ScalarTy} {sym : String} {w : IntWidth} (h : ctorSetScalarShim? s = some (sym, w)) :
    scSet? sym = some (w, s.byteSize) ∧ scGet? sym = none ∧ sym ≠ "llvm.trap" ∧
      ∀ args, intrinsicResult sym args = none := by
  cases s <;> simp [ctorSetScalarShim?] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨rfl, rfl, by decide, fun args => by unfold intrinsicResult; split <;> simp_all⟩

theorem rtOracleSS_shimSSet : ShimSSet rtOracleSS modelAlloc := by
  intro σ B n k sz p off s sym w v hsh hb hoff _ _ _
  obtain ⟨hss, -, -, -⟩ := set_info hsh
  have hot : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have hlen := encodeLE_length s.byteSize v.toNat
  refine ⟨σ.writeBytesAt (p.toNat + 8 + off) (encodeLE s.byteSize v.toNat), ?_, ?_, ?_, ?_, ?_⟩
  · show (match scSet? sym with
      | some (_, k) => setSc k _ σ
      | none => rtOracleS sym _ σ) = _
    have hot' : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 off) = off := hot
    simp only [hss, setSc]; rw [hot']
  · have := ByteMem.readBytesAt_writeBytesAt_same σ (p.toNat + 8 + off) (encodeLE s.byteSize v.toNat)
    rwa [hlen] at this
  · exact writeBytesAt_nextAlloc _ _ _
  · simp only [modelAlloc, writeBytesAt_nextAlloc]; exact hb.1
  · intro x n hd
    exact ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by rw [hlen]; exact hd)

theorem rtOracleSS_shimSGet : ShimSGet rtOracleSS modelAlloc := by
  intro φ h σ n a o lv off s r sym w H hR hv hl hoff hal hr hoff31 hsh
  obtain ⟨lv', horc, hrel⟩ := rtOracleS_shimSGet φ h σ n a o lv off s r sym w H hR hv hl hoff hal hr hoff31 hsh
  have e : scSet? sym = none := by
    cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> rfl
  refine ⟨lv', ?_, hrel⟩
  show (match scSet? sym with
    | some (_, k) => setSc k _ σ
    | none => rtOracleS sym _ σ) = _
  simp only [e]; exact horc

/-- The bytes written for a source scalar `bv` (lowered as `ValLL (.scalar s) (.word s bv) lv`) are its
clamped encoding, which is exactly what `ScalarsAt` (and so `HeapMemS`) requires. -/
theorem setBytes_clamp {s : ScalarTy} {sym : String} {w : IntWidth} (hsh : ctorSetScalarShim? s = some (sym, w))
    (bv : BitVec 64) :
    encodeLE s.byteSize (BitVec.ofNat (intWidthOfScalar s).bits bv.toNat).toNat =
      encodeLE s.byteSize (s.clamp bv).toNat := by
  rw [← encodeLE_mod s.byteSize (BitVec.ofNat _ bv.toNat).toNat, ← encodeLE_mod s.byteSize (s.clamp bv).toNat]
  congr 1
  have h8 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 8
  have h16 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 16
  have h32 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 32
  have h64 := Nat.and_two_pow_sub_one_eq_mod bv.toNat 64
  simp only [Nat.reducePow, Nat.reduceSub] at h8 h16 h32 h64
  cases s <;> simp [ctorSetScalarShim?] at hsh <;>
    simp [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.byteSize, intWidthOfScalar, IntWidth.bits, BitVec.toNat_and,
      h8, h16, h32, h64]

/-- The lowered scalar field initialiser `call void @…ctor_set_uintN(ptr d, i32 off, iN v)`. -/
abbrev ssetCall (sym : String) (w : IntWidth) (dop : Operand) (off : Nat) (vop : Operand) (cc : CallingConv) :
    LLVMInstr :=
  .call none .void sym [(.ptr 0, dop), (.int .i32, .constInt .i32 (BitVec.ofNat 32 off)), (.int w, vop)] cc

/-- **Scalar set step.** Under `ShimSSet oracle`, the set call only updates memory: the field bytes at
`p + 8 + off` become `encodeLE s.byteSize v`, `nextAlloc` is kept, and disjoint bytes are framed. -/
theorem ssetCall_step {oracle : Oracle} {R : AllocState} (hS : ShimSSet oracle R) (mod_ : LLVMModule) (k : Nat)
    {s : ScalarTy} {sym : String} {w : IntWidth} {p : BitVec 64} {v : BitVec w.bits} {off : Nat}
    (dop vop : Operand) (cc : CallingConv) (st : ExecState)
    (hnf : mod_.fns.find? (fun f => f.name == sym) = none) (hsh : ctorSetScalarShim? s = some (sym, w))
    {B : Blocks} {n j sz : Nat} (hb : CtorBlock R B n p.toNat j sz st.mem) (hoff : off < 2 ^ 31) (hj : 8 * j ≤ off)
    (hal : off % s.byteSize = 0) (hsz : 8 + off + s.byteSize ≤ sz) (hd : evalTypedOperand st (.ptr 0) dop = .ptr p)
    (hv : evalTypedOperand st (.int w) vop = .bits w v) :
    ∃ σ', stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
        (ssetCall sym w dop off vop cc) = .inr { st with mem := σ' } ∧
      σ'.readBytesAt (p.toNat + 8 + off) s.byteSize = encodeLE s.byteSize v.toNat ∧
      σ'.nextAlloc = st.mem.nextAlloc ∧ R σ' B n ∧
      ∀ x n, rangesDisjoint (p.toNat + 8 + off) s.byteSize x n = true →
        σ'.readBytesAt x n = st.mem.readBytesAt x n := by
  obtain ⟨-, -, hsym, hint⟩ := set_info hsh
  obtain ⟨σ', horc, hrd, hna, hR, hfr⟩ := hS st.mem B n j sz p off s sym w v hsh hb hoff hj hal hsz
  refine ⟨σ', ?_, hrd, hna, hR, hfr⟩
  have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 off)) =
      .bits .i32 (BitVec.ofNat 32 off) := rfl
  simp only [stepInstrBy, List.map, hd, hv, hc]
  simp [runCallWith, hsym, hint, hnf, horc]

end LeanNative.Proofs.Lowering.ObjRel
