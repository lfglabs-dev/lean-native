import Entry.Stub
import Entry.Words
import X86Lower.Programs

/-!
# Two kernels for `x % 3 == 0` on the slots of a Lean array

An `Array UInt32` has one slot of 8 bytes for each element `v`, with the number `2 v + 1`. The input is the slots. The kernels
copy the slots of the multiples of 3, in order, to the output buffer from byte 16 on. Then they write the number of the slots
copied in the first 8 bytes and the number of the slots of the input in the next 8. These are the places of the size and of
the capacity, if the buffer begins 8 bytes after the address of a Lean array.

What they leave behind the last slot is not specified: it depends on what the buffer held before.

An odd number `d` has an inverse modulo 2^64, and `x` is a multiple of 3 if and only if `x` times the inverse of 3 is at
most `(2^64 - 1) / 3`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

def inv3 : BitVec 64 := 0xaaaaaaaaaaaaaaab#64
def max3 : BitVec 64 := 0x5555555555555555#64

/-- The test of the kernels, on a slot. -/
def test3 (s : BitVec 64) : Bool := (s >>> 1 * inv3).ule max3

theorem third (q r : Nat) (hr : r < 3) (h : 3 * q + r < 2 ^ 64) : (3 * q + r) * 12297829382473034411 % 2 ^ 64 =
    if r = 0 then q else if r = 1 then q + 12297829382473034411 else q + 6148914691236517206 := by
  match r, hr with
  | 0, _ => simp only [ite_true]; omega
  | 1, _ => simp only [ite_true, show ¬ (1 = 0) by omega, ite_false]; omega
  | 2, _ => simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false]; omega

theorem test3_eq (s : BitVec 64) : test3 s = (s.toNat / 2 % 3 == 0) := by
  have e : (s >>> 1 * inv3).toNat = s.toNat / 2 * 12297829382473034411 % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hx := s.isLt
  have h := third (s.toNat / 2 / 3) (s.toNat / 2 % 3) (by omega) (by omega)
  rw [show 3 * (s.toNat / 2 / 3) + s.toNat / 2 % 3 = s.toNat / 2 by omega, ← e] at h
  have hm : max3.toNat = 6148914691236517205 := rfl
  rw [test3, BitVec.ule, h, hm, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  split
  · omega
  · split <;> omega

/-- The test in the loop language, on variable 20. -/
def testExp : Exp .i1 := .cmp .ule (.bin .mul (lshr (v64 20) 1) (.lit inv3)) (.lit max3)

/-- 64-bit variables: 0 size in bytes, 10 end of the whole blocks, 11 end of the slots, 12 position, 13 next free byte of
the buffer, 20 a slot. -/
def slotStep : Stmt := block [
  .load .i64 20 (.inp 0) (v64 12),
  .store .i64 0 (v64 13) (v64 20),
  set 13 (v64 13 + .sel testExp (c64 8) (c64 0))]

def finish : Stmt := block [
  .store .i64 0 (c64 0) (lshr (v64 13 + .lit (-16#64)) 3),
  .store .i64 0 (c64 8) (lshr (v64 0) 3)]

def bytesOfSlots : Exp .i64 := .bin .shl (lshr (v64 0) 3) (c64 3)

/-- Every lane of vector 3 plus the lane `d` further on, around the end. -/
def turn (d : Nat) : Stmt :=
  .vset 8 .i64 3 (.bin .add (.var 3) (.shuffle ((List.range 8).map fun i => (i + d) % 8) (.var (n := 8) 3) (.var 3)))

def maskExp : VExp 8 .i1 :=
  .sel .ule (.bin .mul (.bin .lshr (.var 0) (.splat (.lit 1#64))) (.var 1) : VExp 8 .i64) (.var 2) (.splat (.lit 1#1)) (.splat (.lit 0#1))

/-- Vectors of 8 slots: 0 slots, 1 the inverse, 2 the limit, 3 count; of width `i1`: 0 mask. After the three turns each
lane of vector 3 is the number of the slots kept. -/
def blockStep : Stmt := block [
  .vload 8 .i64 0 (.inp 0) (v64 12),
  .vset 8 .i1 0 maskExp,
  .vstore 8 .i64 0 (v64 13) (.compress (.var 0) (.var 0)),
  .vset 8 .i64 3 (.sel .ne (.var 0 : VExp 8 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#64)) (.splat (.lit 0#64))),
  turn 4, turn 2, turn 1,
  .lane 8 .i64 20 (.var 3) 0,
  set 13 (v64 13 + .bin .shl (v64 20) (c64 3))]

/-- One slot at a time, without a branch in the loop. -/
def filterBase : K where
  name := "filter_mod3"
  params := [.bytes]
  body := block [set 11 bytesOfSlots, set 13 (c64 16), .for_ 12 (c64 0) (v64 11) (c64 8) slotStep, finish]
  out := .into (bytesOfSlots + c64 16)

/-- Eight slots at a time with `VPCOMPRESSQ`; the same loop over slots takes the rest. -/
def filterFast : K where
  name := "filter_mod3_avx512"
  params := [.bytes]
  body := block [set 11 bytesOfSlots, set 13 (c64 16), set 10 (.bin .shl (lshr (v64 0) 6) (c64 6)),
    .vset 8 .i64 1 (.splat (.lit inv3)), .vset 8 .i64 2 (.splat (.lit max3)),
    .for_ 12 (c64 0) (v64 10) (c64 64) blockStep,
    .for_ 12 (v64 10) (v64 11) (c64 8) slotStep, finish]
  out := .into (bytesOfSlots + c64 16)

def filterPlan : Plan where
  name := "filter_mod3"
  guard := [⟨0, .ult, 0x4000000000000000⟩]
  base := filterBase
  needs := [.sse2, .cmov]
  fast := some (filterFast, [.sse2, .cmov, .avx512f, .avx512dq])
  anyStart := true
  moves := [(0, 24), (2, 8)]

end Entry
