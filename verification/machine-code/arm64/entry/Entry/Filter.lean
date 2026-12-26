import Entry.Stub
import Entry.Words
import ArmLower.Programs

/-!
# Two kernels for `x % 3 == 0`

They write the words divisible by 3 to the output buffer, in order; then zeros; the number of the words in the last 8
bytes. Every array size is allowed; bytes after the last whole word are not read.

An odd number `d` has an inverse modulo 2^32, and `x` is a multiple of 3 if and only if `x` times the inverse of 3 is at
most `(2^32 - 1) / 3`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop ArmLower.Programs

def inv3 : BitVec 32 := 0xaaaaaaab#32
def max3 : BitVec 32 := 0x55555555#32

/-- The test of the kernels. -/
def test3 (x : BitVec 32) : Bool := (x * inv3).ule max3

theorem third (q r : Nat) (hr : r < 3) (h : 3 * q + r < 2 ^ 32) :
    (3 * q + r) * 2863311531 % 2 ^ 32 = if r = 0 then q else if r = 1 then q + 2863311531 else q + 1431655766 := by
  match r, hr with
  | 0, _ => simp only [ite_true]; omega
  | 1, _ => simp only [ite_true, show ¬ (1 = 0) by omega, ite_false]; omega
  | 2, _ => simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false]; omega

theorem test3_eq (x : BitVec 32) : test3 x = (x.toNat % 3 == 0) := by
  have e : (x * inv3).toNat = x.toNat * 2863311531 % 2 ^ 32 := BitVec.toNat_mul _ _
  have h := third (x.toNat / 3) (x.toNat % 3) (by omega) (by have := x.isLt; omega)
  rw [show 3 * (x.toNat / 3) + x.toNat % 3 = x.toNat by omega, ← e] at h
  have hx := x.isLt
  have hm : max3.toNat = 1431655765 := rfl
  rw [test3, BitVec.ule, h, hm, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  split
  · omega
  · split <;> omega

/-- 64-bit variables: 0 size in bytes, 10 end of the whole blocks, 11 end of the words, 12 position, 13 next free byte of
the buffer. 32-bit variable 20 is a word. -/
def wordStep : Stmt := block [
  .load .i32 20 (.inp 0) (v64 12),
  .store .i32 0 (v64 13) (.sel (.cmp .ule (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3)) (.var 20) (.lit 0)),
  set 13 (v64 13 + .sel (.cmp .ule (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3)) (c64 4) (c64 0))]

def finish : Stmt := .store .i64 0 (v64 11) (lshr (v64 13) 2)

def bytesOfWords : Exp .i64 := .bin .shl (lshr (v64 0) 2) (c64 2)

/-- Lane `i` of vector 0 goes to the free byte in variable `p`; variable `q` is the next free byte: lane `i` of vector 3 is
the size of the word if it is kept, else 0. -/
def laneStep (p q i : Nat) : Stmt := block [
  .lane 4 .i32 20 (.var 0) i,
  .store .i32 0 (v64 p) (.var 20),
  .lane 4 .i32 20 (.var 3) i,
  set q (v64 p + .conv false .i64 (.var (w := .i32) 20))]

/-- Four words, tested at once and then stored one by one, without a branch. Vectors: 0 words, 1 the inverse, 2 the limit,
3 the mask, 5 zeros, 6 ones, 7 the size of a word. Each word goes over the zero of the dropped word before it. -/
def lanesStep : Stmt := block [
  .vload 4 .i32 0 (.inp 0) (v64 12),
  .vset 4 .i32 3 (.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.var 6) (.var 5)),
  .vset 4 .i32 0 (.bin .and_ (.var 0) (.var 3)),
  .vset 4 .i32 3 (.bin .and_ (.var 3) (.var 7)),
  laneStep 13 14 0, laneStep 14 15 1, laneStep 15 16 2, laneStep 16 13 3]

/-- Four words at a time with NEON; a loop over words takes the rest. -/
def filterBase : K where
  name := "filter_mod3"
  params := [.bytes]
  body := block [set 11 bytesOfWords, set 10 (.bin .shl (lshr (v64 0) 4) (c64 4)),
    .vset 4 .i32 1 (.splat (.lit inv3)), .vset 4 .i32 2 (.splat (.lit max3)), .vset 4 .i32 5 (.splat (.lit 0#32)),
    .vset 4 .i32 6 (.splat (.lit 0xffffffff#32)), .vset 4 .i32 7 (.splat (.lit 4#32)),
    .for_ 12 (c64 0) (v64 10) (c64 16) lanesStep,
    .for_ 12 (v64 10) (v64 11) (c64 4) wordStep, finish]
  out := .into (bytesOfWords + c64 8)

/-- Vectors of four words: 0 words, 1 the inverse, 2 the limit, 3 count; of width `i1`: 0 mask. -/
def blockStep : Stmt := block [
  .vload 4 .i32 0 (.inp 0) (v64 12),
  .vset 4 .i1 0 (.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.splat (.lit 1#1)) (.splat (.lit 0#1))),
  .vstore 4 .i32 0 (v64 13) (.compress (.var 0) (.var 0)),
  .vset 4 .i32 3 (.sel .ne (.var 0 : VExp 4 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#32)) (.splat (.lit 0#32))),
  .vset 4 .i32 3 (.bin .add (.var 3) (.shuffle [2, 3, 0, 1] (.var (n := 4) 3) (.var 3))),
  .vset 4 .i32 3 (.bin .add (.var 3) (.shuffle [1, 2, 3, 0] (.var (n := 4) 3) (.var 3))),
  .lane 4 .i32 20 (.var 3) 0,
  set 13 (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2))]

/-- Four words at a time with SVE `COMPACT`; the same loop over words takes the rest. -/
def filterSve : K where
  name := "filter_mod3_sve"
  params := [.bytes]
  body := block [set 11 bytesOfWords, set 10 (.bin .shl (lshr (v64 0) 4) (c64 4)),
    .vset 4 .i32 1 (.splat (.lit inv3)), .vset 4 .i32 2 (.splat (.lit max3)),
    .for_ 12 (c64 0) (v64 10) (c64 16) blockStep,
    .for_ 12 (v64 10) (v64 11) (c64 4) wordStep, finish]
  out := .into (bytesOfWords + c64 8)

def filterPlan : Plan where
  name := "filter_mod3"
  guard := [⟨0, .ult, 0x4000000000000000⟩]
  base := filterBase
  sve := some filterSve

end Entry
