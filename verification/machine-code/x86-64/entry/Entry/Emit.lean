import Rules.Exp
import Entry.Filter

/-!
# One loop for every filter with a body

`emitRule c g`: for every condition `c` and every body `g` in the language of `Term.lean`, two kernels that write `g` of the words for which `c`
holds, in order; then zeros; the number of the words written in the last 8 bytes. It is the loop of `Filter.lean`, with any test for `test3`
and any word for the word itself. The proof is one for all terms.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-! ## The kernels -/

/-- 64-bit variables as in `Filter.lean`: 0 size in bytes, 10 end of the whole blocks, 11 end of the words, 12 position, 13 next free
byte of the buffer. 32-bit variable 20 is the word, of width `i1`: 21 whether it counts. -/
def emitWord (c : Term 32 .cond) (g : Term 32 .word) : Stmt := block [
  .load .i32 20 (.inp 0) (v64 12),
  .set .i1 21 (c.exp (w := .i32) (.var 20)),
  .store .i32 0 (v64 13) (.sel (.var 21) (g.exp (w := .i32) (.var 20)) (.lit 0)),
  set 13 (v64 13 + .sel (.var 21) (c64 4) (c64 0))]

/-- Sixteen words at a time: as `blockStep`, with the mask `m` and the words `r`. -/
def emitBlock (m : VExp 16 .i1) (r : VExp 16 .i32) : Stmt := block [
  .vload 16 .i32 0 (.inp 0) (v64 12),
  .vset 16 .i1 0 m,
  .vstore 16 .i32 0 (v64 13) (.compress (.var 0) r),
  .vset 16 .i32 3 (.sel .ne (.var 0 : VExp 16 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#32)) (.splat (.lit 0#32))),
  turn 8, turn 4, turn 2, turn 1,
  .lane 16 .i32 20 (.var 3) 0,
  set 13 (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2))]

/-- The same if every word counts. -/
def mapBlock (r : VExp 16 .i32) : Stmt := block [
  .vload 16 .i32 0 (.inp 0) (v64 12),
  .vstore 16 .i32 0 (v64 13) r,
  set 13 (v64 13 + c64 64)]

def emitBase (name : String) (c : Term 32 .cond) (g : Term 32 .word) : K where
  name := name
  params := [.bytes]
  body := block [set 11 bytesOfWords, .for_ 12 (c64 0) (v64 11) (c64 4) (emitWord c g), finish]
  out := .into (bytesOfWords + c64 8)

/-- The step of the loop over blocks. -/
def emitStep (c : Term 32 .cond) (cs : List Nat) (r : VExp 16 .i32) : Option Stmt :=
  if c = .bool true then some (mapBlock r) else (c.vexp 16 cs (w := .i32) (.var 0)).map fun m => emitBlock m r

/-- The kernel for sixteen words at a time, where the constants `cs` have registers. None: a term has no vector form. -/
def emitFast (name : String) (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) : Option K := do
  let r ← g.vexp 16 cs (w := .i32) (.var 0)
  let step ← emitStep c cs r
  return {
    name := name ++ "_avx512"
    params := [.bytes]
    body := block [set 11 bytesOfWords, set 10 (.bin .shl (lshr (v64 0) 6) (c64 6)), hoist 16 .i32 first cs,
      .for_ 12 (c64 0) (v64 10) (c64 64) step,
      .for_ 12 (v64 10) (v64 11) (c64 4) (emitWord c g), finish]
    out := .into (bytesOfWords + c64 8) }

/-- Whether one word at a time is worth it. Measured (`test/buildexe/kinds.py`): the ordinary code of a filter that keeps few words is
faster, because it has a jump that is guessed right, and long bodies repeat what a division shares. -/
def oneByOne (c : Term 32 .cond) (g : Term 32 .word) : Bool := c == .bool true && g.ops ≤ 8

/-- The plan for `emit c g`, with the constants `cs` in registers. Without AVX-512 it may be that nothing runs: `needs`. -/
def emitPlan (name : String) (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) : Plan where
  name := name
  guard := [⟨0, .ult, 0x4000000000000000⟩]
  base := emitBase name c.simp g.simp
  needs := if oneByOne c.simp g.simp then [.sse2, .cmov] else [.sse2, .cmov, .avx512f, .avx512dq]
  fast := (emitFast name c.simp g.simp cs).map fun k => (k, [.sse2, .cmov, .avx512f, .avx512dq])

end Entry
