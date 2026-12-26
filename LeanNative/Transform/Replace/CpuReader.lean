import LeanNative.Backend.LLVMAst.Syntax

/-!
# `cpuReader`: the function that keeps the word for the CPU

The wrappers (`ArrayWrapper`) get the word that says what the CPU has from here. LNIR0 has no variable that outlives a call, so this
function is in our LLVM syntax, and is printed with the module of the wrappers.

`reader n` gives the word of an earlier call. Without one it adds `n` to the elements so far and gives 0, or, when they are `askAfter`,
it asks the CPU and keeps the answer. `Proofs/Replace/CpuReaderTest` runs it in the evaluator.

Two threads may both ask, or lose a count: each word that is stored is an answer of `ask`. The accesses are volatile, aligned and of 8
bytes. Our syntax has no atomic load; LLVM makes one `mov` of such an access on x86-64, and gives a race on it no undefined value (LLVM
language reference, memory model). This is assumed, not proved.
-/

namespace LeanNative.Replace

open LeanNative.Backend.LLVMAst

/-- The CPU is asked at the call with which the arrays so far have this many elements in all. Below it the ordinary code takes less
time than asking and what else the first use of the machine code costs. Measured, not proved. The result does not depend on it. -/
def askAfter : Nat := 512

/-- `reader` is the name of the function, `ask` the symbol of the machine code that makes the word. -/
structure CpuReader where
  reader : String
  ask : String
  deriving Repr, DecidableEq

def CpuReader.value (r : CpuReader) : String := r.ask ++ "_value"
def CpuReader.seen (r : CpuReader) : String := r.ask ++ "_seen"

private abbrev i64 : LLVMType := .int .i64
private def zero : Operand := .constInt .i64 0

def CpuReader.fn (r : CpuReader) : LLVMFn where
  name := r.reader
  retTy := i64
  params := [{ name := "n", ty := i64 }]
  blocks := [
    { label := "entry"
      body := [.load "w" true i64 (.global r.value) 8, .icmp "known" .ne i64 (.reg "w") zero]
      term := .condBr (.reg "known") "kept" "count" },
    { label := "kept", term := .ret (some (i64, .reg "w")) },
    { label := "count"
      body := [.load "before" true i64 (.global r.seen) 8, .add "all" .none .i64 (.reg "before") (.reg "n"),
        .icmp "few" .ult i64 (.reg "all") (.constInt .i64 (BitVec.ofNat 64 askAfter))]
      term := .condBr (.reg "few") "wait" "ask" },
    { label := "wait", body := [.store true i64 (.reg "all") (.global r.seen) 8], term := .ret (some (i64, zero)) },
    { label := "ask"
      body := [.call (some "made") i64 r.ask [], .store true i64 (.reg "made") (.global r.value) 8]
      term := .ret (some (i64, .reg "made")) }]

/-- `m` with the reader, its two variables, and `ask` as an extern function; before, the reader was one. -/
def CpuReader.addTo (r : CpuReader) (m : LLVMModule) : LLVMModule :=
  let var (name : String) : LLVMGlobal := { name, ty := i64, linkage := .internal, init := some zero, align := 8 }
  { m with
    globals := m.globals ++ [var r.value, var r.seen]
    externs := m.externs.filter (·.name != r.reader) ++ [{ name := r.ask, retTy := i64, paramTys := [] }]
    fns := m.fns ++ [r.fn] }

end LeanNative.Replace
