import LeanNative.IR.LNIR0

/-!
# `arrayWrapper`: a function on `Array UInt32` that calls machine code on two array objects

The machine code gets the address of the argument, the size of its slots in bytes, the address of a new array with room for as many
elements, and a word that says what the CPU has. It answers a word: 0 if it did nothing, else the new array holds the result. The
wrapper has no loop. It allocates, calls, and gives back the new array, or frees it and calls the ordinary code. An array of fewer than
`short` elements goes to the ordinary code at once.

`Proofs/Replace/ArrayWrapperProof` says what it returns. It goes through the same lowering as any other declaration of a module.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0

/-- The names in a wrapper. `entry` is the symbol of the machine code, `cpuWord` that of the code that makes
the word for the CPU, `ordinary` is the code
that runs when the machine code does not. `owned`: the function owns its argument. -/
structure ArrayWrapper where
  name : String
  entry : String
  cpuWord : String
  ordinary : String
  owned : Bool
  deriving Repr, DecidableEq

/-- A word of the size of an address. -/
abbrev size64 : LNIRType := .scalar .usize

def rtSize : String := "lean_native_rt_array_size"
def rtToNat : String := "lean_native_rt_usize_to_nat"
def rtEmpty : String := "lean_native_rt_mk_empty_array_with_capacity"

/-- Below this number of elements the ordinary code takes less time than asking the CPU, which every other call does: nothing is kept
between two calls, so threads have nothing to race on. Measured under a hypervisor, where CPUID is slow (1.7 microseconds for one
word), not proved. The result does not depend on it. -/
def short : BitVec 64 := 2048#64

/-- The part that calls the machine code. -/
def ArrayWrapper.fast (w : ArrayWrapper) : Code :=
  .call 2 .obj rtToNat [1] <|
  .call 3 .obj rtEmpty [2] <|
  .letLit 4 size64 (.word .usize 3#64) <|
  .letOp 5 size64 (.shl .usize) [1, 4] <|
  .call 7 size64 w.entry [0, 5, 3, 5, 6] <|
  .guard (.nonZero .usize 7)
    (if w.owned then .rcDec 0 1 (.ret 3) else .ret 3)
    (.rcDec 3 1 (.call 8 .obj w.ordinary [0] (.ret 8)))

/-- Variables: 0 argument, 1 number of elements, 2 the same as a `Nat`, 3 new array, 5 bytes of the slots, 6 word for the CPU,
7 answer, 8 result of the ordinary code, 9 the limit. The machine code does not read its fourth argument. -/
def ArrayWrapper.body (w : ArrayWrapper) : Code :=
  .call 1 size64 rtSize [0] <|
  .letLit 9 size64 (.word .usize short) <|
  .guard (.wordUlt .usize 1 9) (.call 8 .obj w.ordinary [0] (.ret 8)) <|
  .call 6 size64 w.cpuWord [] <|
  .guard (.nonZero .usize 6) w.fast (.call 8 .obj w.ordinary [0] (.ret 8))

def arrayWrapper (w : ArrayWrapper) : Decl :=
  { name := w.name, params := [{ id := 0, ty := .obj, borrow := !w.owned }], retTy := .obj, body := w.body }

/-- The types of what the wrapper calls and the runtime does not define. -/
def ArrayWrapper.sigs (w : ArrayWrapper) : List (String × List LNIRType × LNIRType) :=
  [(w.entry, [.obj, size64, .obj, size64, size64], size64), (w.cpuWord, [], size64), (w.ordinary, [.obj], .obj)]

end LeanNative.Replace
