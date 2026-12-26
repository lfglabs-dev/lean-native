import LeanNative.IR.LNIR0

/-!
# `arrayWrapper`: a function on an array of words that calls machine code on two array objects

The machine code gets the address of the argument, the size of its slots in bytes, the address of a new array with room for as many
elements, and a word that says what the CPU has. It answers a word: 0 if it did nothing, else the new array holds the result. The
wrapper has no loop. It allocates, calls, and gives back the new array, or frees it and calls the ordinary code.

`wordWrapper` is for a function that gives a word. There is no second array, and the machine code always runs. The word is in the low
bits of its answer; what is above them is not specified, so the wrapper cuts it off.

`Proofs/Replace/ArrayWrapperProof` says what they return. They go through the same lowering as any other declaration of a module.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0

/-- The names in a wrapper. `entry` is the symbol of the machine code, `cpuWord` reads the word for the CPU, `ordinary` is the code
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

/-- Variables: 0 argument, 1 number of elements, 2 the same as a `Nat`, 3 new array, 5 bytes of the slots, 6 word for the CPU,
7 answer. The machine code does not read its fourth argument. -/
def ArrayWrapper.body (w : ArrayWrapper) : Code :=
  .call 1 size64 rtSize [0] <|
  .call 2 .obj rtToNat [1] <|
  .call 3 .obj rtEmpty [2] <|
  .letLit 4 size64 (.word .usize 3#64) <|
  .letOp 5 size64 (.shl .usize) [1, 4] <|
  .call 6 size64 w.cpuWord [] <|
  .call 7 size64 w.entry [0, 5, 3, 5, 6] <|
  .guard (.nonZero .usize 7)
    (if w.owned then .rcDec 0 1 (.ret 3) else .ret 3)
    (.rcDec 3 1 (.call 8 .obj w.ordinary [0] (.ret 8)))

def arrayWrapper (w : ArrayWrapper) : Decl :=
  { name := w.name, params := [{ id := 0, ty := .obj, borrow := !w.owned }], retTy := .obj, body := w.body }

/-- The types of what the wrapper calls and the runtime does not define. -/
def ArrayWrapper.sigs (w : ArrayWrapper) : List (String × List LNIRType × LNIRType) :=
  [(w.entry, [.obj, size64, .obj, size64, size64], size64), (w.cpuWord, [], size64), (w.ordinary, [.obj], .obj)]

/-- Variables as in `ArrayWrapper.body`; 8 is the result. -/
def ArrayWrapper.wordBody (w : ArrayWrapper) (t : ScalarTy) : Code :=
  .call 1 size64 rtSize [0] <|
  .letLit 4 size64 (.word .usize 3#64) <|
  .letOp 5 size64 (.shl .usize) [1, 4] <|
  .call 6 size64 w.cpuWord [] <|
  .call 7 size64 w.entry [0, 5, 6] <|
  .letOp 8 (.scalar t) (.trunc .usize t) [7] <|
  if w.owned then .rcDec 0 1 (.ret 8) else .ret 8

/-- The wrapper of a function with a word of type `t` as its result. `w.ordinary` is not called. -/
def wordWrapper (w : ArrayWrapper) (t : ScalarTy) : Decl :=
  { name := w.name, params := [{ id := 0, ty := .obj, borrow := !w.owned }], retTy := .scalar t, body := w.wordBody t }

def ArrayWrapper.wordSigs (w : ArrayWrapper) : List (String × List LNIRType × LNIRType) :=
  [(w.entry, [.obj, size64, size64], size64), (w.cpuWord, [], size64)]

end LeanNative.Replace
