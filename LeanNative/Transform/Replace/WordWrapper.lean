import LeanNative.Transform.Replace.ArrayWrapper

/-!
# `wordWrapper`: a function from an array of words to a word that calls machine code

As `arrayWrapper`, without a new array. The machine code gets the address of the argument, the size of its slots in bytes, and the word
for the CPU. Every word can be a result, so there is no answer that says "nothing done": the wrapper looks at the word for the CPU
itself, and calls only if the bits of `mask` are set. The upper bits of the answer are cut off.

A function that owns the argument gives it up at the end. If it has the only reference, the wrapper gives the array back to Lean's
allocator at once, with `lean_free_object`. `rcDec` would look at every slot for objects to release, which took five times as long as
the machine code; the slots of an array of `UInt8`, `UInt16` or `UInt32` hold none.

`Proofs/Replace/WordWrapperProof` says what it returns.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0

/-- The names as in `ArrayWrapper`. `result`: the type of the result. `least`: an array with fewer elements goes to the ordinary code
at once; measured, and the result does not depend on it. `mask`: the bits of the word for the CPU that the machine code needs. -/
structure WordWrapper extends ArrayWrapper where
  result : ScalarTy
  least : BitVec 64
  mask : BitVec 64
  deriving Repr, DecidableEq

/-- Lean's own function that gives the memory of one object back and does not look into it. -/
def rtFree : String := "lean_free_object"

/-- Variables: 0 argument, 1 number of elements, 2 the limit, 3 word for the CPU, 4 mask, 5 their common bits, 7 bytes of the slots,
8 result of the ordinary code, 9 answer, 10 its lower bits, 11 nothing. -/
def WordWrapper.body (w : WordWrapper) : Code :=
  let slow : Code := .call 8 (.scalar w.result) w.ordinary [0] (.ret 8)
  .call 1 size64 rtSize [0] <|
  .letLit 2 size64 (.word .usize w.least) <|
  .guard (.wordUlt .usize 1 2) slow <|
  .call 3 size64 w.cpuWord [] <|
  .letLit 4 size64 (.word .usize w.mask) <|
  .letOp 5 size64 (.band .usize) [3, 4] <|
  .guard (.wordEq .usize 5 4)
    (.letLit 6 size64 (.word .usize 3#64) <|
      .letOp 7 size64 (.shl .usize) [1, 6] <|
      .call 9 (.scalar .i64) w.entry [0, 7, 3] <|
      .letOp 10 (.scalar w.result) (.trunc .i64 w.result) [9] <|
      if w.owned then .guard (.isUniqueObj 0) (.call 11 .unit rtFree [0] (.ret 10)) (.rcDec 0 1 (.ret 10)) else .ret 10)
    slow

def wordWrapper (w : WordWrapper) : Decl :=
  { name := w.name, params := [{ id := 0, ty := .obj, borrow := !w.owned }], retTy := .scalar w.result, body := w.body }

/-- The types of what the wrapper calls and the runtime does not define. -/
def WordWrapper.sigs (w : WordWrapper) : List (String × List LNIRType × LNIRType) :=
  [(w.entry, [.obj, size64, size64], .scalar .i64), (w.cpuWord, [], size64), (w.ordinary, [.obj], .scalar w.result)] ++
    if w.owned then [(rtFree, [.obj], .unit)] else []

end LeanNative.Replace
