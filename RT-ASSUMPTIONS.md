# What the new theorem assumes about the C code

The theorem is `pipeline_emit_llvm_rt_from`. Its assumption about C is one structure, `RtLaws oracle Stops Safe Rel sig ext`, in
`LeanNative/Proofs/Lowering/RtLaws.lean`. It has 15 fields: field `ext` is law 1, and the other 14 are law 2.

`TRUSTED.md` is unchanged. **No entry there says what the LLVM evaluator gets as the answer to a declared call.** Every line below
is new in that sense. The column "Extends" names the entry whose trust it makes precise. Line numbers are those of `TRUSTED.md` at
this commit.

## Words used

- **`oracle f args mem`** is the answer of the C function `f`: a result and a new memory, or no answer.
- **`Rel phi h mem`**: memory `mem` holds the LNIR0 heap `h`, and `phi` gives the pointer of each address. It is a parameter. No `Rel`
  for the real bytes of `lean.h` is defined yet.
- **`Stops f args mem`**: the C function does not return: exit, panic, no memory. Undefined behaviour is not a stop.
  For arguments that C leaves undefined, `ext` must have no rule. Then LNIR0 has no run, and the theorem says nothing.
- **`Safe h`**: the counts of `h` say the same as those of C. For `lean.h`: every count is below `2^31`, and a cell that stands
  for a persistent object has a count of at least 2.
- **"obeys S"**: for each heap and memory in `Rel`, all related arguments of the right types with pointers to addresses that
  the heap has used, and each result that `S` allows, the oracle answers, or it does not answer and `Stops` holds. After an answer:
  - the new heap and memory are in `Rel`, and the C result stands for the LNIR0 result;
  - each old address keeps its pointer.

## Law 1: declared functions

| Field | Statement | Extends | Lost without it |
|---|---|---|---|
| `ext` | Each function `f` in the table `sig` obeys `ext f`, for the calls whose heap after the call is `Safe`. | `lean_native_rt_*`: lines 54-59 (each shim forwards its `lean.h` primitive). `lean_*`, `apply_*`, `l_*` of stock Lean: lines 21-23 (the Lean runtime). `__lnir_const_*`: the section on constant reads, line 204. | Every function that calls a declared function: 575 of the 601 accepted functions in the set of `Measure.lean`. |

This is one statement for all names, so it is only as true as the least true name in `sig`. `ext` is chosen by whoever applies the
theorem, and must be chosen so that the law is true:

| Function | What `ext` must say |
|---|---|
| `get_stdout`, `get_stderr` | It returns an object that is in the heap from the start. If the program replaces the stream (`set_stdout`), the law is false. |
| `__lnir_const_*` | The same: an object that is in the heap from the start. C creates some of them at the first read, so the start memory must be one in which they exist. |
| `apply_*` | It describes the code in the closure, also when that is a function of this module. This is a strong assumption. |
| `l_*` | It describes a function that stock Lean compiled. |
| `ptr_eq` | No rule for dead arguments. For live ones field `inj` gives the answer (`ptrEq_answer`). |
| `unbox` | No rule for a pointer. |
| functions that print | The law compares result and memory. It says nothing about the text. |
| exit, panic, no memory | `Stops` may hold of the call. |
| C undefined | No rule. |
| a count that passes `2^31` inside the call and comes back | No rule: `Safe` sees only the heap after the call. |

## Law 2: the calls that lowering inserts

"ABI entry" is the section "`lean.h` ABI forwarding shim", lines 35-98. "Proved body" means that the LLVM body of the shim is proved
in `RuntimeShimLLVMProofs` (lines 92-95), but over another memory relation, so that this proof does not give the field here.

| Field | Statement | Extends | Lost without it |
|---|---|---|---|
| `wf` | In each heap in `Rel`, object fields point below `nextAddr`, and no address is there twice. | None. A condition on `Rel`, not on C. | The proof for allocation and for calls: a new address could be one that an old field already names. |
| `inj` | Two live cells never have the same 64-bit pointer. | None. A condition on `Rel`. True if live C objects do not overlap: line 97, linked allocation. | `ptr_eq`: C could answer "equal" for two different objects. |
| `inc` | `inc` obeys `heapRcInc h v 1`, if the heap after it is `Safe`. | ABI entry, lines 54-59; line 98, positive counts only. | Every function with `rcInc`. |
| `dec` | `dec` obeys `heapRcDec h v 1`, with all cells that this frees, if the heap after it is `Safe`. | ABI entry; line 97, `lean_del_object`. | Every function with `rcDec`. |
| `get` | `ctor_get o i` gives object field `i` of a live cell. | ABI entry. | Every function that reads an object field. |
| `getScalar` | `ctor_get_uint8/16/32/64` gives the scalar field at that offset. | ABI entry. Proved body for `uint64`. | Every function that reads a scalar field. |
| `tag` | `obj_tag` gives the number of an immediate, or the tag of a live cell, as 32 bits. | ABI entry. | Every `cases` on an object. |
| `exclusive` | `is_exclusive_obj` gives 1 exactly if LNIR0 calls the object not shared. | Lines 89-91. Proved body. | In-place update: the test before a reuse. |
| `isScalar` | `is_scalar` gives 1 for an immediate and 0 for a live cell. | ABI entry. Proved body. | Every test "small number or pointer". |
| `box` | `box b` gives the immediate `b`, for `b < 2^63`. | ABI entry; `RangeShimSpec`, lines 62-67. Proved body. | Literals and words that become objects. |
| `unbox` | `unbox` of the immediate `n` gives `n`. Nothing for a pointer. | The same. | Reading a small number out of an object. |
| `box32`, `unbox32` | The same for 32-bit words. | ABI entry. Proved body. | `UInt32` and `Char` stored as objects. |
| `ctor` | `alloc_ctor` or `reuse_or_alloc_ctor`, followed by its `ctor_set*` calls, does what `heapAlloc` or `heapReuse` does. Only for a tag below 245, fewer than 256 object fields, fewer than 1024 scalar bytes, aligned, and `Safe` after it. | ABI entry; `SetterSpec`, lines 82-86, for the setters; line 97, linked allocation. | Every function that builds or reuses an object. |

The law `ctor` speaks of the calls together because the memory between them holds a half-filled object that no LNIR0 heap has.
`reuse_or_alloc_ctor` compares byte sizes and `heapReuse` compares shapes. The law allows both: a new address may get the old pointer,
because the old cell is dead.

## A finding: frozen counts

This was not in the design that you read. **Without `Safe` the laws would be false for the real C code.**

- `lean.h` never changes the count of a persistent object, and `is_exclusive_obj` always answers 0 for it. `lean_get_stdout()` returns
  such an object: I checked this with a C test. Constants are marked persistent too; I know this from the runtime's design and
  did not test it.
- LNIR0 has no such objects. After enough `rcDec`, it calls each cell exclusive. The two then disagree.
- `RtModel.no_laws_with_frozen_count` proves it: with `Safe := True`, `Rel` can hold for no heap with a live cell at such a pointer.

**The repair** is the parameter `Safe`. The laws say nothing about a step that leaves `Safe`, and the theorem has one more premise:

- **`Keeps Safe prog env h body`**: the LNIR0 run of the *optimized* function stays in `Safe` heaps. This is an assumption about
  the program, not about C. It does not follow from the run before optimization, and no check decides it. `RtWitness.say_keeps`
  proves it for the witness; `RtWitness.rejects_count` shows a run that breaks it.
- The count that a persistent object has in the LNIR0 start heap is free. A caller can start with a large one.
- **Lost without it:** the theorem for functions that reach a stream or a constant, because the laws are false for them. That is
  29 of the 69 accepted functions in the count `optimized` (RESULT.md defines it).

**The other way**, which I did not take because it changes the trusted LNIR0 semantics: a kind of cell whose count does not move. Then
`Keeps` would be needed only for the limit `2^31`.

## Can the laws hold together?

Yes, for a model, by checked theorems. `RtWitness.say_laws` proves **all** fields with `Stops := False`, `Safe := Counts` and one
concrete `Rel`. `RtWitness.say_mem` shows that this `Rel` holds for a heap with two streams and two strings. `Counts` limits
the heap to `2^60` addresses, each count to `2^31`, and keeps the count of the two streams at 2 or more.

- With `Safe := True` no oracle can do this without a stop, because memory is finite (`RtModel.no_laws_without_stop`).
- The memory of the model is an encoding of the heap, not the layout of `lean.h`. So this shows that the laws do not contradict each
  other. It does not show that the C code meets them.

## What was assumed before and still is

`RuntimeLawsFrom`: `ExtDeadOn`, `ExtRenameOn`, `ExtNorm`, `ObjExt`, `NatShimSpec`, `RangeShimSpec` and `SetterSpec`, lines 60-86. The optimizer theorem
needs them. They speak only about `ext`, so none of them says what an emitted `call` does.
