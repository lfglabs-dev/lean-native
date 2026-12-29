# The map entries for the theorems about calls of the runtime

Nothing here is in the branch `runtime-calls`. The change is one commit, `runtime-calls-map`, on top of it. It is in the
bundle, and also as `map.patch`. On that branch `proof_map.py --check` passes, and `--check-premises` passes with 681
premises (604 without the commit). `--check-premises` ran for the package `main` only.

**To apply it:** take the branch. If the base has moved, take from the patch only `map.json` and `proof_map.py`. Then write
`docs/proof-continuity-map.md`, the pin `TREE` in `report.py`, `observatory/` and `site/` again. Do not merge those by hand.

**TRUSTED.md: no change proposed.** No trusted code changes. One document that TRUSTED.md names does change: five new lines, and one sentence corrected, in
`SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`. So `TRUSTED_SIZE.md` counts 5 lines more. I read what TRUSTED.md says about that card, and it stays true.

## Which laws are true for the C code

I compared each field of `RtLaws` with `lean.h` and `runtime/lean_native_rt.c` by reading. **None of them is proved for the C
code; all are assumed.** "Admits" means the arguments and heaps for which the law makes a claim.

`Rel` relates a heap to a memory. `Safe` is the set of heaps in which LNIR0 and C count alike. No `Rel` is defined for the C
runtime, so each condition on `Rel` is a duty for whoever defines it. Nobody has shown that such a `Rel` exists.

### Three laws were false for some argument, and are repaired

| law | argument for which it was false | repair |
|---|---|---|
| `get`, `getScalar` | An object that is not a constructor object. For an array with one element, LNIR0 reads the element as field 0; `lean_ctor_get(o, 0)` reads the word at byte 8, which is the size. Theorem `param_read`. | The law asks for `CtorObj` (tag below 244). The theorems ask for `ReadsCtors` on the run, or `readsOK` decides it. |
| `ctor` | Tag 244. `LeanMaxCtorTag` is 243, and 244 is `LeanPromise`. | The law asks for `tag < 244`, and `rtEmitOK` refuses the tag 244. |
| `ctor` with a slot to reuse | An array with one owner. LNIR0 can keep its address. `reuse_or_alloc_ctor` reuses only tags up to 243, so C frees the array and allocates. Theorem `array_reuse`. | The slot must be a scalar or a constructor object. |

The old theorems were not false. No `Rel` that represents such heaps could meet the old laws, so the theorems said nothing about them.

The compiler itself still accepts the tag 244: `LLVMLower.lean` refuses tags from 245. I did not change it. That is a separate
decision about the compiler.

### Laws that are true only under a condition on `Rel`, `Safe`, `ext` or the target

| law | false for | condition that repairs it | where the condition is |
|---|---|---|---|
| `inc`, `dec` | A persistent object: C never changes its count. A count that passes the limit: C then keeps the object for ever. | The heap after the call is in `Safe`, for example `CountsAgree`. | in the law |
| `dec` | An object whose release runs code that the heap does not have: external object, promise, task, thunk. | `Rel` admits no heap in which that can happen. | **not in the law**; duty of `Rel` |
| `exclusive`, and `ctor` with a slot to reuse | An object shared between threads with one reference, and a persistent object to which the heap gives count 1. C does not take either as exclusive; LNIR0 does. | `Rel` admits no shared object, and gives a persistent object a count of 2 or more. | **not in the law**; duty of `Rel` |
| `ctor` | A heap after it that is outside `Safe`; 256 or more object fields; 1024 or more bytes of scalar fields; no memory. | Bounds and `Safe` in the law; `Stops` for no memory. | in the law |
| `box` | Numbers from 2^63. | `b.toNat < 2 ^ 63` | in the law |
| `unbox` | A pointer. | The argument is a scalar. | in the law |
| `box32`, `unbox32` | A target with 32-bit pointers. | A target with 64-bit pointers. | duty of `Rel`: pointers in the model have 64 bits |
| `ext` | A call that C leaves undefined and `ext` allows. | `ext` has no rule for such a call. | duty of `ext` |
| `ext` | A C function whose result depends on something outside the memory: clock, input, another thread. | That state is in the memory, or the function is not in `sig`. | duty of the oracle |
| `ext` | A function that marks an object as shared between threads. | It is not in `sig`, if `Rel` has no such object. | duty of `sig` |
| `ext` | A function that returns a persistent object (`get_stdout`, a constant) when its count in the heap is 1. | The heap after the call is in `Safe`. | in the law |

`Stops` may mean only that the C function does not return: exit, panic, no memory. It must not stand for undefined behaviour.

### Laws for which I found no false argument

- `tag`: also for a scalar, where both sides give the low 32 bits of the number.
- `isScalar`.
- `wf` and `inj` are not about C functions. They are what `Rel` must give: two live cells never share a pointer.

### Assumed laws of declared functions, for `pipeline_emit_llvm_rt_counts` only

- `ExtRaises` (the bounds in `grow`): false for **each** bound for a function that returns a persistent object (`get_stdout`,
  `get_stderr`, the constants). For a write to a shared array and for `mk_array` no bound holds for all arguments. Repair: give these functions
  no bound; `countsOK` then refuses the call. The 39 bounds in `MeasureRuntimeCalls.lean` were read in C: 1 for `nat_mod`,
  `array_get`, `array_fget` and `array_get_borrowed`, 0 for the others.
- `ExtTags`: no declared function turns a live constructor object into another kind of object. I know of no function that does. Assumed.

## What the change adds

- Theorems at the edge `heap`: two general ones (`pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`), two instances
  (`RtWitness.say_emitted`, `RtWitness.pair_emitted`) and two refutations (`param_read`, `array_reuse`).
- `proof_map.py` learns the new structure, types, result shapes and two closed premises. It now also unfolds an abbreviation
  before it looks for a structure, so that `RtLaws` is read field by field and not as one premise. No check gets weaker: I
  changed one premise and removed another in the data, and the check failed on both.
- Left out: `loop_leaves` and `inc_leaves`, because their premise on `Safe` would need a law of its own; and the lemmas
  `keeps_of_countsOK` and `reads_of_readsOK`, which the general theorem uses. `loop_leaves` and the two lemmas are named in the sentences.

## Entries

Copied by a script from `map.json` on the branch `runtime-calls-map`.

### `laws`: 18 new

```json
{
 "rt-emit-ok": {
  "by": "nobody",
  "states": "`rtEmitOK`: selection keeps each function of the set `T`; the optimized body of each is in the fragment `rtCode` (words, objects, reference counts, allocation, join points, `cases`, calls of functions in `T` and of declared functions with exactly the types in the table `sig`); no function of the module has a name of the table or one that begins with `lean_native_rt_`; and the module is emitted. `MeasureRuntimeCalls.lean` evaluates it on request; no build does."
 },
 "counts-ok": {
  "by": "nobody",
  "states": "`countsOK`: the table `W` bounds, for each function in it, how often a run raises the count of one object. A loop or a recursion that raises a count in its rounds is refused, and so is a call of a declared function without a bound in `grow`. `MeasureRuntimeCalls.lean` evaluates it on request; no build does."
 },
 "reads-ok": {
  "by": "nobody",
  "states": "`readsOK`: the functions in `W` read fields only of a variable that a `cases` or an allocation before shows to be a constructor object, and reuse no other. A function that reads a field of a parameter without a `cases` is refused. `MeasureRuntimeCalls.lean` evaluates it on request; no build does."
 },
 "rt-rel": {
  "by": "nobody",
  "states": "What the relation `Rel` between heap and memory must give: all pointers in the heap are below the next free address, no address has two cells, and two live cells never have the same 64-bit pointer. `Rel` is a parameter of the theorem. It is defined for the model of the witnesses only, not for the objects of the C runtime."
 },
 "rt-start": {
  "by": "nobody",
  "states": "The memory at entry represents the heap at entry, in the sense of `Rel`."
 },
 "rt-ext": {
  "by": "runtime law",
  "states": "Each declared function in the table `sig` does to the bytes what its LNIR0 meaning `ext` does to the heap, or it does not return and `Stops` says so; the heap after it is in `Safe`. Assumed for each such function. The answer is a function of the name, the arguments and the memory: a C function that depends on something else (clock, input, another thread) has no such oracle, unless that state is in the memory. False for a call that C leaves undefined and `ext` allows, and for a function that makes an object shared between threads if `Rel` has no such object."
 },
 "rt-counts": {
  "by": "runtime law",
  "states": "`lean_native_rt_inc` and `lean_native_rt_dec` change the count, and free cells, as LNIR0 does, if the heap after is in `Safe`. Without `Safe` false: C does not change the count of a persistent object, and a count that reaches 2^31 changes its meaning. False too if a release runs code that the heap does not have: an external object, a promise, a task or a thunk. So `Rel` must admit no heap in which that can happen."
 },
 "rt-read": {
  "by": "runtime law",
  "states": "`lean_native_rt_ctor_get` and the getters of scalar fields return the field that LNIR0 reads, if the argument is a live **constructor object** (tag below 244) that has this field. For another kind of object it would be false: the first word of an array is its size (`param_read`)."
 },
 "rt-tag": {
  "by": "runtime law",
  "states": "`lean_native_rt_obj_tag` returns the tag of a live object, and the low 32 bits of the number in a scalar."
 },
 "rt-exclusive": {
  "by": "runtime law",
  "states": "`lean_native_rt_is_exclusive_obj` returns 1 exactly for a live object with count 1 in the heap. False for an object that is shared between threads and has the count 1, where C returns 0, and for a persistent object to which the heap gives the count 1. So `Rel` must admit neither. This law does not ask for `Safe`."
 },
 "rt-box": {
  "by": "runtime law",
  "states": "`lean_native_rt_is_scalar`, `_box`, `_unbox`, `_box_uint32` and `_unbox_uint32` do what LNIR0 does: `_box` for numbers below 2^63, both `_unbox` for scalars only. For a target with 64-bit pointers; on another the last two are false."
 },
 "rt-ctor": {
  "by": "runtime law",
  "states": "The calls that make one constructor object (`lean_native_rt_alloc_ctor` or `_reuse_or_alloc_ctor`, then the setters of its fields), taken together, do what the LNIR0 allocation does: tag below 244, fewer than 256 object fields, fewer than 1024 bytes of scalar fields without padding, the heap after in `Safe`, and memory or a stop. The slot to reuse must be a scalar or a constructor object: for an array with one owner LNIR0 can keep the address, and C frees the array and allocates (`array_reuse`)."
 },
 "args-rel": {
  "by": "nobody",
  "states": "The caller passes each argument as the LLVM value of its type: a normalized word, or the pointer that the address map gives to the object. Each address among the arguments is below the next free one."
 },
 "rt-keeps": {
  "by": "nobody",
  "states": "`Keeps`: every heap in the run of the **optimized** function is in `Safe`, where the counts of LNIR0 and of C say the same. `keeps_of_countsOK` proves it for `CountsAgree` from the premises of `pipeline_emit_llvm_rt_counts`; in `pipeline_emit_llvm_rt_from` it is a premise."
 },
 "rt-reads": {
  "by": "nobody",
  "states": "`ReadsCtors`: the run of the **optimized** function reads fields of constructor objects only, and reuses no other object. `reads_of_readsOK` proves it from the check `readsOK` and the law `rt-tags`; in `pipeline_emit_llvm_rt_from` it is a premise."
 },
 "counts-room": {
  "by": "nobody",
  "states": "The heap at entry has room for the counts. `P` is a set of addresses below the next free one that contains each persistent object, and no argument and no object outside `P` points into it. Every count outside `P` plus the bound `w` is below 2^31, every count is below 2^31, and that of a persistent object is at least 2. So nothing is said about a function that is given a persistent object, as a string literal is."
 },
 "rt-raises": {
  "by": "runtime law",
  "states": "`ExtRaises`: a declared function with the bound `w` in `grow`, called with arguments that do not reach `P`, leaves `P` alone, raises each other count by at most `w`, and gives a new object a count of at most `w + 1`. Assumed. False for each `w` for a function that returns a persistent object (`get_stdout`, `get_stderr`, the constants), and without a bound for all arguments for a function that copies a shared array, or fills one with an object."
 },
 "rt-tags": {
  "by": "runtime law",
  "states": "`ExtTags`: a declared function turns no live constructor object into an object of another kind. A new object has a new address in LNIR0, so memory that C uses again does not break this. Assumed."
 }
}
```

### `trust`: 3 new rows, after `runtime-bytes`

```json
[
 {
  "id": "runtime-calls",
  "statement": "The functions of the runtime that emitted code calls do to the bytes what LNIR0 does to the heap (`RtLaws`), for one relation `Rel` between heap and memory that also holds at entry.",
  "where": "`heap`: `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts`.",
  "if_false": "Crash, or a wrong result.",
  "today": "**Assumed.** The laws were compared with `lean.h` and `lean_native_rt.c` by reading, for every argument that they admit. This found three that were false for some argument, and they now ask for more (see the laws `rt-read` and `rt-ctor`). All laws are proved only for the model of the witnesses. No relation `Rel` is defined for the objects of the C runtime, so nobody has shown that one exists. The compiler accepts a constructor tag 244, which C takes for a promise; the check `rtEmitOK` refuses it.",
  "close": "Define `Rel` for the objects of `lean.h`, and prove the laws of the small functions from the parsed bitcode, as `parsed_obj_shims` does for a fixed text. The law of the other declared functions (`rt-ext`) stays.",
  "effort": "L",
  "laws": [
   "rt-rel",
   "rt-start",
   "rt-ext",
   "rt-counts",
   "rt-read",
   "rt-tag",
   "rt-exclusive",
   "rt-box",
   "rt-ctor"
  ]
 },
 {
  "id": "counts-agree",
  "statement": "In the run of the optimized function no count reaches 2^31, and no persistent object loses its second reference in the model (`CountsAgree`). There LNIR0 and C count alike.",
  "where": "`heap`: functions that call the runtime.",
  "if_false": "The theorems say nothing about the run. C never frees a persistent object, and it keeps an object whose count has passed the limit. No wrong output from this is known.",
  "today": "`countsOK` decides a bound, and `keeps_of_countsOK` proves the condition from it, if the heap at entry has room and no persistent object is reached. Of the 69 functions reached from `main` in the optimized modules that pass `rtEmitOK`, 0 pass `countsOK` if no declared function has a bound, and 11 with bounds for 39 declared functions. **These bounds are read in the C code, not proved.** 50 of the 69 raise a count in a loop or a recursion, and for such code no room at entry is enough (`loop_leaves`).",
  "close": "For persistent objects and loops: a semantics of LNIR0 in which a count can stop at a limit, or a bound from the size of the data.",
  "effort": "L",
  "laws": [
   "rt-keeps",
   "counts-room",
   "rt-raises"
  ]
 },
 {
  "id": "object-kinds",
  "statement": "Compiled code reads fields of constructor objects only, and reuses no other object. LNIR0 has one type for all objects, so its code does not say this.",
  "where": "`heap`: functions that call the runtime.",
  "if_false": "Wrong result or crash: the first word of an array would be read as an object.",
  "today": "`readsOK` decides it where a `cases` or an allocation comes before the read. 18 of the 69 functions pass. For the others it follows from the types of the Lean source, which no theorem here uses.",
  "close": "Carry the types of the source, or the kind of each parameter, into LNIR0, or into a certificate that a checker reads.",
  "effort": "M",
  "laws": [
   "rt-reads",
   "rt-tags"
  ]
 }
]
```

### `trust`: changed fields of rows that exist

```json
{
 "program-conditions": {
  "today": "Evaluated in the kernel for `SipRound` and `inc64`. For other programs `Measure.lean` evaluates them, by compiled code and on request. `MeasureRuntimeCalls.lean` does it for `rtEmitOK`, `countsOK` and `readsOK`. Result for 24 programs: see the measure below.",
  "laws": [
   "part-closed",
   "part-checked",
   "prog-in-fragment",
   "prog-sim-frag",
   "mangle-inj",
   "names-nodup",
   "pipe-own-ok",
   "pipe-lower-ok",
   "pipe-emit-ok",
   "opt-lower-ok",
   "opt-emit-ok",
   "lower-frag",
   "reachable-guard",
   "wide-sigs",
   "well-formed",
   "par-names",
   "callee-shape",
   "rt-emit-ok",
   "counts-ok",
   "reads-ok"
  ]
 },
 "entry-values": {
  "laws": [
   "inputs-conform",
   "adm",
   "adm-start",
   "adm-start-from",
   "args-ll",
   "args-norm",
   "mem-rel",
   "args-words",
   "state-rel",
   "par-given",
   "start-address",
   "shim-cell",
   "args-rel"
  ]
 },
 "runtime-bytes": {
  "where": "`heap`: the theorems with `HeapMem`. For the two theorems about calls of the runtime see `runtime-calls`."
 }
}
```

### `not_covered`: the whole lists of `lower` and `heap`

```json
{
 "lower": [
  "Scalar functions with calls and join points only. No recursion, no closures. Objects: see `heap`.",
  "A function that calls a runtime function, so also each function that itself prints: the theorems here admit such a function elsewhere in the module, not in what the lowered function reaches. `pipeline_emit_llvm_rt_from` at `heap` is about these functions, under assumed laws of the runtime.",
  "No build says which functions are in the fragment. `Measure.lean` does: few are.",
  "The meaning of the LLVM tree is `LLVMAst.execFn`, a model of this project, not a semantics of LLVM made by others."
 ],
 "heap": [
  "The theorems that define the bytes (`HeapMem`) are about constructor objects with 8-byte fields. Arrays, strings, closures, big `Nat`s and tasks have no theorem about their bytes. The two theorems for calls of the runtime take the relation to the bytes as a parameter, and none is defined for the C runtime.",
  "The modelled runtime (`ParsedObjRuntime`) is a fixed text. It is not compared with the runtime bitcode of a build.",
  "For functions that call the runtime: one that is given a persistent object, that calls a function which returns one (`get_stdout`, a constant), or that raises a count in a loop or a recursion. `pipeline_emit_llvm_rt_counts` does not apply to these, and `pipeline_emit_llvm_rt_from` then has the condition `Keeps` on the run.",
  "Objects that are shared between threads."
 ]
}
```

### `edges`: new or changed theorem rows

```json
{
 "lower": [],
 "heap": [
  {
   "name": "LeanNative.Proofs.Continuity.pipeline_emit_llvm_rt_from",
   "role": "general",
   "note": "From LNIR0 to the text, for functions that call the runtime, under the laws for each function that they call. For any relation `Rel` between heap and memory that meets the laws; none is defined for the C runtime. `Keeps` and `ReadsCtors` are conditions on the run of the optimized function."
  },
  {
   "name": "LeanNative.Proofs.Continuity.pipeline_emit_llvm_rt_counts",
   "role": "general",
   "note": "The same with the decided checks `countsOK` and `readsOK` in place of these two conditions, and with the laws `ExtRaises` and `ExtTags`. For functions that are given no persistent object."
  },
  {
   "name": "LeanNative.Proofs.Continuity.RtWitness.say_emitted",
   "role": "instance",
   "note": "`pipeline_emit_llvm_rt_from` applied to a function that calls `get_stdout` and `string_append`, with a model of the runtime for which all laws are proved. It says nothing about the C runtime."
  },
  {
   "name": "LeanNative.Proofs.Continuity.RtWitness.pair_emitted",
   "role": "instance",
   "note": "`pipeline_emit_llvm_rt_counts` applied to a function that appends two strings, takes a second reference and allocates, with the same model. The run may stop where the memory of the model is full."
  },
  {
   "name": "LeanNative.Proofs.Lowering.RtSim.param_read",
   "role": "refutation",
   "note": "A function that reads the first field of a parameter has a run that reads the first element of an array, so the condition `ReadsCtors` does not hold for each run."
  },
  {
   "name": "LeanNative.Proofs.Lowering.RtSim.array_reuse",
   "role": "refutation",
   "note": "LNIR0 can reuse the cell of an array for a constructor object and keep the address. C frees the array and allocates."
  }
 ],
 "print": [
  {
   "name": "LeanNative.Proofs.Continuity.pipeline_emit_llvm_sim_fn_from",
   "role": "support",
   "note": "The same with the weaker laws, so also for a function in a module that prints. Not for a function that itself prints: `pipeline_emit_llvm_rt_from` at `heap` is for these."
  }
 ]
}
```

### `result_shapes`: 8 new

```json
{
 "LeanNative.Proofs.Continuity.RunsTo": {
  "says": "The emitted function runs from the given memory, with the calls that it makes named in order. For all large fuels it ends with a result that the last argument accepts, or it stops at a call from which the C function does not return.",
  "package": "main",
  "is": "fun ll oracle Stops fn args mem globals G => ∃ entry rest σ, fn.blocks = entry :: rest ∧ LeanNative.Backend.LLVMAst.bindArgs { globals := globals, mem := mem } fn.params args = some σ ∧ LeanNative.Proofs.Lowering.RtSim.Ends ll oracle Stops fn σ entry G"
 },
 "LeanNative.Proofs.Lowering.RtSim.Ends": {
  "says": "A block of the function runs to a result that is accepted, or stops as above.",
  "package": "main",
  "is": "fun mod_ oracle Stops fn σ b G => LeanNative.Proofs.Lowering.RtSim.Runs oracle Stops (fun o N k => LeanNative.Backend.LLVMAst.execBlockBy (LeanNative.Proofs.Lowering.RtSim.Calls mod_ o N) fn k σ b) LeanNative.Proofs.Lowering.RtSim.stopped G"
 },
 "LeanNative.Proofs.Lowering.RtSim.Runs": {
  "says": "All calls have an answer and the result is accepted, or the run stops at its first call without an answer, and `Stops` holds of that call.",
  "package": "main",
  "is": "fun {α} oracle Stops run stop G => ∃ T, (∃ out, LeanNative.Proofs.Lowering.RtSim.Makes oracle run stop T out ∧ LeanNative.Proofs.Lowering.RtSim.Answered oracle T ∧ G out) ∨ LeanNative.Proofs.Lowering.RtSim.Makes oracle run stop T stop ∧ LeanNative.Proofs.Lowering.RtSim.StopsIn oracle Stops T"
 },
 "LeanNative.Proofs.Lowering.RtSim.Makes": {
  "says": "For all large fuels the run makes exactly these calls, in this order, and has this result.",
  "package": "main",
  "is": "fun {α} oracle run stop T out => ∃ K, ∀ (o : LeanNative.Proofs.Lowering.ObjRel.Oracle) (N k : Nat), K ≤ N → K ≤ k → (LeanNative.Proofs.Lowering.RtSim.Agree oracle o T → run o N k = out) ∧ ∀ (T1 : List LeanNative.Proofs.Lowering.RtSim.CallAt) (c : LeanNative.Proofs.Lowering.RtSim.CallAt) (T2 : List LeanNative.Proofs.Lowering.RtSim.CallAt), T = T1 ++ c :: T2 → LeanNative.Proofs.Lowering.RtSim.Agree oracle o T1 → LeanNative.Proofs.Lowering.RtSim.ask o c = none → run o N k = stop"
 },
 "LeanNative.Proofs.Lowering.RtSim.Answered": {
  "says": "The oracle has an answer to each of the calls.",
  "package": "main",
  "is": "fun oracle T => ∀ (c : LeanNative.Proofs.Lowering.RtSim.CallAt), c ∈ T → (LeanNative.Proofs.Lowering.RtSim.ask oracle c).isSome = true"
 },
 "LeanNative.Proofs.Lowering.RtSim.StopsIn": {
  "says": "The last call is the first one without an answer, and `Stops` holds of it.",
  "package": "main",
  "is": "fun oracle Stops T => ∃ T0 c, T = T0 ++ [c] ∧ LeanNative.Proofs.Lowering.RtSim.Answered oracle T0 ∧ LeanNative.Proofs.Lowering.RtSim.ask oracle c = none ∧ Stops c.fst c.snd.fst c.snd.snd"
 },
 "LeanNative.Proofs.Lowering.RtSim.Good": {
  "says": "The function returns a value that the LNIR0 result allows, and the memory after it represents the heap of that result.",
  "package": "main",
  "is": "fun Rel ret φ h Q out => ∃ lv m v h' φ', out = LeanNative.Backend.LLVMAst.CalleeRes.returned (some lv) m ∧ Q v h' ∧ LeanNative.Proofs.Lowering.RtSim.After Rel φ h φ' h' m ∧ LeanNative.Proofs.Lowering.ObjRel.VRel φ' ret v lv ∧ ∀ (a : LeanNative.IR.Addr), v = LeanNative.Semantics.Val.ptr a → a < h'.nextAddr"
 },
 "LeanNative.Proofs.Lowering.RtSim.After": {
  "says": "The memory after represents the heap after, and each address that was given out before keeps its pointer.",
  "package": "main",
  "is": "∀ {Rel : LeanNative.Proofs.Lowering.RtSim.MemRel} {φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap} {h : LeanNative.Semantics.Heap} {φ' : LeanNative.Proofs.Lowering.ObjRel.AddrMap} {h' : LeanNative.Semantics.Heap} {m' : LeanNative.Backend.TargetIR.ByteMem}, Rel φ' h' m' → h.nextAddr ≤ h'.nextAddr → (∀ (b : LeanNative.IR.Addr), b < h.nextAddr → φ' b = φ b) → LeanNative.Proofs.Lowering.RtSim.After Rel φ h φ' h' m'"
 }
}
```

### `intro` and `measure`: new or changed lines

```json
{
 "intro": [
  "  Where a theorem asks for a structure of `BUNDLES` (`RuntimeLawsFrom`, `RtLawsOn`), each field of it is read as a premise of its own."
 ],
 "measure": [
  "Functions that call the runtime have two theorems at `heap`: `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts`. Another command evaluates their conditions,",
  "in the same 24 programs:",
  "lake env lean --run verification/continuity/MeasureRuntimeCalls.lean benchmarks/ordinary/programs/*.lean",
  "| functions | number | `rtEmitOK` | and `countsOK`, no declared function has a bound | and `countsOK`, with bounds read in C | and `readsOK` | all three, with these bounds |",
  "|---|---|---|---|---|---|---|",
  "| native | 671 | 601 | 26 | 78 | 160 | 44 |",
  "| reached from `main` in the source | 198 | 192 | 13 | 30 | 42 | 24 |",
  "| reached from `main` in the module before optimization | 171 | 167 | 7 | 20 | 34 | 16 |",
  "| **reached from `main` in the optimized module** | **71** | **69** | **0** | **11** | **18** | **9** |",
  "Each function that passes `rtEmitOK` is in a module that passes `callsLawful` with the names that `MeasureRuntimeCalls.lean` admits. This list is longer than that of `Measure.lean`: only `unbox`, `unbox_uint32`, `ptr_eq` and `st_ref_ptr_eq` are refused, so the constants of `lean_obj_once`, for which the laws are false, are not found here. These are the conditions that a program decides. The laws of the runtime (`runtime-calls`), the bounds, and the",
  "conditions at entry are assumed for each function. No relation between heap and memory is defined for the C runtime, so these numbers do not say that a theorem applies to a linked program.",
  "- Calls of the runtime in the theorems of `heap` with `HeapMem`. They admit a call only to a native function that uses words alone. So the table",
  "  of ownership does not help there: a function that calls the runtime is refused whatever the table says. The two theorems for such calls do not use the table."
 ]
}
```

### `theorems`: 6 new

```json
{
 "LeanNative.Proofs.Continuity.pipeline_emit_llvm_rt_from": {
  "file": "LeanNative/Proofs/Continuity/RtEmit.lean",
  "package": "main",
  "premises": [
   {
    "name": "rename",
    "type": "LeanNative.Proofs.Passes.DeadRel.ExtRenameFrom A ext N",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-rename-from"
   },
   {
    "name": "dead",
    "type": "LeanNative.Proofs.Passes.DeadRel.ExtDeadOnFrom A ext N",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-dead-from"
   },
   {
    "name": "calls",
    "type": "LeanNative.Proofs.Passes.PipelineUp.callsLawful A raw",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "calls-in"
   },
   {
    "name": "norm",
    "type": "∀ (m : LeanNative.IR.LNIR0.Module), LeanNative.Proofs.Passes.ValNorm.ExtNorm (LeanNative.Proofs.Passes.ModRefines.progOf ext m)",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-norm"
   },
   {
    "name": "setter",
    "type": "LeanNative.Proofs.Passes.ScalarSetter.SetterSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "setter"
   },
   {
    "name": "nat",
    "type": "LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "nat-shim"
   },
   {
    "name": "range",
    "type": "LeanNative.Proofs.Passes.RangeSpecRules.RangeShimSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "range-shim"
   },
   {
    "name": "objects",
    "type": "LeanNative.Proofs.Passes.ObjTypes.ObjExt raw.externSigs ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "obj-ext"
   },
   {
    "name": "hOK",
    "type": "LeanNative.Proofs.Continuity.rtEmitOK filePath raw fb T sig arch = true",
    "in": "",
    "law": "rt-emit-ok"
   },
   {
    "name": "wf",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem), Rel φ h m → LeanNative.Proofs.Lowering.ObjRel.PtrsBelow h ∧ LeanNative.Proofs.Passes.HeapRename.KeysNodup h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-rel"
   },
   {
    "name": "inj",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem), Rel φ h m → LeanNative.Proofs.Lowering.RtSim.LiveInj φ h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-rel"
   },
   {
    "name": "ext",
    "type": "∀ (f : String) (ltys : List LeanNative.Backend.LLVMAst.LLVMType) (rty : LeanNative.IR.LNIRType), LeanNative.Proofs.Continuity.rtTable sig f = some (ltys, rty) → LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel f ltys rty fun vs h Q => ext✝ f vs h Q ∧ ∀ (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), Q v h' → Safe h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-ext"
   },
   {
    "name": "inc",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_inc\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] LeanNative.IR.LNIRType.unit fun vs h Q => ∃ v h', vs = [v] ∧ LeanNative.Semantics.heapRcInc h v 1 = some h' ∧ Safe h' ∧ Q LeanNative.Semantics.Val.unit h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-counts"
   },
   {
    "name": "dec",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_dec\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] LeanNative.IR.LNIRType.unit fun vs h Q => ∃ v h', vs = [v] ∧ LeanNative.Semantics.heapRcDec h v 1 = some h' ∧ Safe h' ∧ Q LeanNative.Semantics.Val.unit h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-counts"
   },
   {
    "name": "get",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_ctor_get\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ o i v, vs = [o, LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i32 i] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h o ∧ LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.projObj i.toNat) [o] h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-read"
   },
   {
    "name": "getScalar",
    "type": "∀ (s : LeanNative.IR.ScalarTy) (sym : String) (w : LeanNative.Backend.TargetIR.IntWidth), LeanNative.Backend.LLVMLower.ctorGetScalarShim? s = some (sym, w) → LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel sym [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] (LeanNative.IR.LNIRType.scalar s) fun vs h Q => ∃ o i v, vs = [o, LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i32 i] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h o ∧ LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.projScalar i.toNat s) [o] h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-read"
   },
   {
    "name": "tag",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_obj_tag\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i32) fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp LeanNative.IR.LNIR0.PrimOp.ctorTag vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-tag"
   },
   {
    "name": "exclusive",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_is_exclusive_obj\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i8) fun vs h Q => ∃ v b, vs = [v] ∧ LeanNative.Semantics.evalPrimOp LeanNative.IR.LNIR0.PrimOp.isShared [v] h = some (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 b) ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 (b ^^^ 1#64)) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-exclusive"
   },
   {
    "name": "isScalar",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_is_scalar\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i8) fun vs h Q => (∃ n, vs = [LeanNative.Semantics.Val.imm n] ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 1#64) h) ∨ ∃ a, vs = [LeanNative.Semantics.Val.ptr a] ∧ h.isLive a = true ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 0#64) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "box",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_box\" [LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i64] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ b, vs = [LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (LeanNative.Semantics.Val.imm b.toNat) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "unbox",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_unbox\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i64) fun vs h Q => ∃ n, vs = [LeanNative.Semantics.Val.imm n] ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i64 (BitVec.ofNat 64 n)) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "box32",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_box_uint32\" [LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.box LeanNative.IR.ScalarTy.i32) vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "unbox32",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_unbox_uint32\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i32) fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.unbox LeanNative.IR.ScalarTy.i32) vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "ctor",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem) (slot? : Option (LeanNative.Semantics.Val × LeanNative.Backend.LLVMAst.LLVMVal)) (tag : Nat) (objs : List LeanNative.Semantics.Val) (lvs : List LeanNative.Backend.LLVMAst.LLVMVal) (scs : List (LeanNative.IR.ScalarTy × BitVec 64)) (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), Rel φ h m → tag < 244 → objs.length < 256 → LeanNative.Proofs.Lowering.ObjRel.scBytes scs < 1024 → (∀ (x : LeanNative.IR.ScalarTy × BitVec 64), x ∈ scs → (LeanNative.Backend.LLVMLower.ctorSetScalarShim? x.fst).isSome = true) → LeanNative.Proofs.Lowering.ObjRel.scAligned (objs.length * 8) (List.map (fun x => x.fst) scs) = true → LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => LeanNative.IR.LNIRType.obj) objs) objs lvs → LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr objs → (∀ (s : LeanNative.Semantics.Val × LeanNative.Backend.LLVMAst.LLVMVal), s ∈ slot? → LeanNative.Proofs.Lowering.ObjRel.ValRel φ s.fst s.snd ∧ LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr [s.fst] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h s.fst) → LeanNative.Proofs.Lowering.RtSim.ctorSem h (Option.map (fun x => x.fst) slot?) tag objs scs = some (v, h') → Safe h' → LeanNative.Proofs.Lowering.RtSim.Answers oracle Stops (LeanNative.Proofs.Lowering.RtSim.ctorFirst (Option.map (fun x => x.snd) slot?) tag objs.length (LeanNative.Proofs.Lowering.ObjRel.scBytes scs)).fst (LeanNative.Proofs.Lowering.RtSim.ctorFirst (Option.map (fun x => x.snd) slot?) tag objs.length (LeanNative.Proofs.Lowering.ObjRel.scBytes scs)).snd m fun er => ∃ p, er.dst = some (LeanNative.Backend.LLVMAst.LLVMVal.ptr p) ∧ LeanNative.Proofs.Lowering.RtSim.CallsThen oracle Stops (LeanNative.Proofs.Lowering.RtSim.ctorWrites p lvs scs) er.mem fun m' => ∃ φ', LeanNative.Proofs.Lowering.RtSim.After Rel φ h φ' h' m' ∧ (∀ (a : LeanNative.IR.Addr), v = LeanNative.Semantics.Val.ptr a → a < h'.nextAddr) ∧ LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (LeanNative.Backend.LLVMAst.LLVMVal.ptr p)",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-ctor"
   },
   {
    "name": "a",
    "type": "List.find? (fun x => x.name == fn) raw.decls = some d",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "fn ∈ T",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Passes.ModRefines.startsFrom N LeanNative.Proofs.Passes.PipelineUp.startAdm fn d.params roots env h",
    "in": "",
    "law": "adm-start-from"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Passes.ObsUp.ObsUp roots Q",
    "in": "",
    "law": "obs-up"
   },
   {
    "name": "a",
    "type": "LeanNative.Semantics.bindParamList d.params vals [] = some env",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => x.ty) d.params) vals args",
    "in": "",
    "law": "args-rel"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr vals",
    "in": "",
    "law": "args-rel"
   },
   {
    "name": "a",
    "type": "Rel φ h mem",
    "in": "",
    "law": "rt-start"
   },
   {
    "name": "a",
    "type": "LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext raw) env [] h d.body Q",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.Keeps Safe (LeanNative.Proofs.Passes.ModRefines.progOf ext (LeanNative.Transform.optimizeModule raw).fst) env h d'.body",
    "in": "",
    "law": "rt-keeps"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.ReadsCtors (LeanNative.Proofs.Passes.ModRefines.progOf ext (LeanNative.Transform.optimizeModule raw).fst) env h d'.body",
    "in": "",
    "law": "rt-reads"
   }
  ],
  "gives": "arch ≠ LeanNative.IR.TargetArch.hostUnknown ∧ ∃ llText llEmit, LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? (LeanNative.Proofs.Continuity.selected filePath raw fb arch) arch = some llText ∧ LeanNative.Backend.LLVMAst.parseModule llText = some llEmit ∧ llEmit.globals = [] ∧ ∀ (fn : String) (d : LeanNative.IR.LNIR0.Decl), List.find? (fun x => x.name == fn) raw.decls = some d → fn ∈ T → ∃ d' fnEmit, (LeanNative.Proofs.Continuity.selected filePath raw fb arch).findDecl? fn = some d' ∧ (LeanNative.Transform.optimizeModule raw).fst.findDecl? fn = some d' ∧ d'.params = d.params ∧ List.find? (fun x => x.name == fn) llEmit.fns = some fnEmit ∧ ∀ (roots : List LeanNative.IR.Addr) (env : LeanNative.Semantics.VarEnv) (h : LeanNative.Semantics.Heap) (Q : LeanNative.Semantics.Val → LeanNative.Semantics.Heap → Prop) (vals : List LeanNative.Semantics.Val) (args : List LeanNative.Backend.LLVMAst.LLVMVal) (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (mem : LeanNative.Backend.TargetIR.ByteMem) (globals : List (LeanNative.Backend.TargetIR.GlobalSym × BitVec 64)), LeanNative.Proofs.Passes.ModRefines.startsFrom N LeanNative.Proofs.Passes.PipelineUp.startAdm fn d.params roots env h → LeanNative.Proofs.Passes.ObsUp.ObsUp roots Q → LeanNative.Semantics.bindParamList d.params vals [] = some env → LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => x.ty) d.params) vals args → LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr vals → Rel φ h mem → LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext raw) env [] h d.body Q → LeanNative.Proofs.Lowering.RtSim.Keeps Safe (LeanNative.Proofs.Passes.ModRefines.progOf ext (LeanNative.Transform.optimizeModule raw).fst) env h d'.body → LeanNative.Proofs.Lowering.RtSim.ReadsCtors (LeanNative.Proofs.Passes.ModRefines.progOf ext (LeanNative.Transform.optimizeModule raw).fst) env h d'.body → LeanNative.Proofs.Continuity.RunsTo llEmit oracle Stops fnEmit args mem globals (LeanNative.Proofs.Lowering.RtSim.Good Rel d'.retTy φ h Q)",
  "statement": "62c3f557bc1746f80c6454bfa85b219e513d00f8cf51466d959cc43ba688db77"
 },
 "LeanNative.Proofs.Continuity.pipeline_emit_llvm_rt_counts": {
  "file": "LeanNative/Proofs/Continuity/RtCount.lean",
  "package": "main",
  "premises": [
   {
    "name": "rename",
    "type": "LeanNative.Proofs.Passes.DeadRel.ExtRenameFrom A ext N",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-rename-from"
   },
   {
    "name": "dead",
    "type": "LeanNative.Proofs.Passes.DeadRel.ExtDeadOnFrom A ext N",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-dead-from"
   },
   {
    "name": "calls",
    "type": "LeanNative.Proofs.Passes.PipelineUp.callsLawful A raw",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "calls-in"
   },
   {
    "name": "norm",
    "type": "∀ (m : LeanNative.IR.LNIR0.Module), LeanNative.Proofs.Passes.ValNorm.ExtNorm (LeanNative.Proofs.Passes.ModRefines.progOf ext m)",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "ext-norm"
   },
   {
    "name": "setter",
    "type": "LeanNative.Proofs.Passes.ScalarSetter.SetterSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "setter"
   },
   {
    "name": "nat",
    "type": "LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "nat-shim"
   },
   {
    "name": "range",
    "type": "LeanNative.Proofs.Passes.RangeSpecRules.RangeShimSpec ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "range-shim"
   },
   {
    "name": "objects",
    "type": "LeanNative.Proofs.Passes.ObjTypes.ObjExt raw.externSigs ext",
    "in": "LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom",
    "law": "obj-ext"
   },
   {
    "name": "hOK",
    "type": "LeanNative.Proofs.Continuity.rtEmitOK filePath raw fb T sig arch = true",
    "in": "",
    "law": "rt-emit-ok"
   },
   {
    "name": "hc",
    "type": "LeanNative.Proofs.Continuity.countsOK (LeanNative.Transform.optimizeModuleCore raw) grow W = true",
    "in": "",
    "law": "counts-ok"
   },
   {
    "name": "hf",
    "type": "LeanNative.Proofs.Continuity.readsOK (LeanNative.Transform.optimizeModuleCore raw) grow W = true",
    "in": "",
    "law": "reads-ok"
   },
   {
    "name": "wf",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem), Rel φ h m → LeanNative.Proofs.Lowering.ObjRel.PtrsBelow h ∧ LeanNative.Proofs.Passes.HeapRename.KeysNodup h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-rel"
   },
   {
    "name": "inj",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem), Rel φ h m → LeanNative.Proofs.Lowering.RtSim.LiveInj φ h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-rel"
   },
   {
    "name": "ext",
    "type": "∀ (f : String) (ltys : List LeanNative.Backend.LLVMAst.LLVMType) (rty : LeanNative.IR.LNIRType), LeanNative.Proofs.Continuity.rtTable sig f = some (ltys, rty) → LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel f ltys rty fun vs h Q => ext✝ f vs h Q ∧ ∀ (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), Q v h' → LeanNative.Proofs.Continuity.CountsAgree Pers h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-ext"
   },
   {
    "name": "inc",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_inc\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] LeanNative.IR.LNIRType.unit fun vs h Q => ∃ v h', vs = [v] ∧ LeanNative.Semantics.heapRcInc h v 1 = some h' ∧ LeanNative.Proofs.Continuity.CountsAgree Pers h' ∧ Q LeanNative.Semantics.Val.unit h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-counts"
   },
   {
    "name": "dec",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_dec\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] LeanNative.IR.LNIRType.unit fun vs h Q => ∃ v h', vs = [v] ∧ LeanNative.Semantics.heapRcDec h v 1 = some h' ∧ LeanNative.Proofs.Continuity.CountsAgree Pers h' ∧ Q LeanNative.Semantics.Val.unit h'",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-counts"
   },
   {
    "name": "get",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_ctor_get\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ o i v, vs = [o, LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i32 i] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h o ∧ LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.projObj i.toNat) [o] h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-read"
   },
   {
    "name": "getScalar",
    "type": "∀ (s : LeanNative.IR.ScalarTy) (sym : String) (w : LeanNative.Backend.TargetIR.IntWidth), LeanNative.Backend.LLVMLower.ctorGetScalarShim? s = some (sym, w) → LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel sym [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] (LeanNative.IR.LNIRType.scalar s) fun vs h Q => ∃ o i v, vs = [o, LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i32 i] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h o ∧ LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.projScalar i.toNat s) [o] h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-read"
   },
   {
    "name": "tag",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_obj_tag\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i32) fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp LeanNative.IR.LNIR0.PrimOp.ctorTag vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-tag"
   },
   {
    "name": "exclusive",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_is_exclusive_obj\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i8) fun vs h Q => ∃ v b, vs = [v] ∧ LeanNative.Semantics.evalPrimOp LeanNative.IR.LNIR0.PrimOp.isShared [v] h = some (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 b) ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 (b ^^^ 1#64)) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-exclusive"
   },
   {
    "name": "isScalar",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_is_scalar\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i8) fun vs h Q => (∃ n, vs = [LeanNative.Semantics.Val.imm n] ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 1#64) h) ∨ ∃ a, vs = [LeanNative.Semantics.Val.ptr a] ∧ h.isLive a = true ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i8 0#64) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "box",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_box\" [LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i64] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ b, vs = [LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (LeanNative.Semantics.Val.imm b.toNat) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "unbox",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_unbox\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i64) fun vs h Q => ∃ n, vs = [LeanNative.Semantics.Val.imm n] ∧ Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i64 (BitVec.ofNat 64 n)) h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "box32",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_box_uint32\" [LeanNative.Backend.LLVMAst.LLVMType.int LeanNative.Backend.TargetIR.IntWidth.i32] LeanNative.IR.LNIRType.obj fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.box LeanNative.IR.ScalarTy.i32) vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "unbox32",
    "type": "LeanNative.Proofs.Lowering.RtSim.ObeysOn oracle Stops Rel Rel \"lean_native_rt_unbox_uint32\" [LeanNative.Backend.LLVMAst.LLVMType.ptr 0] (LeanNative.IR.LNIRType.scalar LeanNative.IR.ScalarTy.i32) fun vs h Q => ∃ v, LeanNative.Semantics.evalPrimOp (LeanNative.IR.LNIR0.PrimOp.unbox LeanNative.IR.ScalarTy.i32) vs h = some v ∧ Q v h",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-box"
   },
   {
    "name": "ctor",
    "type": "∀ (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (h : LeanNative.Semantics.Heap) (m : LeanNative.Backend.TargetIR.ByteMem) (slot? : Option (LeanNative.Semantics.Val × LeanNative.Backend.LLVMAst.LLVMVal)) (tag : Nat) (objs : List LeanNative.Semantics.Val) (lvs : List LeanNative.Backend.LLVMAst.LLVMVal) (scs : List (LeanNative.IR.ScalarTy × BitVec 64)) (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), Rel φ h m → tag < 244 → objs.length < 256 → LeanNative.Proofs.Lowering.ObjRel.scBytes scs < 1024 → (∀ (x : LeanNative.IR.ScalarTy × BitVec 64), x ∈ scs → (LeanNative.Backend.LLVMLower.ctorSetScalarShim? x.fst).isSome = true) → LeanNative.Proofs.Lowering.ObjRel.scAligned (objs.length * 8) (List.map (fun x => x.fst) scs) = true → LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => LeanNative.IR.LNIRType.obj) objs) objs lvs → LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr objs → (∀ (s : LeanNative.Semantics.Val × LeanNative.Backend.LLVMAst.LLVMVal), s ∈ slot? → LeanNative.Proofs.Lowering.ObjRel.ValRel φ s.fst s.snd ∧ LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr [s.fst] ∧ LeanNative.Proofs.Lowering.RtSim.CtorObj h s.fst) → LeanNative.Proofs.Lowering.RtSim.ctorSem h (Option.map (fun x => x.fst) slot?) tag objs scs = some (v, h') → LeanNative.Proofs.Continuity.CountsAgree Pers h' → LeanNative.Proofs.Lowering.RtSim.Answers oracle Stops (LeanNative.Proofs.Lowering.RtSim.ctorFirst (Option.map (fun x => x.snd) slot?) tag objs.length (LeanNative.Proofs.Lowering.ObjRel.scBytes scs)).fst (LeanNative.Proofs.Lowering.RtSim.ctorFirst (Option.map (fun x => x.snd) slot?) tag objs.length (LeanNative.Proofs.Lowering.ObjRel.scBytes scs)).snd m fun er => ∃ p, er.dst = some (LeanNative.Backend.LLVMAst.LLVMVal.ptr p) ∧ LeanNative.Proofs.Lowering.RtSim.CallsThen oracle Stops (LeanNative.Proofs.Lowering.RtSim.ctorWrites p lvs scs) er.mem fun m' => ∃ φ', LeanNative.Proofs.Lowering.RtSim.After Rel φ h φ' h' m' ∧ (∀ (a : LeanNative.IR.Addr), v = LeanNative.Semantics.Val.ptr a → a < h'.nextAddr) ∧ LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (LeanNative.Backend.LLVMAst.LLVMVal.ptr p)",
    "in": "LeanNative.Proofs.Lowering.RtSim.RtLawsOn",
    "law": "rt-ctor"
   },
   {
    "name": "a",
    "type": "List.find? (fun x => x.name == fn) raw.decls = some d",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "fn ∈ T",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "List.lookup fn W = some w",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Passes.ModRefines.startsFrom N LeanNative.Proofs.Passes.PipelineUp.startAdm fn d.params roots env h",
    "in": "",
    "law": "adm-start-from"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Passes.ObsUp.ObsUp roots Q",
    "in": "",
    "law": "obs-up"
   },
   {
    "name": "a",
    "type": "LeanNative.Semantics.bindParamList d.params vals [] = some env",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => x.ty) d.params) vals args",
    "in": "",
    "law": "args-rel"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr vals",
    "in": "",
    "law": "args-rel"
   },
   {
    "name": "a",
    "type": "Rel φ h mem",
    "in": "",
    "law": "rt-start"
   },
   {
    "name": "a",
    "type": "LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext raw) env [] h d.body Q",
    "in": "",
    "law": "run"
   },
   {
    "name": "a",
    "type": "∀ (a : LeanNative.IR.Addr), Pers a → P a",
    "in": "",
    "law": "counts-room"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.ExtRaises (fun x => List.lookup x grow) P ext",
    "in": "",
    "law": "rt-raises"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.ExtTags (fun f => (List.lookup f grow).isSome) ext",
    "in": "",
    "law": "rt-tags"
   },
   {
    "name": "a",
    "type": "∀ (v : LeanNative.Semantics.Val), v ∈ vals → LeanNative.Proofs.Lowering.RtSim.Outside P v",
    "in": "",
    "law": "counts-room"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Continuity.CountsAgree Pers h",
    "in": "",
    "law": "counts-room"
   },
   {
    "name": "a",
    "type": "LeanNative.Proofs.Lowering.RtSim.Room P h w h",
    "in": "",
    "law": "counts-room"
   }
  ],
  "gives": "arch ≠ LeanNative.IR.TargetArch.hostUnknown ∧ ∃ llText llEmit, LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? (LeanNative.Proofs.Continuity.selected filePath raw fb arch) arch = some llText ∧ LeanNative.Backend.LLVMAst.parseModule llText = some llEmit ∧ llEmit.globals = [] ∧ ∀ (fn : String) (d : LeanNative.IR.LNIR0.Decl) (w : Nat), List.find? (fun x => x.name == fn) raw.decls = some d → fn ∈ T → List.lookup fn W = some w → ∃ d' fnEmit, (LeanNative.Proofs.Continuity.selected filePath raw fb arch).findDecl? fn = some d' ∧ (LeanNative.Transform.optimizeModule raw).fst.findDecl? fn = some d' ∧ d'.params = d.params ∧ List.find? (fun x => x.name == fn) llEmit.fns = some fnEmit ∧ ∀ (P : LeanNative.IR.Addr → Prop) (roots : List LeanNative.IR.Addr) (env : LeanNative.Semantics.VarEnv) (h : LeanNative.Semantics.Heap) (Q : LeanNative.Semantics.Val → LeanNative.Semantics.Heap → Prop) (vals : List LeanNative.Semantics.Val) (args : List LeanNative.Backend.LLVMAst.LLVMVal) (φ : LeanNative.Proofs.Lowering.ObjRel.AddrMap) (mem : LeanNative.Backend.TargetIR.ByteMem) (globals : List (LeanNative.Backend.TargetIR.GlobalSym × BitVec 64)), LeanNative.Proofs.Passes.ModRefines.startsFrom N LeanNative.Proofs.Passes.PipelineUp.startAdm fn d.params roots env h → LeanNative.Proofs.Passes.ObsUp.ObsUp roots Q → LeanNative.Semantics.bindParamList d.params vals [] = some env → LeanNative.Proofs.Lowering.ObjRel.TysO φ (List.map (fun x => x.ty) d.params) vals args → LeanNative.Proofs.Lowering.RtSim.ValsBelow h.nextAddr vals → Rel φ h mem → LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext raw) env [] h d.body Q → (∀ (a : LeanNative.IR.Addr), Pers a → P a) → LeanNative.Proofs.Lowering.RtSim.ExtRaises (fun x => List.lookup x grow) P ext → LeanNative.Proofs.Lowering.RtSim.ExtTags (fun f => (List.lookup f grow).isSome) ext → (∀ (v : LeanNative.Semantics.Val), v ∈ vals → LeanNative.Proofs.Lowering.RtSim.Outside P v) → LeanNative.Proofs.Continuity.CountsAgree Pers h → LeanNative.Proofs.Lowering.RtSim.Room P h w h → LeanNative.Proofs.Continuity.RunsTo llEmit oracle Stops fnEmit args mem globals (LeanNative.Proofs.Lowering.RtSim.Good Rel d'.retTy φ h Q)",
  "statement": "8bee429528b19f222797a9e5d7f9036d18753826a7dd6283131b03945e3ca5ed"
 },
 "LeanNative.Proofs.Continuity.RtWitness.say_emitted": {
  "file": "LeanNative/Proofs/Continuity/RtWitness.lean",
  "package": "main",
  "premises": [],
  "gives": "∃ llText llEmit fnEmit, LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? (LeanNative.Proofs.Continuity.selected \"say\" LeanNative.Proofs.Continuity.RtWitness.sayModule []) LeanNative.IR.TargetArch.x86_64 = some llText ∧ LeanNative.Backend.LLVMAst.parseModule llText = some llEmit ∧ List.find? (fun x => x.name == \"say\") llEmit.fns = some fnEmit ∧ ∀ (xs ys : List (BitVec 8)) (c : BitVec 8), LeanNative.Proofs.Continuity.RunsTo llEmit LeanNative.Proofs.Continuity.RtWitness.oracle (fun x x_1 x_2 => False) fnEmit (LeanNative.Proofs.Continuity.RtWitness.llArgs c) (LeanNative.Proofs.Continuity.RtWitness.mem xs ys) [] (LeanNative.Proofs.Lowering.RtSim.Good (LeanNative.Proofs.Continuity.RtModel.Holds 2) LeanNative.IR.LNIRType.obj LeanNative.Proofs.Continuity.RtModel.at8 (LeanNative.Proofs.Continuity.RtWitness.heap xs ys) fun v h => LeanNative.Semantics.denote h v = some (LeanNative.Proofs.Continuity.RtWitness.result xs ys c))",
  "statement": "baf5aa318d36b933a4c3dd486c83fd94e0ec2fca56199f8843bc6b486378fa8d"
 },
 "LeanNative.Proofs.Continuity.RtWitness.pair_emitted": {
  "file": "LeanNative/Proofs/Continuity/RtCountWitness.lean",
  "package": "main",
  "premises": [],
  "gives": "∃ llText llEmit fnEmit, LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? (LeanNative.Proofs.Continuity.selected \"say\" LeanNative.Proofs.Continuity.RtWitness.pairModule []) LeanNative.IR.TargetArch.x86_64 = some llText ∧ LeanNative.Backend.LLVMAst.parseModule llText = some llEmit ∧ List.find? (fun x => x.name == \"say\") llEmit.fns = some fnEmit ∧ ∀ (xs ys : List (BitVec 8)) (c : BitVec 8), LeanNative.Proofs.Continuity.RunsTo llEmit LeanNative.Proofs.Continuity.RtWitness.oracle (LeanNative.Proofs.Continuity.RtModel.Full (LeanNative.Proofs.Continuity.rtTable LeanNative.Proofs.Continuity.RtWitness.table) LeanNative.Proofs.Continuity.RtWitness.meaning) fnEmit (LeanNative.Proofs.Continuity.RtWitness.llArgs c) (LeanNative.Proofs.Continuity.RtWitness.mem xs ys) [] (LeanNative.Proofs.Lowering.RtSim.Good (LeanNative.Proofs.Continuity.RtModel.Holds 2) LeanNative.IR.LNIRType.obj LeanNative.Proofs.Continuity.RtModel.at8 (LeanNative.Proofs.Continuity.RtWitness.heap xs ys) fun v h => LeanNative.Semantics.denote h v = some (LeanNative.Proofs.Continuity.RtWitness.pairResult xs ys))",
  "statement": "7faccde8729a6fc11e020dd3fc3103c21e4e1b97da67bc857bb981565b20a1ce"
 },
 "LeanNative.Proofs.Lowering.RtSim.param_read": {
  "file": "LeanNative/Proofs/Lowering/RtReads.lean",
  "package": "main",
  "premises": [],
  "gives": "(LeanNative.Semantics.OmniEval prog [(0, LeanNative.Semantics.Val.ptr 0)] [] LeanNative.Proofs.Lowering.RtSim.oneArray LeanNative.Proofs.Lowering.RtSim.firstField fun v h => v = LeanNative.Semantics.Val.imm 7 ∧ h = LeanNative.Proofs.Lowering.RtSim.oneArray) ∧ ¬LeanNative.Proofs.Lowering.RtSim.ReadsCtors prog [(0, LeanNative.Semantics.Val.ptr 0)] LeanNative.Proofs.Lowering.RtSim.oneArray LeanNative.Proofs.Lowering.RtSim.firstField",
  "statement": "66d84f95c394eedf225ada3a915f0faa75be58f1c2d3bc49b36dfa7f7f868765"
 },
 "LeanNative.Proofs.Lowering.RtSim.array_reuse": {
  "file": "LeanNative/Proofs/Lowering/RtReads.lean",
  "package": "main",
  "premises": [],
  "gives": "Option.map (fun x => x.fst) (LeanNative.Semantics.heapReuse LeanNative.Proofs.Lowering.RtSim.oneArray (LeanNative.Semantics.Val.ptr 0) 0 [LeanNative.Semantics.Val.imm 7] []) = some (LeanNative.Semantics.Val.ptr 0) ∧ LeanNative.Proofs.Lowering.RtSim.readsKnown (fun x => false) [] (LeanNative.IR.LNIR0.Code.reuse 1 0 0 [] [] (LeanNative.IR.LNIR0.Code.ret 1)) = false",
  "statement": "81f2a5d4a54e3c7d9f30457d1d21f65444fd7f3f1ec5fcf1b3cb83d8103d4902"
 }
}
```

## The change to `proof_map.py`

```diff
diff --git a/verification/continuity/proof_map.py b/verification/continuity/proof_map.py
index 87b10a31..b98e3064 100644
--- a/verification/continuity/proof_map.py
+++ b/verification/continuity/proof_map.py
@@ -46,6 +46,7 @@ CLOSED_FORMS = {
         '(fun x => x ∈ S) fn',
         'Entry.Word α n',
         'Entry.Word β m',
+        'fn ∈ T',
         'LeanNative.Proofs.Passes.Own.Reach R h c',
         'LeanNative.Proofs.Passes.Own.extConst r.fst args h Q',
         'LeanNative.Semantics.LCNFImpure.LCNFEval lp ρ [] h code Q',
@@ -72,6 +73,7 @@ CLOSED_FORMS = {
         'List.find? (fun x => x.name == fn) m.decls = some d',
         'List.find? (fun x => x.name == fn) raw.decls = some d',
         'List.find? (fun x => x.name == sym) llSub.fns = some fn',
+        'List.lookup fn W = some w',
         "P.decls = m'.decls",
         'P.decls = m.decls',
         'X86Lower.Item',
@@ -204,6 +206,7 @@ DATA_TYPES = {
     'BitVec 32',
     'BitVec 64',
     'BitVec 64 → Prop',
+    'BitVec 8',
     'Bool',
     'ByteArray',
     'Compiler.LCNF.Code Compiler.LCNF.Purity.impure',
@@ -234,16 +237,22 @@ DATA_TYPES = {
      'LeanNative.Backend.TargetIR.ByteMem → Option LeanNative.Backend.LLVMAst.ExtResult'),
     'LeanNative.IR.Addr',
     'LeanNative.IR.Addr → Nat → Prop',
+    'LeanNative.IR.Addr → Prop',
     'LeanNative.IR.LNIR0.Code',
     'LeanNative.IR.LNIR0.Decl',
     'LeanNative.IR.LNIR0.Module',
     'LeanNative.IR.TargetArch',
     'LeanNative.IR.VarId',
     'LeanNative.Loop.K',
+    'LeanNative.Proofs.Continuity.Bounds',
+    'LeanNative.Proofs.Continuity.RtTable',
     'LeanNative.Proofs.Ingest.ConstFoldSound.Ext',
     'LeanNative.Proofs.Lowering.ObjRel.AddrMap',
     'LeanNative.Proofs.Lowering.ObjRel.AllocState',
     'LeanNative.Proofs.Lowering.ObjRel.Oracle',
+    'LeanNative.Proofs.Lowering.RtSim.MemRel',
+    'LeanNative.Proofs.Lowering.RtSim.SafeHeap',
+    'LeanNative.Proofs.Lowering.RtSim.StopsAt',
     'LeanNative.Proofs.Passes.HeapRename.AMap',
     'LeanNative.Proofs.Passes.ModRefines.DeclAdmitted',
     'LeanNative.Proofs.Passes.ModRefines.ExtOracle',
@@ -325,6 +334,14 @@ OUTSIDE = {
 # it imports, where the sources of its theorems stand (`files`), and the modules whose definitions the walk does enter (`roots`).
 # `package_of` gives the package of a name.
 RESULT_SHAPES = {
+    'LeanNative.Proofs.Continuity.RunsTo',
+    'LeanNative.Proofs.Lowering.RtSim.Ends',
+    'LeanNative.Proofs.Lowering.RtSim.Runs',
+    'LeanNative.Proofs.Lowering.RtSim.Makes',
+    'LeanNative.Proofs.Lowering.RtSim.Answered',
+    'LeanNative.Proofs.Lowering.RtSim.StopsIn',
+    'LeanNative.Proofs.Lowering.RtSim.Good',
+    'LeanNative.Proofs.Lowering.RtSim.After',
     'LeanNative.Proofs.Lowering.ObjRel.HeapMem',
     'LeanNative.Proofs.Lowering.ObjRel.HeapMemS',
     'LeanNative.Proofs.Passes.HeapRename.HeapWF',
@@ -393,7 +410,7 @@ PACKAGES = {
         'build': 'lake build'},
 }
 # Structures that hold the premises of a theorem together. Where a theorem asks for one, each field is read as a premise of its own.
-BUNDLES = ('LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom',)
+BUNDLES = ('LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom', 'LeanNative.Proofs.Lowering.RtSim.RtLawsOn')
 # The edges that may be called proved, each with its general theorems. The roles stand in `map.json`, and only the premises of a
 # general theorem count: with another role an open premise would no longer stop the word.
 PROVED = {'print': ['LeanNative.Proofs.verifyModuleRoundtrip_parse_pp']}
@@ -890,7 +907,8 @@ partial def walk (site : String) (seen : List Name) (e : Expr) (out : IO.Ref (Ar
       let x := xs[0]!
       let type ← inferType x
       if (← isProp type) || (← carriesLaw type) then
-        if bundles.any type.consumeMData.isAppOf then fields type.consumeMData out
+        let bundle ← whnfR type
+        if bundles.any bundle.isAppOf then fields bundle out
         else assumption site (← x.fvarId!.getUserName) type out
       else
         let t ← text type
```
