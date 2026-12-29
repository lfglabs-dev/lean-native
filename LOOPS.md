# Task L: proved loop unpacking that assumes only `ObjSetterSpec`
The owner approved on 29 December: "Proved loop unpacking: assume only `ObjSetterSpec`". **`ExtFrameOn` is not approved** and may not be a premise anywhere.

Start: `refs/raw/dec27/l12-3/loops-on-contract` (b33d19e7), design and proofs of the stage `UnpackLoops`. `LAW.md` and `L12-4-RESULT.md` in this directory have the statements and the
measurements. `while` is on main already (#507). The rule wanted is the row "Build the removed objects just before such a call": before a call to an outside function, while a removed
object would still live, the stage builds the real object. In the old measurement only `bit_count` changed (time 0.120 against 0.707 with `while` alone).
1. First repeat that measurement with a prototype on the base (15 passes since #516): which of the 24 programs and of the held-out ones change, allocations, code size. If nothing useful remains, stop
   and report NOT_FEASIBLE with the numbers. Look for a general rule, not one for `bit_count`; for example ending the tuple's life before the body where the count proves it (part 4 of the result).
2. Then the stage, with a small decided check and the original code as fallback, and the theorem without `ExtFrameOn`. Compare the premises of `optimizeModule_refinesUp` before and after: the only
   addition may be `ObjSetterSpec`. Say exactly what it adds over `ShimAgree.oset` and `ExternDet`; if it follows from them, prove that and drop it.
3. `ObjSetterSpec` goes into the proof map as an assumption, with a test of the C function in `RuntimeLawTests`, including its limits (index in range, one reference, live object, tag, number of fields).
4. Negative tests: an object that escapes, is stored, is returned, is passed to a call, is shared, or a loop that ends early.
5. Coverage: `Measure.lean` and `MeasureRuntimeCalls.lean` must not lose functions through the new stage (this happened with #516). Extend proofs or fall back.
6. Speed: all 24 programs against the base and stock Lean, at least 8 random function orders for each program that changes; intervals; report regressions and "no change" plainly. Compile time too.
7. Full checks and PR text with `### Spec Brief`. Do not merge with task P's memory model; keep the difference small where both touch the same files, and list those files.
