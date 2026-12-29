# Task P: persistent objects in the memory model
The owner approved on 29 December: "Persistent objects: add them to the memory model in a separate reviewed PR".

**Why.** `lean.h` never changes the count of a persistent object, never frees it, and `is_exclusive_obj` answers 0 for it. LNIR0 has no such objects:
after enough `rcDec` it calls each cell exclusive. `RtModel.no_laws_with_frozen_count` shows the conflict. Today `Safe`, `Keeps`, `CountsAgree` and `countsOK` avoid it,
and functions that reach a constant, a string literal or a stream are outside. In the source semantics persistent `inc`/`dec` have no rule
(`LCNFEval.lean`, about line 40 and 575). In the 24 programs this is the first blocker for the ingestion theorem: all 31 functions whose own body fails `declInFragB`,
and an upper bound of 466 of 688 native functions covered instead of 400.

**Goal.** Objects that are persistent in the heap of both semantics, with C's behaviour: `inc` and `dec` do nothing, not exclusive, never freed, never reused in place.
What a persistent object points to is persistent too; say how the model gets that (invariant or premise), and check it against `lean_mark_persistent`.
1. First (about two hours), before large edits, write `out/DESIGN.md`: the representation, compared by proof cost and honesty (for example a mark on the cell, a set in the heap,
   a special count), the exact changed definitions of `LeanNative/Semantics/**`, what stays definitionally equal, how many of the files that use `HeapObj`/`rc` change, and which theorem
   statements change. Read the C code (`lean.h`, `object.cpp`: `lean_inc_ref`, `lean_dec_ref`, `lean_is_exclusive`, `lean_mark_persistent`, `lean_ctor_set`, reset/reuse, array writes) and cite it.
2. A program without persistent objects must behave exactly as before: prove it (old and new semantics agree when nothing is persistent), so no existing guarantee weakens.
3. Rules for persistent `inc`/`dec` in the source semantics, the ingestion proof for them, every pass and the lowering proofs rebuilt on the new model.
   Passes that use uniqueness (reuse, reset, own checks) are the dangerous place: find a possible wrong rewrite, or prove there is none.
4. Runtime laws (`RtLaws.lean`): state them so that they are true for persistent objects. No new law without necessity; list each changed one with old and new text. Extend `RuntimeLawTests`
   (mode `P` of `RuntimeLawDriver.lean`).
5. Negative tests: a persistent object is not updated in place, not freed; a model in which `dec` counts it is refused.
6. Not in this task: threads and multi-threaded counts, counts above 2^31, `lean_obj_once` as global state (say what remains for it).
7. Measure before/after and the full checks. PR text with `### Spec Brief`. If the whole is too large for one PR, propose a chain in which every step builds and is useful.
