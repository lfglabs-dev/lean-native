# Register of runtime laws

<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/runtime-laws.json. -->

**Each row is an assumption. No row is proved of the linked C code.** The theorems of the [map](proof-continuity-map.md) take these statements about the C runtime as premises. Here each field of each structure has one row, and the map points to it.

43 laws, by kind:

- **behaviour of C** (34): what the C function does with arguments of the domain.
- **domain clause** (6): it also says for which arguments the outside semantics `ext` has a result; C does not decide that.
- **invariant of the representation** (2): a condition on the relation between a heap and the memory.
- **namespace check** (1): a condition on the names in a module; it says nothing about C.

- *Outside the domain* gives examples for which the statement would be false, or that C leaves undefined. The Lean theorem is named where there is one; the other examples come from reading the C code or from single runs.
- *Used by* and *final theorems* are computed from the compiled proofs. *Used by* names each theorem whose own proof takes the law out of its structure; a theorem that only passes the structure on is not there. A *final theorem* is one of the map that has the law among its premises and reaches such a use.
- *Compiler code* names the modules of the passes and of the code generator that those proofs speak about.
- A test shows single runs. It proves nothing.
- The check finds each change of a statement. It does not follow the definitions that a statement uses.

| Law | Kind | C functions | Used by | Final theorems | PR |
|---|---|---|---|---|---|
| [`ShimAgree.ext`](#ShimAgree.ext) | namespace check | `ctor_set`, `ctor_set_usize`, `ctor_set_tag`, `del_object`, `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 9 | 11 | #268, #526 |
| [`ShimAgree.oset`](#ShimAgree.oset) | behaviour of C | `ctor_set` | 4 | 11 | #268, #441 |
| [`ShimAgree.uset`](#ShimAgree.uset) | behaviour of C | `ctor_set_usize` | 3 | 11 | #268, #441 |
| [`ShimAgree.sset`](#ShimAgree.sset) | behaviour of C | `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 3 | 11 | #268, #441 |
| [`ShimAgree.setTag`](#ShimAgree.setTag) | behaviour of C | `ctor_set_tag` | 3 | 11 | #268, #441 |
| [`ShimAgree.del`](#ShimAgree.del) | behaviour of C | `del_object` | 1 | 11 | #526, #531 |
| [`ArrayShimSpec.mkEmpty`](#ArrayShimSpec.mkEmpty) | behaviour of C | `mk_empty_array_with_capacity` | 1 | 17 | #529 |
| [`ArrayShimSpec.mkArray`](#ArrayShimSpec.mkArray) | behaviour of C | `mk_array` | 2 | 17 | #529 |
| [`ArrayShimSpec.pushImm`](#ArrayShimSpec.pushImm) | behaviour of C | `array_push` | 2 | 17 | #529 |
| [`ArrayShimSpec.fgetImm`](#ArrayShimSpec.fgetImm) | behaviour of C | `array_fget_borrowed`, `array_fget` | 2 | 17 | #529 |
| [`ArrayShimSpec.ugetImm`](#ArrayShimSpec.ugetImm) | domain clause | `array_uget_borrowed`, `array_uget` | 1 | 17 | #529 |
| [`ArrayShimSpec.fsetPost`](#ArrayShimSpec.fsetPost) | domain clause | `array_fset` | 1 | 17 | #529 |
| [`ArrayShimSpec.fsetReplaceImm`](#ArrayShimSpec.fsetReplaceImm) | behaviour of C | `array_fset` | 3 | 17 | #529 |
| [`ArrayShimSpec.usetExclImm`](#ArrayShimSpec.usetExclImm) | domain clause | `array_uset` | 1 | 17 | #529 |
| [`ArrayShimSpec.arraySize`](#ArrayShimSpec.arraySize) | behaviour of C | `array_size` | 2 | 17 | #529 |
| [`ArrayShimSpec.arrayGetSize`](#ArrayShimSpec.arrayGetSize) | behaviour of C | `array_get_size` | 2 | 17 | #529 |
| [`ArrayShimSpec.pureQuery`](#ArrayShimSpec.pureQuery) | behaviour of C | `array_fget_borrowed`, `array_size`, `array_get_size` | 1 | 17 | #529 |
| [`RangeShimSpec.test`](#RangeShimSpec.test) | behaviour of C | `is_scalar` | 1 | 19 | #433 |
| [`RangeShimSpec.unbox`](#RangeShimSpec.unbox) | behaviour of C | `unbox` | 2 | 19 | #433 |
| [`RangeShimSpec.box`](#RangeShimSpec.box) | behaviour of C | `box` | 2 | 19 | #433 |
| [`RangeShimSpec.arith`](#RangeShimSpec.arith) | behaviour of C | `nat_add`, `nat_sub`, `nat_mul`, `nat_div`, `nat_mod` | 1 | 19 | #433 |
| [`RangeShimSpec.cmp`](#RangeShimSpec.cmp) | behaviour of C | `nat_dec_lt`, `nat_dec_le`, `nat_dec_eq` | 1 | 19 | #433 |
| [`RangeShimSpec.ofNat`](#RangeShimSpec.ofNat) | behaviour of C | `uint8_of_nat`, `uint32_of_nat`, `uint64_of_nat`, `usize_of_nat` | 1 | 19 | #433 |
| [`RangeShimSpec.toNat`](#RangeShimSpec.toNat) | domain clause | `uint8_to_nat`, `uint16_to_nat`, `uint32_to_nat`, `uint64_to_nat`, `usize_to_nat` | 1 | 19 | #433 |
| [`RangeShimSpec.size`](#RangeShimSpec.size) | domain clause | `array_get_size`, `byte_array_size`, `string_utf8_byte_size` | 1 | 19 | #433 |
| [`RtLawsOn.wf`](#RtLawsOn.wf) | invariant of the representation | none, it is about `Rel` | 4 | 3 | #509 |
| [`RtLawsOn.inj`](#RtLawsOn.inj) | invariant of the representation | none, it is about `Rel` | 2 | 0 | #509 |
| [`RtLawsOn.ext`](#RtLawsOn.ext) | behaviour of C | each function that the table `sig` of the theorem declares | 4 | 3 | #509 |
| [`RtLawsOn.inc`](#RtLawsOn.inc) | behaviour of C | `inc` | 1 | 3 | #509 |
| [`RtLawsOn.dec`](#RtLawsOn.dec) | behaviour of C | `dec` | 2 | 3 | #509 |
| [`RtLawsOn.get`](#RtLawsOn.get) | behaviour of C | `ctor_get` | 1 | 3 | #509 |
| [`RtLawsOn.getScalar`](#RtLawsOn.getScalar) | behaviour of C | `ctor_get_uint8`, `ctor_get_uint16`, `ctor_get_uint32`, `ctor_get_uint64` | 1 | 3 | #509, #519 |
| [`RtLawsOn.tag`](#RtLawsOn.tag) | behaviour of C | `obj_tag` | 2 | 3 | #509 |
| [`RtLawsOn.exclusive`](#RtLawsOn.exclusive) | behaviour of C | `is_exclusive_obj` | 2 | 3 | #509 |
| [`RtLawsOn.isScalar`](#RtLawsOn.isScalar) | behaviour of C | `is_scalar` | 1 | 3 | #509 |
| [`RtLawsOn.box`](#RtLawsOn.box) | behaviour of C | `box` | 2 | 3 | #509 |
| [`RtLawsOn.unbox`](#RtLawsOn.unbox) | behaviour of C | `unbox` | 1 | 3 | #509 |
| [`RtLawsOn.box32`](#RtLawsOn.box32) | behaviour of C | `box_uint32` | 1 | 3 | #509 |
| [`RtLawsOn.unbox32`](#RtLawsOn.unbox32) | behaviour of C | `unbox_uint32` | 1 | 3 | #509 |
| [`RtLawsOn.ctor`](#RtLawsOn.ctor) | behaviour of C | `alloc_ctor`, `reuse_or_alloc_ctor`, `ctor_set`, `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 2 | 3 | #509, #519 |
| [`SetterSpec`](#SetterSpec) | behaviour of C | `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 2 | 21 | #327, #426, #519, #531 |
| [`ObjSetterSpec`](#ObjSetterSpec) | behaviour of C | `ctor_set` | 1 | 1 | #527 |
| [`UnpackLawful`](#UnpackLawful) | domain clause | `ctor_set` | 2 | 7 | #527 |

## <a id="ShimAgree"></a>`ShimAgree`

`LeanNative.Proofs.Ingest.ShimAgree` in `LeanNative/Proofs/Ingest/IngestSimHeap.lean`.

### <a id="ShimAgree.ext"></a>`ShimAgree.ext`

No declaration of the module has the name of one of the runtime functions that write fields, set a tag or delete an object. So a call of such a name reaches the runtime and not the module.

- **Kind:** namespace check.
- **C functions:** `lean_native_rt_ctor_set`, `lean_native_rt_ctor_set_usize`, `lean_native_rt_ctor_set_tag`, `lean_native_rt_del_object`, `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** All modules. It says nothing about C.
- **Used by:** `simHP_oset`; `simHP_setTag`; `simHP_sset`; `simHP_uset`; `simH_oset`; `simH_setTag`; `simH_sset`; `simH_uset`; `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`.
- **Test:** none.
- **Since:** #268, #526.
- **How to remove or narrow it:** A decided check on the module: compare the names of its declarations with this list. The law is then no premise.

### <a id="ShimAgree.oset"></a>`ShimAgree.oset`

Storing an object in a field of an exclusive object does in C what the source semantics says: that field changes and nothing else. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** The index is below 2^32, the value is an object, and the store succeeds in the source semantics: reference count 1, no persistent mark, index in range.
- **Outside the domain:** `extN_not_freeOset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the bound on the index is false
- **Outside the domain:** The C function writes through the word at the place where a constructor has its fields. For an array that is the header: `lean_native_rt_ctor_set` on an array of one element left the element as it was. The premise that the object is a constructor (tag below 244) is missing in the law, and nothing in `LCNFEval` gives it: its rule for this store has no condition on the tag.
- **Used by:** `setter_of_oset`; `simHP_oset`; `simH_oset`; `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the same C function with tags 0 to 243, up to 255 fields, and freed objects as the value; no array.
- **Since:** #268, #441.
- **How to remove or narrow it:** Ask for a tag below 244. This needs a condition in `LCNFEval`, a premise on the source run, or a decided check of the program; each of them changes a final statement.

### <a id="ShimAgree.uset"></a>`ShimAgree.uset`

Storing a `USize` in a field of an exclusive object changes exactly that field. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_usize`.
- **Domain:** The slot number is below 2^32, the object has a scalar field of this type there, and the store succeeds in the source semantics.
- **Outside the domain:** `extN_not_freeUset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the bound on the slot is false
- **Outside the domain:** A cell with the tag of an array and scalar fields is in the domain, but no C object is like that. The premise that the object is a constructor (tag below 244) is missing in the law, and nothing in `LCNFEval` gives it: its rule for this store has no condition on the tag.
- **Used by:** `simHP_uset`; `simH_uset`; `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_set_usize`, for the laws on addresses and the frame; no test compares the bytes with this law.
- **Since:** #268, #441.
- **How to remove or narrow it:** As for `oset`. A test of the bytes, as `setter` has for the other widths, is missing.

### <a id="ShimAgree.sset"></a>`ShimAgree.sset`

Storing a scalar of 1, 2, 4 or 8 bytes in an exclusive object changes exactly these bytes. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** The byte offset is below 2^32 and a multiple of the width, and the store succeeds in the source semantics.
- **Outside the domain:** `extN_not_freeSset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the condition on the offset is false
- **Outside the domain:** A cell with the tag of an array and scalar fields is in the domain, but no C object is like that. The premise that the object is a constructor (tag below 244) is missing in the law, and nothing in `LCNFEval` gives it: its rule for this store has no condition on the tag.
- **Used by:** `simHP_sset`; `simH_sset`; `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for all four widths.
- **Since:** #268, #441.
- **How to remove or narrow it:** As for `oset`.

### <a id="ShimAgree.setTag"></a>`ShimAgree.setTag`

Setting the tag of an exclusive object changes the tag and nothing else. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_tag`.
- **Domain:** The new tag is below 244, and the object is exclusive in the source semantics. The old tag is not restricted.
- **Outside the domain:** `extN_not_freeSetTag` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the bound on the new tag is false
- **Outside the domain:** With an array as the object, C writes the tag but the header keeps 0 as the number of fields: an array of one element became a constructor without fields. The premise that the object is a constructor (tag below 244) is missing in the law, and nothing in `LCNFEval` gives it: its rule for this store has no condition on the tag.
- **Used by:** `simHP_setTag`; `simH_setTag`; `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_set_tag` with the tags 0, 9 and 243, for the laws on addresses and the frame; no test compares the header with this law.
- **Since:** #268, #441.
- **How to remove or narrow it:** As for `oset`: ask that the old tag is below 244 too.

### <a id="ShimAgree.del"></a>`ShimAgree.del`

Freeing the cell of an object takes away this cell alone: what its fields point to stays, with its counts. An immediate stays as it is. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_del_object`.
- **Domain:** An immediate, or a live object without the persistent mark. The count may be above 1.
- **Outside the domain:** A persistent object that has no mark in the model is in the domain. C could not free it, because it lies in one block with others.
- **Used by:** `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.IR.LCNFIngest`.
- **Test:** `delShallow` in `LeanNative/Tests/RuntimeLawTests.lean`: the cell is freed and its children stay; the object is always exclusive.
- **Since:** #526, #531.
- **How to remove or narrow it:** Ask for the count 1. The compiler calls it after a check that the object is exclusive, but the rule of `LCNFEval` does not ask for it.

## <a id="ArrayShimSpec"></a>`ArrayShimSpec`

`LeanNative.Proofs.Passes.ArrayShim.ArrayShimSpec` in `LeanNative/Proofs/Passes/ArrayShim.lean`.

### <a id="ArrayShimSpec.mkEmpty"></a>`ArrayShimSpec.mkEmpty`

If the call with an immediate capacity has a result, the result is a new exclusive array without elements, and the old cells are as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_mk_empty_array_with_capacity`.
- **Domain:** Every immediate capacity. A call that runs out of memory has no result.
- **Used by:** `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: header, size, capacity, and that one object is made.
- **Since:** #529.
- **How to remove or narrow it:** Verify the C code of `lean_mk_empty_array_with_capacity` against a model of memory.

### <a id="ArrayShimSpec.mkArray"></a>`ArrayShimSpec.mkArray`

If the call has a result, it is a new exclusive array with `len` copies of the immediate, and the old cells are as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_mk_array`.
- **Domain:** The length and the element are immediates.
- **Used by:** `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: all elements, and that one object is made.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_mk_array` of the Lean runtime (C++).

### <a id="ArrayShimSpec.pushImm"></a>`ArrayShimSpec.pushImm`

Appending an immediate to an exclusive array of immediates gives an exclusive array with the element at the end. It is the same cell, or a new cell and the old one is freed.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_push`.
- **Domain:** Count 1, no persistent mark, all elements and the new one immediates.
- **Outside the domain:** For an array that several threads can see, count 1 in the model must not stand for the C count -1: C then copies.
- **Used by:** `dropLocalChain_sound_aux`; `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: both outcomes, with and without spare capacity.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_push`. That count 1 means the C count 1 is a condition on the relation of heap and memory.

### <a id="ArrayShimSpec.fgetImm"></a>`ArrayShimSpec.fgetImm`

If reading an element with a `Nat` index has a result, it is the immediate that stands there, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fget_borrowed`, `lean_native_rt_array_fget`.
- **Domain:** The index is an immediate in range and the element there is an immediate. The array may be shared or persistent.
- **Used by:** `packRegion_sound`; `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: exclusive, shared and persistent arrays.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_fget`.

### <a id="ArrayShimSpec.ugetImm"></a>`ArrayShimSpec.ugetImm`

If reading an element with a `USize` index has a result, the index was a `USize` in range, and the result is the element there.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_uget_borrowed`, `lean_native_rt_array_uget`.
- **Domain:** Arrays of immediates. That the index is in range is a conclusion: the outside semantics must have no result for another index.
- **Outside the domain:** C does not check the index in a release build. On an array from which an element was removed, `lean_native_rt_array_uget` at index 0 returned the old word. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `packRegion_sound`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** Split it: the index in range as a premise at the place of use, and the value as the law. The pass then has to find the bound in the program.

### <a id="ArrayShimSpec.fsetPost"></a>`ArrayShimSpec.fsetPost`

If writing an immediate with a `Nat` index has a result, it is an exclusive array with the new element there. If the argument was an array, the length and the other elements are as before.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_fset`.
- **Domain:** Index and value are immediates; the array may be shared. That the index is in range is a conclusion.
- **Outside the domain:** C does not check the index in a release build: `lean_native_rt_array_fset` at index 0 of an empty array with spare capacity returned an array of size 0. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: exclusive, shared and persistent arrays, with pointers among the elements; indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** As for `ugetImm`: make the bound a premise.

### <a id="ArrayShimSpec.fsetReplaceImm"></a>`ArrayShimSpec.fsetReplaceImm`

Writing an immediate over an immediate in an exclusive array happens in place. If the call has a result for one array, it has the same for every array of this length at this address.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fset`.
- **Domain:** Two exclusive arrays of the same length at the same address, with an immediate at the index in both.
- **Outside the domain:** For an array that several threads can see, count 1 in the model must not stand for the C count -1: C then copies.
- **Used by:** `coalesceOverwrite_sound`; `fsetExcl`; `laterOverwrites_sound`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the write in place; no test compares two arrays of one length.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_fset` for exclusive arrays.

### <a id="ArrayShimSpec.usetExclImm"></a>`ArrayShimSpec.usetExclImm`

If writing an immediate with a `USize` index to an exclusive array of immediates has a result, the index was a `USize` in range and the write happened in place.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_uset`.
- **Domain:** Count 1, no persistent mark, all elements immediates. That the index is in range is a conclusion.
- **Outside the domain:** C does not check the index in a release build: `lean_native_rt_array_uset` at index 0 of an empty array with spare capacity returned an array of size 0. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `packRegion_sound`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** As for `ugetImm`: make the bound a premise.

### <a id="ArrayShimSpec.arraySize"></a>`ArrayShimSpec.arraySize`

If the call has a result, it is the length of the array as a `USize`, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_size`.
- **Domain:** A live array with fewer than 2^63 elements, also shared or persistent.
- **Used by:** `packRegion_sound`; `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the word, and that nothing changed.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_size`: one read of the header.

### <a id="ArrayShimSpec.arrayGetSize"></a>`ArrayShimSpec.arrayGetSize`

If the call has a result, it is the length of the array as an immediate `Nat`, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_get_size`.
- **Domain:** A live array with fewer than 2^63 elements, also shared or persistent.
- **Used by:** `packRegion_sound`; `rewrite_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the number, and that nothing changed.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_get_size`. `RangeShimSpec.size` speaks of the same function with a smaller bound.

### <a id="ArrayShimSpec.pureQuery"></a>`ArrayShimSpec.pureQuery`

A borrowed read and the two functions for the size leave the heap as it is, for all arguments with which they have a result.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fget_borrowed`, `lean_native_rt_array_size`, `lean_native_rt_array_get_size`.
- **Domain:** All arguments for which the outside semantics has a result.
- **Used by:** `sim_callExtern_pureQuery`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: that no byte of the input changed and no object was made.
- **Since:** #529.
- **How to remove or narrow it:** Verify the three functions of `lean.h`: they only read.

## <a id="RangeShimSpec"></a>`RangeShimSpec`

`LeanNative.Proofs.Passes.RangeSpecRules.RangeShimSpec` in `LeanNative/Proofs/Passes/RangeSpecRules.lean`.

### <a id="RangeShimSpec.test"></a>`RangeShimSpec.test`

The test for a scalar answers 1 for an immediate below 2^63 and 0 for every other object, and changes nothing. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_scalar`.
- **Domain:** Objects: immediates of any size, and pointers, live or not.
- **Outside the domain:** `lowBit_small` in `LeanNative/Proofs/Passes/RangeSpecWitness.lean`: for a word the answer of C is the lowest bit, so the law without the condition on objects is false for the word 3
- **Outside the domain:** An immediate of 2^63 or more is in the domain, but no word stands for it. C boxes 2^63 to the word 1 and answers 1; the law asks for 0.
- **Used by:** `tests_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.Guarded`, `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: numbers below and from 2^63, the latter as big numbers on the heap.
- **Since:** #433.
- **How to remove or narrow it:** Ask that an immediate is below 2^63. The start states of the final theorems do not bound immediates, so this needs a premise there.

### <a id="RangeShimSpec.unbox"></a>`RangeShimSpec.unbox`

For an immediate below 2^63 the result is that number. For any other value the result may be any word, and another one at each call. The heap is as before, and the call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox`.
- **Domain:** All values; the word is fixed for immediates below 2^63 only. Values that are no objects are in the domain too.
- **Outside the domain:** `fixed_refused` in `LeanNative/Proofs/Continuity/RtUnbox.lean`: the older form, in which the word depends only on the value and the heap, cannot hold together with `RtLawsOn.ext` for a runtime that gives half the address; `two_maps` and `unbox_laws` show that this form can
- **Used by:** `unbox_imm`; `unboxed`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** none.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word for a small number, some word for a pointer.
- **Since:** #433.
- **How to remove or narrow it:** Verify `lean_unbox`: one shift.

### <a id="RangeShimSpec.box"></a>`RangeShimSpec.box`

Boxing a word below 2^63 gives the immediate and changes nothing. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box`.
- **Domain:** Words of type `i64` below 2^63.
- **Outside the domain:** For 2^63 the C function gives the word of the number 0.
- **Used by:** `finish_ok`; `simulation`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words below 2^63.
- **Since:** #433.
- **How to remove or narrow it:** Verify `lean_box`: a shift and an or.

### <a id="RangeShimSpec.arith"></a>`RangeShimSpec.arith`

If an arithmetic function on two small numbers has a result, and the exact result is below 2^63, it is this number and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_add`, `lean_native_rt_nat_sub`, `lean_native_rt_nat_mul`, `lean_native_rt_nat_div`, `lean_native_rt_nat_mod`.
- **Domain:** Both operands and the result are immediates below 2^63.
- **Used by:** `callRule_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: all five functions, compared with `Arith.eval`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the fast paths in `lean.h`; the path for big numbers is outside the domain.

### <a id="RangeShimSpec.cmp"></a>`RangeShimSpec.cmp`

If a comparison of two small numbers has a result, it is 1 or 0 as the numbers say, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_dec_lt`, `lean_native_rt_nat_dec_le`, `lean_native_rt_nat_dec_eq`.
- **Domain:** Both operands are immediates below 2^63.
- **Used by:** `callRule_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: all three functions, compared with `Cmp.eval`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the fast paths in `lean.h`.

### <a id="RangeShimSpec.ofNat"></a>`RangeShimSpec.ofNat`

If the conversion of a small number to a machine word has a result, it is the number modulo the width, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_uint8_of_nat`, `lean_native_rt_uint32_of_nat`, `lean_native_rt_uint64_of_nat`, `lean_native_rt_usize_of_nat`.
- **Domain:** Immediates below 2^63.
- **Used by:** `callRule_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the functions of the table `ofNat`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the functions of `lean.h`.

### <a id="RangeShimSpec.toNat"></a>`RangeShimSpec.toNat`

If the conversion of a machine word to a number has a result, the argument was a word of the type of that function. If its value is below 2^63, the result is that number and the heap is as before.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_uint8_to_nat`, `lean_native_rt_uint16_to_nat`, `lean_native_rt_uint32_to_nat`, `lean_native_rt_uint64_to_nat`, `lean_native_rt_usize_to_nat`.
- **Domain:** All arguments. That the word has the type of the function is a conclusion.
- **Outside the domain:** C cannot tell a word of type `i64` from one of type `usize`, so the outside semantics has to refuse the other type.
- **Used by:** `callRule_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words of the right type.
- **Since:** #433.
- **How to remove or narrow it:** Make the type of the argument a premise: the signature of the function gives it at each call.

### <a id="RangeShimSpec.size"></a>`RangeShimSpec.size`

If a function for a length has a result, it is an immediate that is not larger than the bound in the table `sizes`.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_get_size`, `lean_native_rt_byte_array_size`, `lean_native_rt_string_utf8_byte_size`.
- **Domain:** All arguments for which the outside semantics has a result.
- **Outside the domain:** A model with an array longer than the bound breaks the law, for example the array of 2^61 elements that `ArrayShimSpec.arrayGetSize` allows. Memory cannot hold such an array.
- **Used by:** `callRule_ok`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the bound, on small objects.
- **Since:** #433.
- **How to remove or narrow it:** Derive it from a bound on the size of an allocation, stated once for the relation of heap and memory.

## <a id="RtLawsOn"></a>`RtLawsOn`

`LeanNative.Proofs.Lowering.RtSim.RtLawsOn` in `LeanNative/Proofs/Lowering/RtLaws.lean`.

### <a id="RtLawsOn.wf"></a>`RtLawsOn.wf`

In every related heap each address has at most one cell, and every pointer, also one in a field, is below the next free address.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Rel`.
- **Domain:** All heaps and memories in `Pre`. `Rel` is a parameter of the theorems. It is defined for the model of the witnesses only, not for the objects of the C runtime.
- **Used by:** `grow`; `no_laws_with_frozen_count`; `pipeline_emit_llvm_rt_counts`; `rc_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Transform.Pipeline`.
- **Test:** none.
- **Since:** #509.
- **How to remove or narrow it:** Prove it when `Rel` is defined for the C runtime. It is a condition on the relation `Rel` between heap and memory, not on a C function.

### <a id="RtLawsOn.inj"></a>`RtLawsOn.inj`

Two live cells never have the same 64-bit pointer.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Rel`.
- **Domain:** All heaps and memories in `Pre`. `Rel` is a parameter of the theorems. It is defined for the model of the witnesses only, not for the objects of the C runtime.
- **Used by:** `no_laws_without_stop`; `ptrEq_answer`.
- **Final theorems:** none in the map.
- **Compiler code:** none.
- **Test:** none.
- **Since:** #509.
- **How to remove or narrow it:** Prove it when `Rel` is defined, from the fact that the allocator hands out disjoint blocks. It is a condition on the relation `Rel` between heap and memory, not on a C function.

### <a id="RtLawsOn.ext"></a>`RtLawsOn.ext`

Every declared runtime function does in memory what its LNIR0 semantics `ext` says of the heap, or it does not return.

- **Kind:** behaviour of C.
- **C functions:** each function that the table `sig` of the theorem declares.
- **Domain:** Calls with arguments of the declared types for which `ext` has a result, and only results in which the counts are in the range where C counts (`Safe`). The answer is a function of the name, the arguments and the memory. So a C function that depends on something else, such as a clock, input or another thread, has no such oracle, unless that state is in the memory.
- **Outside the domain:** `rejects_alias` in `LeanNative/Proofs/Continuity/RtWitness.lean`: `string_append` with one exclusive string as both arguments: C leaves the call undefined, so `ext` must have no result
- **Outside the domain:** `no_laws_without_stop` in `LeanNative/Proofs/Continuity/RtModel.lean`: without a rule for calls that do not return, the laws are false for a runtime that can run out of memory
- **Outside the domain:** `fixed_refused` in `LeanNative/Proofs/Continuity/RtUnbox.lean`: `ext` cannot fix the word that `unbox` gives for a pointer
- **Outside the domain:** A function that makes an object shared between threads, if `Rel` has no such object.
- **Outside the domain:** A function that releases an argument can run other code, as for `dec`. The law is then false if `ext` and `Rel` do not describe what that code does.
- **Used by:** `extern_call`; `fixed_refused`; `rejects_silent`; `rejects_swapped`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: each function alone, for laws on values, addresses and types; no test relates a heap to memory.
- **Test:** `main` in `scripts/check_runtime_abi_sync.py`: the types of the functions in C and in the table.
- **Since:** #509.
- **How to remove or narrow it:** One proof for each function, or a smaller table of declared functions for each program.

### <a id="RtLawsOn.inc"></a>`RtLawsOn.inc`

Increasing the count of a value does in memory what LNIR0 says. An immediate stays as it is.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_inc`.
- **Domain:** One reference, and the counts stay in the range where C counts (`Safe`). A persistent object (`m_rc = 0`) stands for a cell with the mark `pers`, which neither C nor LNIR0 counts.
- **Outside the domain:** `no_laws_with_frozen_count` in `LeanNative/Proofs/Continuity/RtModel.lean`: without `Safe` the laws are false for a runtime that stops to count at a limit
- **Outside the domain:** A count that reaches 2^31 changes its meaning in C, and LNIR0 counts a persistent object that has no mark `pers`. `Safe` excludes both.
- **Used by:** `rc_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: persistent objects keep their bytes.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_inc` of `lean.h` for one thread.

### <a id="RtLawsOn.dec"></a>`RtLawsOn.dec`

Releasing one reference does in memory what LNIR0 says. If it was the last, the object and all that only it holds are freed.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_dec`.
- **Domain:** The counts stay in the range where C counts (`Safe`). A persistent object (`m_rc = 0`) stands for a cell with the mark `pers`, which neither C nor LNIR0 counts or frees.
- **Outside the domain:** `no_laws_with_frozen_count` in `LeanNative/Proofs/Continuity/RtModel.lean`: without `Safe` the laws are false for a runtime that stops to count at a limit
- **Outside the domain:** The last release can run other code: the finalizer of an external object, or the code that ends a task or a promise. No premise names this case, so `Rel` must relate no heap in which it can happen. That `Rel` does so is a part of the assumption.
- **Used by:** `no_laws_with_frozen_count`; `rc_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: persistent objects keep their bytes.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_dec` and `lean_del_core`, and define `Rel` so that finalizers and tasks are excluded.

### <a id="RtLawsOn.get"></a>`RtLawsOn.get`

Reading an object field gives the pointer that stands there. It is borrowed, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get`.
- **Domain:** A constructor object (tag below 244), and an index in range.
- **Outside the domain:** `param_read` in `LeanNative/Proofs/Lowering/RtReads.lean`: a function that LCNF makes from Lean code can read field 0 of an array in LNIR0, so the condition on the run cannot be left out
- **Outside the domain:** For an array the first word after the header is its size, not an element.
- **Used by:** `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_get`, for the laws on addresses and the frame.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_ctor_get`: one load.

### <a id="RtLawsOn.getScalar"></a>`RtLawsOn.getScalar`

Reading a scalar field gives the bytes that stand there as a word, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get_uint8`, `lean_native_rt_ctor_get_uint16`, `lean_native_rt_ctor_get_uint32`, `lean_native_rt_ctor_get_uint64`.
- **Domain:** A constructor object, and an offset that is a multiple of the width. The check `rtCode` refuses the other offsets.
- **Outside the domain:** `rejects_unaligned` in `LeanNative/Proofs/Continuity/RtWitness.lean`: a read at an offset that is no multiple of the width: LNIR0 has a value, C leaves it undefined, and the laws leave the oracle free
- **Used by:** `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of the four functions, for the laws on addresses and the frame.
- **Since:** #509, #519.
- **How to remove or narrow it:** Verify the four functions of `lean.h` for a little-endian machine.

### <a id="RtLawsOn.tag"></a>`RtLawsOn.tag`

Reading the tag gives the tag of the object, or the low 32 bits of the number for an immediate. Memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_obj_tag`.
- **Domain:** Values for which LNIR0 has an answer: live objects and immediates.
- **Used by:** `objPre_step`; `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `obj_tag`, for the laws on addresses and the frame.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_obj_tag`.

### <a id="RtLawsOn.exclusive"></a>`RtLawsOn.exclusive`

The test for exclusive answers 1 exactly if the count in LNIR0 is 1 and the object is not persistent. Memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_exclusive_obj`.
- **Domain:** Values for which LNIR0 answers `isShared`: live objects with a count of at least 1. The law does not ask for `Safe`. A live cell with the mark `pers` never has the count 1.
- **Outside the domain:** A cell with count 0 has no answer in LNIR0. In C, `m_rc = 0` marks a persistent object, and the answer is 0.
- **Outside the domain:** An object that is shared between threads and has the count 1 in the heap: C returns 0. A persistent object to which the heap gives the count 1 and no mark `pers`: the same. So `Rel` must admit neither.
- **Used by:** `no_laws_with_frozen_count`; `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: the answer for persistent objects.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_is_exclusive`, with the relation of the counts in `Rel`.

### <a id="RtLawsOn.isScalar"></a>`RtLawsOn.isScalar`

The test for a scalar answers 1 for an immediate and 0 for a pointer to a live object. Memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_scalar`.
- **Domain:** Immediates that have a word (below 2^63), and pointers to live objects.
- **Used by:** `objPre_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: numbers and pointers.
- **Since:** #509.
- **How to remove or narrow it:** Follows from the definition of the pointers in `Rel`, if they are even: C looks at one bit.

### <a id="RtLawsOn.box"></a>`RtLawsOn.box`

Boxing a word gives the word that stands for the immediate, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box`.
- **Domain:** Words of type `i64` below 2^63.
- **Used by:** `letLit_step`; `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words below 2^63.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_box`: a shift and an or.

### <a id="RtLawsOn.unbox"></a>`RtLawsOn.unbox`

Unboxing an immediate gives the number, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox`.
- **Domain:** Immediates only. The law says nothing about a pointer. For a target with 64-bit pointers; on another it is false.
- **Used by:** `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word for a small number.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_unbox`: one shift.

### <a id="RtLawsOn.box32"></a>`RtLawsOn.box32`

Boxing a 32-bit word gives the immediate that LNIR0 says, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box_uint32`.
- **Domain:** Words of type `i32`.
- **Used by:** `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `box_uint32`, for the laws on addresses and types; no test compares the result with this law.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_box_uint32` on a 64-bit machine.

### <a id="RtLawsOn.unbox32"></a>`RtLawsOn.unbox32`

Unboxing to 32 bits gives the word that LNIR0 says, and memory is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox_uint32`.
- **Domain:** Values for which LNIR0 has an answer: immediates. For a target with 64-bit pointers; on another it is false.
- **Used by:** `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `unbox_uint32`, for the laws on addresses and types; no test compares the result with this law.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_unbox_uint32` on a 64-bit machine.

### <a id="RtLawsOn.ctor"></a>`RtLawsOn.ctor`

An allocation, or the reuse of a cell, together with the calls that fill the fields, does in memory what the one LNIR0 step says, or one of the calls does not return.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_alloc_ctor`, `lean_native_rt_reuse_or_alloc_ctor`, `lean_native_rt_ctor_set`, `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** Tag below 244, fewer than 256 object fields, fewer than 1024 bytes of scalars without gaps, a cell to reuse that is an immediate or a constructor object, and the counts stay in the range where C counts (`Safe`).
- **Outside the domain:** `array_reuse` in `LeanNative/Proofs/Lowering/RtReads.lean`: LNIR0 reuses the cell of an array; C frees it and takes new memory, so such a reuse is outside
- **Outside the domain:** A reuse releases the fields of the old cell, so `Rel` must exclude the same objects as for `dec`. The setters release nothing.
- **Outside the domain:** The tag 244 stands for a promise in C. The compiler accepts it; the check `rtEmitOK` refuses it.
- **Used by:** `ctor_step`; `grow`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the call that stores one object field.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the calls that store scalars; the two allocations are in `excluded`.
- **Since:** #509, #519.
- **How to remove or narrow it:** Verify `lean_alloc_ctor` and the setters. A law for each call alone would need a relation for cells that are half filled.

## <a id="SetterSpec"></a>`SetterSpec`

`LeanNative.Proofs.Passes.ScalarSetter.SetterSpec` in `LeanNative/Proofs/Passes/ScalarSetter.lean`.

If a scalar setter on a new object has a result, its argument was a word of the type of the field, and exactly this field has the new value.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** The cell that was allocated last, exclusive, at an offset that is the start of a field and a multiple of its width. That the word has the type of the field is a conclusion.
- **Outside the domain:** C cannot tell a word of type `i64` from one of type `usize`, so the outside semantics has to refuse the other type.
- **Used by:** `beforeCountdown_refinesUpFrom`; `collect_sim`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Transform.CopyForward`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.InlineGuard`, `LeanNative.Transform.PerceusReuse`, `LeanNative.Transform.Stop`, `LeanNative.Transform.UnboxScalarTuple`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for all four widths.
- **Since:** #327, #426, #519, #531.
- **How to remove or narrow it:** For words of the right type it is what `ShimAgree.sset` says, if the outside semantics has one result for each call. The type of the word would then be a premise.

## <a id="ObjSetterSpec"></a>`ObjSetterSpec`

`LeanNative.Proofs.Passes.UnpackExt.ObjSetterSpec` in `LeanNative/Proofs/Passes/UnpackExt.lean`.

Storing an object in a field of an exclusive constructor changes exactly that field: the call has a result with `Q` if and only if `Q` holds of that heap.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** A live object with count 1, a tag below 244, at most 255 fields, the index in range; the value is an object, which may be dead.
- **Used by:** `wide_step`.
- **Final theorems:** `runModule_refines`.
- **Compiler code:** `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: tags 0 to 243, up to 255 fields, freed objects and the object itself as the value.
- **Since:** #527.
- **How to remove or narrow it:** `SetterContract.lean` derives it from `ShimAgree.oset` for live values. What is left is a stored pointer to a dead object. For the other pointers `setter_adds` shows that it does not follow.

## <a id="UnpackLawful"></a>`UnpackLawful`

`LeanNative.Proofs.Passes.UnpackLoopsPass.UnpackLawful` in `LeanNative/Proofs/Passes/UnpackWitness.lean`.

What the stage `unpackLoops` needs: it leaves the module as it is, or the setter of object fields obeys `ObjSetterSpec` and the module calls only functions whose laws are assumed.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** All modules; for one that the stage does not change it holds without an assumption. `Measure.lean` evaluates the parts that a program decides; no build does.
- **Used by:** `unpackLoops_modRefines_own`; `unpackLoops_refinesUpFrom`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`.
- **Compiler code:** `LeanNative.Transform.Pipeline`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the part about C.
- **Since:** #527.
- **How to remove or narrow it:** The two parts about names are decided for each module. The part about C is `ObjSetterSpec`.
