# Runtime laws of the final theorems, and what meets them

Base: `1f35c704`. Made from `verification/continuity/runtime-laws.json` (the column *n* is the number of final theorems that take the law there) and from reading the statements.
*Met today by* describes the base, before the joint model. *Conflict* says which other law speaks of the same call, and what a common model has to do. The result of the attempt to refute is at the end.

Short names of final theorems: `build_emit_llvm_rt_from` is the strongest theorem for an optimized and emitted module; `lcnf_build_emit_llvm_sim_fn_from` and `lcnf_pipeline_emit_llvm_sim_fn` start from LCNF; `pipeline_emit_llvm_rt_counts` counts references in memory.

| law | n | needed by, for example | met today by | conflict suspected |
|---|---|---|---|---|
| `ArrayShimSpec.mkEmpty` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.mkArray` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.pushImm` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | The law has two outcomes (in place, moved). The C code picks one from the capacity, which the heap does not show. So `ext` must ask for both, and the emitted code may pick. |
| `ArrayShimSpec.fgetImm` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.ugetImm` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.fsetPost` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.fsetReplaceImm` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | The law forbids an answer that depends on the other elements. A guard on the element that is replaced is allowed. |
| `ArrayShimSpec.usetExclImm` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `ArrayShimSpec.arraySize` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | With `RangeShimSpec.size`, see there |
| `ArrayShimSpec.arrayGetSize` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | With `RangeShimSpec.size`: `arrayModel` answers up to 2^63-1, the range law allows 2^61-1. Two laws, one function: the joint model needs the smaller bound. |
| `ArrayShimSpec.pureQuery` | 17 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `ArrayShim.arrayModel` (answers all; not related to memory). `RtWitness.laws_together` and `UnpackWitness.model2` only because no array function has a result there | none |
| `RangeShimSpec.test` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `PipelineRefines.model'`, `UnpackWitness.model2`, `RangeSpecWitness.model`, `RtUnbox.anyWord` | With `RtLawsOn.ext`: memory holds `unit` and the number 0 in the same word. The law asks nothing for `unit`, but the present witnesses answer 0 there and 1 for the number 0. So none of them can be the meaning of a declared `is_scalar`. |
| `RangeShimSpec.unbox` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `PipelineRefines.model'`, `UnpackWitness.model2`, `RangeSpecWitness.model`, `RtUnbox.anyWord` | With `RtLawsOn.ext`: the older law was refuted (`RtUnbox.fixed_refused`), today's holds with it (`unbox_laws`). |
| `RangeShimSpec.box` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `PipelineRefines.model'`, `UnpackWitness.model2`, `RangeSpecWitness.model`, `RtUnbox.anyWord` | With `RtLawsOn.ext`: an answer `.imm n` with n >= 2^63 has no machine value. A guard is needed. |
| `RangeShimSpec.arith` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `RangeSpecWitness.model` | Same guard for `nat_add` and `nat_mul`. |
| `RangeShimSpec.cmp` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `RangeSpecWitness.model` | none |
| `RangeShimSpec.ofNat` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `RangeSpecWitness.model` | none |
| `RangeShimSpec.toNat` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `RangeSpecWitness.model` | none |
| `RangeShimSpec.size` | 19 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | only without an answer | With `ArrayShimSpec.arraySize`, `arrayGetSize`: see there |
| `SumLaw` | 0 | no final theorem; `stay_ok`, which says when a loop needs no way back | none before `joint` | none: a sum of numbers points to nothing |
| `SetterSpec` | 30 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn`, `pipeline_emit_llvm_rt_counts` | `ScalarSetter.model`; `model2` only without an answer | With `ShimAgreeOn.sset`: both give the heap after the same store, one by fields, one by bytes. |
| `ObjSetterSpec` | 8 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from` (through `UnpackLawful`) | `UnpackWitness.model2` | With `ShimAgreeOn.oset`: same call, the one law is "if and only if". |
| `ObjDeleteSpec` (later than the base) | see the registry | `optimizeAll_refinesUp` (through `UnpackLawful`) | `UnpackWitness.model2`, `Joint` | With `ShimAgreeOn.del`: it follows from it with `ExternDet` and `ExternSerial` (`delete_of_shims`); without `ExternSerial` it does not (`DeleteContract.delete_adds`). |
| `NatWordSpec` (later than the base) | see the registry | `optimizeAll_refinesUp` (through `UnpackLawful`) | `UnpackWitness.model2`, `Joint` | With `NatShimSpec.cast`: it is one direction of it (`natWord_of_cast`). |
| `UnpackLawful` | 7 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from` | `UnpackWitness.model2` | none |
| `callsLawful` | 16 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | every witness with `A := fun _ => true` | none |
| `ExtRenameOn` | 32 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `arrayModel`, `model2`, `PipelineRefines.model'`, each for its own functions | With `RangeShimSpec.unbox`: a word from the address is not stable under renaming. The law "any word" is. |
| `ExtRenameFrom` | 14 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `arrayModel`, `model2`, `PipelineRefines.model'`, each for its own functions | none beyond `ExtRenameOn` |
| `ExtDeadOn` | 2 | `optimizeAll_refinesUp`, `optimizeModule_refinesUp`; the final theorems for emitted code take `ExtDeadOnFrom` | `arrayModel`, `model2`, `PipelineRefines.model'`, each for its own functions | none beyond `ExtRenameOn` |
| `ExtDeadOnFrom` | 14 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `arrayModel`, `model2`, `PipelineRefines.model'`, each for its own functions | none beyond `ExtRenameOn` |
| `ExtNorm` | 31 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | as above | With `RtLawsOn`: none |
| `ObjExt` | 21 | `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`, `pipeline_emit_llvm_rt_counts` | `model2`, `RangeSpecWitness.model` | none |
| `RtLawsOn.ext` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `ExtFits` with `RtModel.model`; for `unbox` `RtUnbox.unbox_laws` | `ExtFits` refuses tables with the names `box`, `unbox`, `is_scalar`, `ctor_set` (a limit of the helper, not of the law), and functions with a `usize` result. |
| `RtLawsOn.wf` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.inj` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.inc` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.dec` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.get` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.getScalar` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.tag` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.exclusive` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.isScalar` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.box` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.unbox` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.box32` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.unbox32` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `RtLawsOn.ctor` | 3 | `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts` | `RtModel.model_laws`, `RtWitness.laws_together` | none |
| `ExtRaises` | 1 | `pipeline_emit_llvm_rt_counts` | `RtCountWitness` | none |
| `ExtTags` | 1 | `pipeline_emit_llvm_rt_counts` | `RtCountWitness` | none |
| `ShimAgreeOn.ext` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | A check of names, not of C. |
| `ShimAgreeOn.oset` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | see `ObjSetterSpec` |
| `ShimAgreeOn.uset` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | none |
| `ShimAgreeOn.sset` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | see `SetterSpec` |
| `ShimAgreeOn.setTag` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | none |
| `ShimAgreeOn.del` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestScalarWitness.shimN`, `StoreWitness.arrayC`; neither meets the laws of the passes | With `ExtOwnSig`, both premises of `lcnf_pipeline_emit_llvm_sim_fn`. The law asks for an answer also for a cell with more than one reference, and the cell is gone after it. If the signature has a row for `del_object`, the ownership law asks that the remaining references are still counted. That is false after the call. No contradiction if the table has no row for it. |
| `OracleAgree` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestPartWitness`; they relate the oracle of the source program to `ext` | none: the source oracle is chosen after `ext` |
| `ApplyAgree` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestPartWitness`; they relate the oracle of the source program to `ext` | none: the source oracle is chosen after `ext` |
| `ExtResultsConform` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestPartWitness`; they relate the oracle of the source program to `ext` | none: the source oracle is chosen after `ext` |
| `ApplyResultsConform` | 11 | `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn` | `IngestPartWitness`; they relate the oracle of the source program to `ext` | none: the source oracle is chosen after `ext` |
| `ExternDet` | 15 | `lcnf_pipeline_emit_llvm_sim_fn` | `UnpackOwn.model2_det` | With the two outcomes of a push and any word of `unbox`: both are "for all outcomes", so the law holds. |
| `ExternSerial` | 2 | `installPar_*` | - | With `ShimAgreeOn.del`, see there |
| `ExtOwnSig` | 14 | `lcnf_pipeline_emit_llvm_sim_fn` | `UnpackOwn.loop_own`, table without rows | see `ShimAgreeOn.del` |
| `RowLaw` | 1 | `extOwnSig_tableSig` | `OwnTable.rowLaw_const`, a model that returns the immediate number 0 and leaves the heap alone. The law speaks of one row, so a table without rows says nothing about it | see `ShimAgreeOn.del` |

## What the joint model meets

`Joint.joint_together` (`LeanNative/Proofs/Continuity/JointTogether.lean`) proves the laws of the table above, except three, for one model of the
outside functions, `joint`, and one module, `program`. It shows that these laws are consistent. It does not show that the C code
of the runtime obeys them. The three: `RowLaw` is not shown for `joint` and any row; `ExtDeadOn` is not in the theorem, which has
`ExtDeadOnFrom`, but `joint_dead` (`JointModel.lean`) proves the same property for `joint` and every function;
`SumLaw` is no premise of a final theorem, and `joint_sum` (`JointModel.lean`) proves it for `joint`.

- **The functions answer.** `array_calls`, `nat_calls` and `store_calls` (`JointCalls.lean`) give one call with a result for each
  function that the laws of the stages and of the stores name, except `byte_array_size` and `string_utf8_byte_size`.
- **Three stages change the module.** `stages_change` (`JointWitness.lean`): `unpackLoops` adds a worker for the loop, `UnboxScalarArray` removes a local array,
  and `RangeSpec` adds the calls of `is_scalar` and `unbox`. Decided by evaluation. What the other stages do to it is not examined.
- **A final theorem is applied, with all premises proved.** `program_returns` (`JointFinal.lean`) uses `build_emit_llvm_rt_from`: the emitted code returns
  the number 19 from some number of steps on. `program_counts` (`JointCounts.lean`) uses `pipeline_emit_llvm_rt_counts`.

What holds only in a weak form, or is not shown:

- No final theorem that starts from LCNF (`lcnf_*`) is applied. Only their premises about the runtime are met together with the others.
- Closure calls have no meaning in the source program, so `ApplyAgree` and `ApplyResultsConform` hold without a call.
- `ExtOwnSig` is shown for the ownership table without rows, where it holds for every oracle.
- The elements that the array functions store or return are immediate numbers. A push and a write with a `usize` index answer only if all elements are
  immediate numbers; a read and a write with a `Nat` index only need it of the element in question, and the size needs nothing of the elements.
  A push or a write answers only for an array with one reference.
- In `program_counts` a call may stop if the memory of the model is full, and the bounds leave out the loop function `go`.
- `joint` has no answer for `byte_array_size` and `string_utf8_byte_size`. `RangeShimSpec.size` only speaks of calls with a result, so it asks nothing for them.
- The law of the declared functions, `RtLawsOn.ext`, is shown for the 24 functions of `Joint.table`. Functions with a `usize` argument or
  result are not among them, and neither are `uint8_to_nat`, `del_object` and the functions that write a constructor.
- `program_returns` says that a number of steps exists, not which one.

## Laws outside this witness

These rows of the register belong to other theorems. No final theorem for an optimized and emitted module takes them with the laws above.

| law | taken by |
|---|---|
| `LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec.test` | no final theorem |
| `LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec.unbox` | no final theorem |
| `LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec.eq` | no final theorem |
| `LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec.sub` | no final theorem |
| `LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec.cast` | no final theorem |
| `ThreadRules.LL.Runtime.own_keep` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Runtime.alloc` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Runtime.set` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Runtime.get` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Runtime.dec` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Threads.none` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Threads.call` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Threads.work` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Threads.create` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `ThreadRules.LL.Threads.join` | `threads_ok`, `threads_ok_checked`, `threads_ok_fold` |
| `LeanNative.Replace.Contracts.outside` | `arrayWrapper_ok` |
| `LeanNative.Replace.Contracts.size` | `arrayWrapper_ok` |
| `LeanNative.Replace.Contracts.toNat` | `arrayWrapper_ok` |
| `LeanNative.Replace.Contracts.empty` | `arrayWrapper_ok` |
| `LeanNative.Replace.Contracts.cpuWord` | `arrayWrapper_ok` |
| `LeanNative.Replace.Contracts.entry` | `arrayWrapper_ok` |
| `LeanNative.Proofs.Passes.HeapRename.ExtRename` | `installPar_refines` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimOwn` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimBox64` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimProj` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimSGet` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimBox32` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimAllocS` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimCSet` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `LeanNative.Proofs.Lowering.ObjRel.ShimSSet` | `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` |
| `ThreadRules.Ordinary` | `installPar_observes`, `installPar_refines` |
| `LeanNative.Replace.OutsideOK` | `every_call_words`, `installed_program` |

## Result of the attempt to refute

No contradiction was found. The laws of the stages and of the ingested code are proved for one oracle, `Joint.joint`
(`LeanNative/Proofs/Continuity/JointModel.lean`), and each function that they name, except two sizes (see above), has one call with a result there
(`JointCalls.lean`: `array_calls`, `store_calls`, `nat_calls`). These are the points where a contradiction was sought:

| pair of laws | what was tried | result |
|---|---|---|
| `RtLawsOn.ext` with `is_scalar` declared, and the earlier witnesses | the unit value and the number 0 are the same pointer, 1 | A model that answers 0 for unit and 1 for the number 0 does not have `RtLaws`, if some memory is related to the heap, the heap is safe and the call may not stop (`isScalar_unit`). The laws ask nothing for unit, so they do not contradict each other. `joint` has no answer for unit. |
| `RangeShimSpec.box`, `.arith`, and the value relation | numbers from 2^63 on are no immediate values in memory | The laws only name smaller results. `joint` has no answer for the others. |
| `RangeShimSpec.size` and `ArrayShimSpec.arrayGetSize` | two bounds for one function, 2^61-1 and 2^63-1 | The smaller bound meets both (`Joint.Bound`). |
| `SetterSpec` and `ShimAgreeOn.sset`; `ObjSetterSpec` and `ShimAgreeOn.oset` | the same store, once by fields and once by bytes | One function, `Joint.store`, meets all four. |
| `ArrayShimSpec.fsetReplaceImm` | an answer that depends on the other elements | Forbidden by the law. `joint` looks only at the element that it replaces. |
| `ArrayShimSpec.pushImm` and `RtLawsOn.ext` | C picks in place or moved, and the heap does not show the capacity | The semantics allows both outcomes, and the emitted code takes one. |
| `RangeShimSpec.unbox` and `RtLawsOn.ext` | the word of a pointer depends on the address | Today's law allows any word. An answer guarded by the kind of the value would break `RangeShimSpec.unbox`. |
| `ShimAgreeOn.del` and `ExtOwnSig` | `del_object` removes a cell that others may still point to | A row for `del_object` in the ownership table was not examined further. With the empty table `ExtOwnSig` holds for every oracle (`extOwnSig_empty`). |

The search was by reading the statements and by building the model. It is not a proof that there is no further conflict with a
law that is not in the joint theorem.
