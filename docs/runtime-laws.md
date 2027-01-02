# Register of runtime laws

<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/runtime-laws.json. -->

**Each row is an assumption. No row is proved of the linked C code.** The theorems of the package `main` in the [map](proof-continuity-map.md) take statements about the C runtime, and about other code outside the module, as premises. This page has one row for each of these that is known. Of a structure of laws each field that is an assumption has its own row, and the map points to it. 4 fields are no assumption, but what the others speak about, and have no row: `Runtime.Own`, `Runtime.Room`, `Threads.Live`, `Threads.cost`. The 5 rows of `NatShimSpec` are laws that no theorem of the map takes: they belong to a pass that the pipeline does not run. No theorem of the map takes `SumLaw` either: it is a premise of `RangeSpecBack.stay_ok`, which has no entry there.

**Whether a statement is missing here is checked only by a search by the form of types, which can miss a premise.** What counts are the hypotheses of the theorem itself: `map.json` lists them, also those inside the definitions that the statement unfolds, and `--check-premises` compares each, and a hash of the whole statement, with the compiled theorem. That comparison does not use this search.

**The laws of the final theorems for an optimized and emitted module do not contradict each other.** One model made in Lean meets them together: `Joint.joint_together` in `LeanNative/Proofs/Continuity/JointTogether.lean`. This says nothing about C. [The table of these laws](research/joint-witness/LAWS.md) names what holds there only in a weak form, and the laws that belong to other theorems and are not part of it.

96 laws, by kind:

- **behaviour of C** (74): what the C function does with arguments of the domain.
- **domain clause** (13): it also says for which arguments the outside semantics `ext` has a result; C does not decide that.
- **invariant of the representation** (6): a condition on the relation between a heap and the memory.
- **namespace check** (3): a condition on the names in a module; it says nothing about C.

- *Outside the domain* gives examples for which the statement would be false, or that C leaves undefined. The Lean theorem is named where there is one; the other examples come from reading the C code or from single runs.
- *Used by*, *final theorems* and *compiler code* are computed from the compiled project, by the rules that follow. *Used by*: each declaration whose statement or proof names the law, or a definition that unfolds to it, or takes its structure apart; not one that only builds the structure or passes the whole of it on. A *final theorem* is one of the package `main` in the map with the law in its premises, unfolded through structures and definitions; its proof may not need the law.
- *Compiler code*: the modules of the compiler with a text in which the name of the C function stands as a whole word, or whose last word is the beginning of the name and longer than `lean_native_rt_`; also through a constant that is such a text or a table of them. The module may emit a call or only recognise one. So a function can be listed that the module does not call; a name put together from the bare prefix and another text is not found.
- A test shows single runs. It proves nothing.
- The check hashes each statement and the 451 definitions of the project behind the statements: what a statement names, and what the type or the body of such a definition names in turn; of a theorem only its type. It stops at three passes of the compiler, `Transform.unpackLoops`, `InlineGuard.runModule`, `CopyForward.runModule`: their own type and body are hashed, but what only their bodies name is not. A change there can change when `UnpackLawful` or `callsLawful` asks for something, not what it then says about C.
- **Not read:** the premises of the theorems in the other packages of the map, `image` (`verification/machine-code/image`), `arm64` (`verification/machine-code/arm64/entry`), `x86` (`verification/machine-code/x86-64/entry`), `arm64-plans` (`verification/machine-code/arm64/plans`). They can speak about outside functions without a row here: `Entry.wrapper_on_machine` in `x86` does, with `Entry.Others`.

| Law | Kind | C functions | Used by | Final theorems | PR |
|---|---|---|---|---|---|
| [`ShimAgreeOn.ext`](#ShimAgreeOn.ext) | namespace check | `ctor_set`, `ctor_set_usize`, `ctor_set_tag`, `del_object`, `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 7 | 11 | #268, #526 |
| [`ShimAgreeOn.oset`](#ShimAgreeOn.oset) | behaviour of C | `ctor_set` | 10 | 11 | #268, #441 |
| [`ShimAgreeOn.uset`](#ShimAgreeOn.uset) | behaviour of C | `ctor_set_usize` | 8 | 11 | #268, #441 |
| [`ShimAgreeOn.sset`](#ShimAgreeOn.sset) | behaviour of C | `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 8 | 11 | #268, #441 |
| [`ShimAgreeOn.setTag`](#ShimAgreeOn.setTag) | behaviour of C | `ctor_set_tag` | 8 | 11 | #268, #441 |
| [`ShimAgreeOn.del`](#ShimAgreeOn.del) | behaviour of C | `del_object` | 9 | 11 | #526, #531 |
| [`ArrayShimSpec.mkEmpty`](#ArrayShimSpec.mkEmpty) | behaviour of C | `mk_empty_array_with_capacity` | 8 | 19 | #529 |
| [`ArrayShimSpec.mkArray`](#ArrayShimSpec.mkArray) | behaviour of C | `mk_array` | 9 | 19 | #529 |
| [`ArrayShimSpec.pushImm`](#ArrayShimSpec.pushImm) | behaviour of C | `array_push` | 9 | 19 | #529 |
| [`ArrayShimSpec.fgetImm`](#ArrayShimSpec.fgetImm) | behaviour of C | `array_fget_borrowed`, `array_fget` | 9 | 19 | #529 |
| [`ArrayShimSpec.ugetImm`](#ArrayShimSpec.ugetImm) | domain clause | `array_uget_borrowed`, `array_uget` | 8 | 19 | #529 |
| [`ArrayShimSpec.fsetPost`](#ArrayShimSpec.fsetPost) | domain clause | `array_fset` | 7 | 19 | #529 |
| [`ArrayShimSpec.fsetReplaceImm`](#ArrayShimSpec.fsetReplaceImm) | behaviour of C | `array_fset` | 9 | 19 | #529 |
| [`ArrayShimSpec.usetExclImm`](#ArrayShimSpec.usetExclImm) | domain clause | `array_uset` | 8 | 19 | #529 |
| [`ArrayShimSpec.arraySize`](#ArrayShimSpec.arraySize) | behaviour of C | `array_size` | 9 | 19 | #529 |
| [`ArrayShimSpec.arrayGetSize`](#ArrayShimSpec.arrayGetSize) | behaviour of C | `array_get_size` | 9 | 19 | #529 |
| [`ArrayShimSpec.pureQuery`](#ArrayShimSpec.pureQuery) | behaviour of C | `array_fget_borrowed`, `array_size`, `array_get_size` | 8 | 19 | #529 |
| [`RangeShimSpec.test`](#RangeShimSpec.test) | behaviour of C | `is_scalar` | 7 | 22 | #433 |
| [`RangeShimSpec.unbox`](#RangeShimSpec.unbox) | behaviour of C | `unbox` | 6 | 22 | #433 |
| [`RangeShimSpec.box`](#RangeShimSpec.box) | behaviour of C | `box` | 8 | 22 | #433 |
| [`RangeShimSpec.arith`](#RangeShimSpec.arith) | behaviour of C | `nat_add`, `nat_sub`, `nat_mul`, `nat_div`, `nat_mod` | 7 | 22 | #433 |
| [`RangeShimSpec.cmp`](#RangeShimSpec.cmp) | behaviour of C | `nat_dec_lt`, `nat_dec_le`, `nat_dec_eq` | 7 | 22 | #433 |
| [`RangeShimSpec.ofNat`](#RangeShimSpec.ofNat) | behaviour of C | `uint8_of_nat`, `uint32_of_nat`, `uint64_of_nat`, `usize_of_nat` | 6 | 22 | #433 |
| [`RangeShimSpec.toNat`](#RangeShimSpec.toNat) | domain clause | `uint8_to_nat`, `uint16_to_nat`, `uint32_to_nat`, `uint64_to_nat`, `usize_to_nat` | 6 | 22 | #433 |
| [`RangeShimSpec.size`](#RangeShimSpec.size) | domain clause | `array_get_size`, `byte_array_size`, `string_utf8_byte_size` | 6 | 22 | #433 |
| [`NatShimSpec.test`](#NatShimSpec.test) | behaviour of C | `is_scalar` | 1 | 0 | #317 |
| [`NatShimSpec.unbox`](#NatShimSpec.unbox) | behaviour of C | `unbox` | 1 | 0 | #317 |
| [`NatShimSpec.eq`](#NatShimSpec.eq) | behaviour of C | `nat_dec_eq` | 1 | 0 | #317 |
| [`NatShimSpec.sub`](#NatShimSpec.sub) | behaviour of C | `nat_sub` | 1 | 0 | #317 |
| [`NatShimSpec.cast`](#NatShimSpec.cast) | behaviour of C | `uint64_of_nat` | 2 | 0 | #317 |
| [`RtLawsOn.wf`](#RtLawsOn.wf) | invariant of the representation | none, it is about `Rel` | 9 | 3 | #509 |
| [`RtLawsOn.inj`](#RtLawsOn.inj) | invariant of the representation | none, it is about `Rel` | 7 | 3 | #509 |
| [`RtLawsOn.ext`](#RtLawsOn.ext) | behaviour of C | each function that the table `sig` of the theorem declares | 10 | 3 | #509 |
| [`RtLawsOn.inc`](#RtLawsOn.inc) | behaviour of C | `inc` | 6 | 3 | #509 |
| [`RtLawsOn.dec`](#RtLawsOn.dec) | behaviour of C | `dec` | 7 | 3 | #509 |
| [`RtLawsOn.get`](#RtLawsOn.get) | behaviour of C | `ctor_get` | 6 | 3 | #509 |
| [`RtLawsOn.getScalar`](#RtLawsOn.getScalar) | behaviour of C | `ctor_get_uint8`, `ctor_get_uint16`, `ctor_get_uint32`, `ctor_get_uint64` | 6 | 3 | #509, #519 |
| [`RtLawsOn.tag`](#RtLawsOn.tag) | behaviour of C | `obj_tag` | 7 | 3 | #509 |
| [`RtLawsOn.exclusive`](#RtLawsOn.exclusive) | behaviour of C | `is_exclusive_obj` | 7 | 3 | #509 |
| [`RtLawsOn.isScalar`](#RtLawsOn.isScalar) | behaviour of C | `is_scalar` | 6 | 3 | #509 |
| [`RtLawsOn.box`](#RtLawsOn.box) | behaviour of C | `box` | 7 | 3 | #509 |
| [`RtLawsOn.unbox`](#RtLawsOn.unbox) | behaviour of C | `unbox` | 4 | 3 | #509 |
| [`RtLawsOn.box32`](#RtLawsOn.box32) | behaviour of C | `box_uint32` | 6 | 3 | #509 |
| [`RtLawsOn.unbox32`](#RtLawsOn.unbox32) | behaviour of C | `unbox_uint32` | 6 | 3 | #509 |
| [`RtLawsOn.ctor`](#RtLawsOn.ctor) | behaviour of C | `alloc_ctor`, `reuse_or_alloc_ctor`, `ctor_set`, `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 7 | 3 | #509, #519 |
| [`Runtime.own_keep`](#Runtime.own_keep) | invariant of the representation | none, it is about `Own` | 5 | 5 | #312, #365 |
| [`Runtime.alloc`](#Runtime.alloc) | behaviour of C | `alloc_ctor` | 1 | 5 | #312, #365 |
| [`Runtime.set`](#Runtime.set) | behaviour of C | `ctor_set_uint64` | 1 | 5 | #312, #365 |
| [`Runtime.get`](#Runtime.get) | behaviour of C | `ctor_get_uint64` | 1 | 5 | #312, #365 |
| [`Runtime.dec`](#Runtime.dec) | behaviour of C | `dec` | 1 | 5 | #312, #365 |
| [`Threads.none`](#Threads.none) | invariant of the representation | none, it is about `Live` | 2 | 5 | #365 |
| [`Threads.call`](#Threads.call) | invariant of the representation | each function in `H`, all of `Runtime` | 1 | 5 | #365 |
| [`Threads.work`](#Threads.work) | invariant of the representation | none, the parent calls a function of the module | 0 | 5 | #365 |
| [`Threads.create`](#Threads.create) | behaviour of C | `pthread_create` | 1 | 5 | #365 |
| [`Threads.join`](#Threads.join) | behaviour of C | `pthread_join` | 1 | 5 | #365 |
| [`Contracts.outside`](#Contracts.outside) | namespace check | `array_size`, `usize_to_nat`, `mk_empty_array_with_capacity` | 1 | 1 | #405 |
| [`Contracts.size`](#Contracts.size) | behaviour of C | `array_size` | 1 | 1 | #405 |
| [`Contracts.toNat`](#Contracts.toNat) | behaviour of C | `usize_to_nat` | 1 | 1 | #405 |
| [`Contracts.empty`](#Contracts.empty) | domain clause | `mk_empty_array_with_capacity` | 1 | 1 | #405 |
| [`Contracts.cpuWord`](#Contracts.cpuWord) | domain clause | the function `cpuWord` of the wrapper | 1 | 1 | #405 |
| [`Contracts.entry`](#Contracts.entry) | behaviour of C | the function `entry` of the wrapper | 1 | 1 | #405 |
| [`SumLaw`](#SumLaw) | behaviour of C | `nat_add` | 3 | 0 | #554 |
| [`SetterSpec`](#SetterSpec) | behaviour of C | `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 97 | 32 | #327, #426, #519, #531 |
| [`ObjSetterSpec`](#ObjSetterSpec) | behaviour of C | `ctor_set` | 14 | 8 | #527 |
| [`ObjDeleteSpec`](#ObjDeleteSpec) | behaviour of C | `del_object` | 10 | 8 | #526 |
| [`NatWordSpec`](#NatWordSpec) | behaviour of C | `uint64_of_nat` | 10 | 8 | #317 |
| [`UnpackLawful`](#UnpackLawful) | domain clause | `ctor_set`, `del_object`, `is_scalar`, `uint64_of_nat`, `box`, `unbox`, `nat_add`, `nat_sub`, `nat_mul`, `nat_div`, `nat_mod`, `nat_dec_lt`, `nat_dec_le`, `nat_dec_eq`, `uint8_of_nat`, `uint32_of_nat`, `usize_of_nat`, `uint8_to_nat`, `uint16_to_nat`, `uint32_to_nat`, `uint64_to_nat`, `usize_to_nat`, `array_get_size`, `byte_array_size`, `string_utf8_byte_size` | 17 | 7 | #527 |
| [`callsLawful`](#callsLawful) | namespace check | the functions of the set `A` that the theorem takes | 24 | 16 | #405 |
| [`ExtRename`](#ExtRename) | behaviour of C | all outside functions of the program | 127 | 5 | #86 |
| [`ExtRenameOn`](#ExtRenameOn) | behaviour of C | each function in the set `A` of the theorem | 96 | 32 | #405 |
| [`ExtRenameFrom`](#ExtRenameFrom) | behaviour of C | each function in the set `A` of the theorem | 24 | 14 | #502 |
| [`ExtDeadOn`](#ExtDeadOn) | behaviour of C | each function in the set `A` of the theorem | 18 | 2 | #405 |
| [`ExtDeadOnFrom`](#ExtDeadOnFrom) | behaviour of C | each function in the set `A` of the theorem | 22 | 14 | #502 |
| [`ExtDeadFrom`](#ExtDeadFrom) | behaviour of C | all outside functions of the program | 15 | 1 | #502 |
| [`ExtNorm`](#ExtNorm) | domain clause | each outside function | 125 | 34 | #69 |
| [`ObjExt`](#ObjExt) | behaviour of C | each outside function | 47 | 22 | #433 |
| [`ExternDet`](#ExternDet) | domain clause | each outside function | 70 | 15 | #7 |
| [`ExternSerial`](#ExternSerial) | domain clause | each outside function | 19 | 2 | #7 |
| [`ExtOwnSig`](#ExtOwnSig) | behaviour of C | each function to which the table `extSig` gives a row | 59 | 14 | #133 |
| [`RowLaw`](#RowLaw) | behaviour of C | the function of the row, one of 101 in `ownership.json` | 5 | 1 | #452 |
| [`OracleAgree`](#OracleAgree) | domain clause | each callee in the table of the theorem | 67 | 11 | #268 |
| [`ApplyAgree`](#ApplyAgree) | behaviour of C | `apply_1`, `apply_2`, `apply_3`, `apply_4`, `apply_5`, `apply_6`, `apply_7`, `apply_8`, `apply_9`, `apply_10`, `apply_11`, `apply_12`, `apply_13`, `apply_14`, `apply_15`, `apply_16` | 51 | 11 | #517 |
| [`ExtResultsConform`](#ExtResultsConform) | behaviour of C | each callee in the table of the theorem | 56 | 11 | #268 |
| [`ApplyResultsConform`](#ApplyResultsConform) | behaviour of C | `apply_1`, `apply_2`, `apply_3`, `apply_4`, `apply_5`, `apply_6`, `apply_7`, `apply_8`, `apply_9`, `apply_10`, `apply_11`, `apply_12`, `apply_13`, `apply_14`, `apply_15`, `apply_16` | 52 | 11 | #517 |
| [`ExtRaises`](#ExtRaises) | behaviour of C | each function to which `grow` gives a bound | 10 | 1 | #508 |
| [`ExtTags`](#ExtTags) | behaviour of C | each function in the set `ok` of the theorem | 13 | 1 | #508 |
| [`ShimOwn`](#ShimOwn) | behaviour of C | `inc`, `dec` | 39 | 6 | #182 |
| [`ShimBox64`](#ShimBox64) | behaviour of C | `box`, `unbox` | 34 | 6 | #405 |
| [`ShimProj`](#ShimProj) | behaviour of C | `ctor_get` | 31 | 6 | #191 |
| [`ShimSGet`](#ShimSGet) | behaviour of C | `ctor_get_uint8`, `ctor_get_uint16`, `ctor_get_uint32`, `ctor_get_uint64` | 39 | 6 | #198 |
| [`ShimBox32`](#ShimBox32) | behaviour of C | `box_uint32`, `unbox_uint32` | 37 | 6 | #202 |
| [`ShimAllocS`](#ShimAllocS) | behaviour of C | `alloc_ctor` | 40 | 6 | #200 |
| [`ShimCSet`](#ShimCSet) | behaviour of C | `ctor_set` | 39 | 6 | #201 |
| [`ShimSSet`](#ShimSSet) | behaviour of C | `ctor_set_uint8`, `ctor_set_uint16`, `ctor_set_uint32`, `ctor_set_uint64` | 43 | 6 | #198 |
| [`Ordinary`](#Ordinary) | domain clause | none, it is about the names that `E` knows | 2 | 2 | #365 |
| [`OutsideOK`](#OutsideOK) | behaviour of C | each function outside the module that it calls | 3 | 2 | #394 |

## Premises without a row

The check searches the premises of the package `main` for outside functions by the form of their types. What it finds must have a row or stand in the list below. It can miss a premise; the limits that are known:

- The form: a function of three arguments or more, of which some argument is followed by a list, with at least one more behind it. The type is read whole: with the arguments that a definition hides, and with those that are written out. An argument, a variable or a field counts if the form begins at its first argument, whatever the function gives, or if the end has the form too: a `Prop` whose last argument is a function (a condition on the results), or an `Option` of results with a field of the type of the last argument (the state), which stands directly behind the list. Data counts if a constructor of its type holds such a function, at any depth, with the parameters of the type put in.
- A constant is reported if it takes such a function or such data, or gives one; `Settled.speaks` and `Settled.gives` in `proof_map.py` decide it. What a constant gives is read more narrowly than what it takes. Among those that take no such function and no such data, two kinds are known to be missed: an ordinary definition with all arguments written out whose result is something else, such as a number, and one that gives a `Prop` but whose last argument is no function.
- A theorem is not reported. Nor is a field that is a number, stored in data beside outside functions; an ordinary definition that takes such data and gives a number is.
- A relation of another form is not recognised, such as a call trace of the interpreter, a law without the list of arguments, or a relation whose state or condition stands before the list.
- A polymorphic constant is judged by its own type, without what a premise puts in for the parameter; the premise that uses it is judged with it.
- A definition that only speaks about all outside functions inside its body is not reported. What Lean makes for a declaration, such as a case split, is reported under no name; the declaration itself is judged.
- What a law says with outside functions stands in its row and is not reported apart.
- A reason for a name holds in every premise in which the name stands.

These finds have no row:

- `LeanNative.Semantics.OmniEval`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `LeanNative.Semantics.LCNFImpure.LCNFEvalOn`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `LeanNative.Semantics.LCNFImpure.LCNFEval`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `ThreadRules.LL.Calls`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `ThreadRules.LL.Gives`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `LeanNative.Proofs.Ingest.srcRunsOn`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `LeanNative.Proofs.Ingest.tgtRuns`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does.
- `LeanNative.Proofs.Ingest.srcOutOn`: the outside functions of the source, together with the functions of the program that were not chosen.
- `LeanNative.Semantics.ProgEnv.extCall`: the field of a program that holds the outside functions.
- `LeanNative.Semantics.LCNFImpure.LProg.extCall`: the field of a program that holds the outside functions.
- `LeanNative.Semantics.LCNFImpure.LProg.applyCall`: the field of a source program that holds the calls of closures.
- `LeanNative.Proofs.Lowering.RtSim.Inv`: a condition on the run of the program, which the theorem asks of the caller.
- `LeanNative.Proofs.Lowering.RtSim.Keeps`: a condition on the run of the program, which the theorem asks of the caller.
- `LeanNative.Proofs.Lowering.RtSim.ReadsIn`: a condition on the run of the program, which the theorem asks of the caller.
- `LeanNative.Proofs.Lowering.RtSim.ReadsCtors`: a condition on the run of the program, which the theorem asks of the caller.
- `LeanNative.Proofs.Lowering.ObjRel.ObjShims`: the conjunction of the eight laws `Shim…`, each of which has a row.
- `LeanNative.Proofs.Passes.PipelineRefines.InitOK`: `SetterSpec`, which has a row, or two stages leave the module as it is.
- `LeanNative.Proofs.Passes.ModRefines.ModRefines`: what a stage of the compiler does to a module, for the same outside functions.
- `LeanNative.Semantics.RefinesOn`: the same, for one function.
- `LeanNative.Replace.Computes`: what a function of the program computes.
- `LeanNative.Proofs.Passes.Own.ExtOwnSig.a`: the call that the law `ExtOwnSig` speaks about.
- `LeanNative.Proofs.Passes.Own.RowLaw.a`: the call that the law `RowLaw` speaks about.
- `LeanNative.Proofs.Passes.ObjTypes.ObjExt.a`: the call that the law `ObjExt` speaks about.
- `LeanNative.Semantics.RefinesOn.a`: a condition `Adm` at the start of a function that the theorem leaves free; it only has the form of outside functions.
- `LeanNative.Proofs.Ingest.ConstFoldSound.ofNatExt`: outside functions of the source, in which `IntN.ofNat` is the function of Lean; every other call is one of `ext`.
- `LeanNative.Proofs.Ingest.ConstFoldSound.constExt`: the same, and a constant without arguments runs its body, at most `n` of them one inside another.
- `LeanNative.Proofs.Ingest.ConstFoldSound.srcExt`: `constExt` for a constant of the table without arguments, and `ext` for every other call; `fold_sound` takes a run with it.
- `LeanNative.Proofs.Passes.Own.extConst`: a model made in Lean, in which each call gives the immediate 0 and leaves the heap; it says nothing about C.
- `LeanNative.Proofs.Passes.PipelineRefines.model'`: a model made in Lean for the examples `joint_firing`, `range_firing`, `projModule_run` and `typeModule_run`; it says nothing about C.
- `LeanNative.Proofs.Passes.UnpackLoopsPass.model2`: a model made in Lean for the examples `loop_firing`, `loop_build`, `loop_own` and `sink_firing`: the store of an object field, and otherwise `model'`; it says nothing about C.
- `LeanNative.Semantics.LCNFImpure.LProg.mk`: puts a program together from its functions and the outside functions.
- `LeanNative.Semantics.ProgEnv.mk`: puts a program together from its functions and the outside functions.
- `LeanNative.Proofs.Passes.ModRefines.progOf`: puts a program together from its functions and the outside functions.
- `LeanNative.Replace.sourceProg`: the program without `f`, with a call of `f` as an outside function that computes `g`; its other outside functions are those of the program.
- `LeanNative.Proofs.Passes.PipelineRefines.pipelineAdm`: a condition on the start of a function; it only has the form of outside functions.
- `LeanNative.Proofs.Passes.ModRefines.startsFrom`: a condition on the start of a function; it only has the form of outside functions.
- `LeanNative.Transform.UnpackLoops.Plan.mk`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.Plan.start`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.prune`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Proofs.Ingest.ingest_sound_final.hP`: the premise that `ProgInFragment` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.ingest_sound_final.hPF`: the premise that `progSimFrag` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.ConstFoldSound.ingest_sound_folded.hP`: the premise that `ProgInFragment` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.ConstFoldSound.ingest_sound_folded.hPF`: the premise that `progSimFrag` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn.hP`: the premise that `ProgInFragment` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn.hPF`: the premise that `progSimFrag` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn_from.hP`: the premise that `ProgInFragment` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn_from.hPF`: the premise that `progSimFrag` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_build_emit_llvm_sim_fn_from.hP`: the premise that `ProgInFragment` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Continuity.lcnf_build_emit_llvm_sim_fn_from.hPF`: the premise that `progSimFrag` answers `true`; a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.ProgInFragment`: a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.progSimFrag`: a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Proofs.Ingest.progSimFragW`: a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds.
- `LeanNative.Semantics.LCNFImpure.findLocal`: looks up a function of the source program by its name; it does not look at the outside functions that the program holds.
- `LeanNative.Backend.LLVMAst.runCallWith`: a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does. Here it is a call in LLVM IR.
- `LeanNative.Backend.LLVMAst.extOracle`: outside functions of LLVM IR of which none has a result; `runCallWith` takes them if no others are given.
- `ThreadRules.ext`: outside functions written in Lean: rules for the start of a worker, for join, and for the size, the address and one byte of an array. The conclusion of `installPar_ok` is about a program with exactly these. That C follows them is no premise of that theorem, and it does not say so.
- `ThreadRules.startRule`: one of the rules, written in Lean, of `ThreadRules.ext`: a start is refused with any error code, or accepted.
- `ThreadRules.sizeRule`: one of the rules, written in Lean, of `ThreadRules.ext`: the size of a live array.
- `ThreadRules.viewRule`: one of the rules, written in Lean, of `ThreadRules.ext`: the address of the first byte of a live array.
- `ThreadRules.byteRule`: one of the rules, written in Lean, of `ThreadRules.ext`: one byte of an array.
- `ThreadRules.progOf`: the program with the functions of a module and with `ThreadRules.ext` as outside functions.
- `ThreadRules.readEnv`: a program without functions, in which only the read of one byte (`ThreadRules.byteRule`) has a result.
- `LeanNative.Transform.UnpackLoops.splitAll`: a function of the compiler: patterns, cells and values to the values in the parts and the cells that are left; it only has the form of outside functions.
- `LeanNative.Transform.UnpackLoops.build`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.emit`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.newDecl`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.runModule`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.stackKept`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.workerDecl`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.gain`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.losesLoop`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.instInhabitedPlan`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.plan`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.planOf`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.searchIn`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.settle`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.sunk`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Analysis.UnpackPlan.settleSunk`: makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions of the compiler that give a `Bool`.
- `LeanNative.Transform.UnpackLoops.Plan.keep`: a field of a plan of the compiler: whether an object stays virtual. It gives a `Bool` and only has the form of outside functions.
- `LeanNative.Transform.UnpackLoops.Plan.share`: a field of a plan of the compiler: whether a join point stays one. It gives a `Bool` and only has the form of outside functions.

## <a id="ShimAgreeOn"></a>`ShimAgreeOn`

`LeanNative.Proofs.Ingest.ShimAgreeOn` in `LeanNative/Proofs/Ingest/IngestSimHeap.lean`.

### <a id="ShimAgreeOn.ext"></a>`ShimAgreeOn.ext`

No declaration of the module has the name of one of the runtime functions that write fields, set a tag or delete an object. So a call of such a name reaches the runtime and not the module.

- **Kind:** namespace check.
- **C functions:** `lean_native_rt_ctor_set`, `lean_native_rt_ctor_set_usize`, `lean_native_rt_ctor_set_tag`, `lean_native_rt_del_object`, `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** All modules. It says nothing about C.
- **Used by:** `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `shimAgree_part`, `shimAgree_strict`, `sim_main`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** none.
- **Since:** #268, #526.
- **How to remove or narrow it:** A decided check on the module: compare the names of its declarations with this list. The law is then no premise.

### <a id="ShimAgreeOn.oset"></a>`ShimAgreeOn.oset`

Storing an object in a field of an exclusive object does in C what the source semantics says: that field changes and nothing else. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** The index is below 2^32, the value is an object, and the store succeeds in the source semantics: the object is live with reference count 1, the index is in range, and the value, if it is a pointer, is live in the heap without this object. So storing an object into itself, or storing a pointer to a dead object, is not in the domain. The mark `pers` is excluded by the count: a marked cell is live only from count 2 on (`Heap.lookup?`). The object satisfies the condition `ok`, a parameter of the law. The final theorems have `CtorObj`, a tag below 244. Their forms `_any` have no condition (`ShimAgree`).
- **Outside the domain:** `extN_not_freeOset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the condition that the value is an object is false: the witness stores the word 0 at index 0.
- **Outside the domain:** `arrayC_not_shimAgree` in `LeanNative/Proofs/Ingest/StoreWitness.lean`: the law without a condition on the object (`ShimAgree`) is false for an oracle that stores into an array as C does: `lean_ctor_set` writes the word where a constructor has its fields, and in an array the size stands there. `arrayC_shimAgree`: the same oracle keeps the laws for constructors.
- **Outside the domain:** A cell with count 1 and no mark that stands for an object which is persistent in C (`m_rc = 0`) is in the domain. The law does not exclude it: only the relation between heap and memory can.
- **Used by:** `arrayC_not_shimAgree`, `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `setter_of_oset`, `shimAgree_part`, `sim_main`, `tgt_shim`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the same C function with tags 0 to 243, up to 255 fields, and freed objects as the value; no array.
- **Since:** #268, #441.
- **How to remove or narrow it:** It is not proved that Lean's compiler emits this store for constructors only. A run of the source that stores into another object is outside the final theorems (`LCNFEvalOn CtorObj`). To close it: a check of the program, or a proof about the compiler. The rules of `LCNFEvalOn` for `oproj`, `uproj`, `sproj`, `reset` and `reuse` have no condition on the tag either. No law of `ShimAgreeOn` demands an effect for them, and `simFrag` refuses code with `reset` or `reuse`.

### <a id="ShimAgreeOn.uset"></a>`ShimAgreeOn.uset`

Storing a `USize` in a field of an exclusive object changes exactly that field. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_usize`.
- **Domain:** The slot number is below 2^32, the object is live with reference count 1 and has a `USize` field at this slot. The mark `pers` is excluded by the count: a marked cell is live only from count 2 on (`Heap.lookup?`). The object satisfies the condition `ok`, a parameter of the law. The final theorems have `CtorObj`, a tag below 244. Their forms `_any` have no condition (`ShimAgree`).
- **Outside the domain:** `extN_not_freeUset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the bound on the slot is false: 2^32 reaches C as slot 0.
- **Outside the domain:** Without the condition on the object, a cell with the tag of an array and scalar fields would be in the domain. No C object is like that. So no counterexample in C is known; the condition is the same as for `oset` and `setTag`.
- **Outside the domain:** A cell with count 1 and no mark that stands for an object which is persistent in C (`m_rc = 0`) is in the domain. The law does not exclude it: only the relation between heap and memory can.
- **Used by:** `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `shimAgree_part`, `sim_main`, `tgt_shim`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_set_usize`, for the laws on addresses and the frame; no test compares the bytes with this law.
- **Since:** #268, #441.
- **How to remove or narrow it:** It is not proved that Lean's compiler emits this store for constructors only. A run of the source that stores into another object is outside the final theorems (`LCNFEvalOn CtorObj`). A test of the bytes, as `setter` has for the other widths, is missing.

### <a id="ShimAgreeOn.sset"></a>`ShimAgreeOn.sset`

Storing a scalar of 1, 2, 4 or 8 bytes in an exclusive object changes exactly these bytes. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** The byte offset, counted from the first field, is below 2^32 and a multiple of the width; the object is live with reference count 1 and has the field there. The mark `pers` is excluded by the count: a marked cell is live only from count 2 on (`Heap.lookup?`). The object satisfies the condition `ok`, a parameter of the law. The final theorems have `CtorObj`, a tag below 244. Their forms `_any` have no condition (`ShimAgree`).
- **Outside the domain:** `extN_not_freeSset` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the condition that the offset is a multiple of the width is false: the witness stores 16 bits at byte 1.
- **Outside the domain:** Without the condition on the object, a cell with the tag of an array and scalar fields would be in the domain. No C object is like that. So no counterexample in C is known; the condition is the same as for `oset` and `setTag`.
- **Outside the domain:** A cell with count 1 and no mark that stands for an object which is persistent in C (`m_rc = 0`) is in the domain. The law does not exclude it: only the relation between heap and memory can.
- **Used by:** `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `shimAgree_part`, `sim_main`, `tgt_shim`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for all four widths.
- **Since:** #268, #441.
- **How to remove or narrow it:** It is not proved that Lean's compiler emits this store for constructors only. A run of the source that stores into another object is outside the final theorems (`LCNFEvalOn CtorObj`).

### <a id="ShimAgreeOn.setTag"></a>`ShimAgreeOn.setTag`

Setting the tag of an exclusive object changes the tag and nothing else. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_tag`.
- **Domain:** The new tag is below 244, and the object is live with reference count 1. The mark `pers` is excluded by the count: a marked cell is live only from count 2 on (`Heap.lookup?`). The object satisfies the condition `ok`, a parameter of the law. The final theorems have `CtorObj`, a tag below 244. Their forms `_any` have no condition (`ShimAgree`).
- **Outside the domain:** `extN_not_freeSetTag` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the bound on the new tag is false: 244 is the tag of promises, and 245 that of closures.
- **Outside the domain:** Without the condition on the object, an array would be in the domain. C writes its tag but the header keeps 0 as the number of fields: an array of one element became a constructor without fields.
- **Outside the domain:** A cell with count 1 and no mark that stands for an object which is persistent in C (`m_rc = 0`) is in the domain. The law does not exclude it: only the relation between heap and memory can.
- **Used by:** `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `shimAgree_part`, `sim_main`, `tgt_shim`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_set_tag` with the tags 0, 9 and 243, for the laws on addresses and the frame; no test compares the header with this law.
- **Since:** #268, #441.
- **How to remove or narrow it:** It is not proved that Lean's compiler emits this store for constructors only. A run of the source that stores into another object is outside the final theorems (`LCNFEvalOn CtorObj`).

### <a id="ShimAgreeOn.del"></a>`ShimAgreeOn.del`

Freeing the cell of an object takes away this cell alone: what its fields point to stays, with its counts. An immediate stays as it is. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_del_object`.
- **Domain:** An immediate, or a live object without the mark `pers`. The law asks nothing about the count.
- **Outside the domain:** A persistent object that has no mark in the model is in the domain: `delPtr` and the law ask only that the mark is absent, not for the count 1. `CountsAgree` allows such a cell while its count is at least 2. C could not free it alone, because it lies in one block with others. The law speaks of the heap of the model only, and no relation between that heap and the memory of C was found in the repository that has such a cell and a law for `del_object`: the relation of `RtWitness` marks its persistent objects. So there is no proof here that the law is false for one.
- **Used by:** `delete_of_shims`, `lax_shims`, `made_shim`, `of_imp`, `setter_adds`, `shimAgree_part`, `sim_main`, `tgt_shim`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `delShallow` in `LeanNative/Tests/RuntimeLawTests.lean`: the cell is freed and its children stay; the object is always exclusive.
- **Since:** #526, #531.
- **How to remove or narrow it:** Ask for the count 1. The compiler calls it after a check that the object is exclusive, but the rule `delPtr` of `LCNFEvalOn` does not ask for it.

## <a id="ArrayShimSpec"></a>`ArrayShimSpec`

`LeanNative.Proofs.Passes.ArrayShim.ArrayShimSpec` in `LeanNative/Proofs/Passes/ArrayShim.lean`.

### <a id="ArrayShimSpec.mkEmpty"></a>`ArrayShimSpec.mkEmpty`

If the call has a result, it is a new exclusive array without elements, at the next free address, and the old cells are as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_mk_empty_array_with_capacity`.
- **Domain:** Every immediate capacity. A call that runs out of memory has no result.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: header, size, capacity, and that one object is made.
- **Since:** #529.
- **How to remove or narrow it:** Verify the C code of `lean_mk_empty_array_with_capacity` against a model of memory.

### <a id="ArrayShimSpec.mkArray"></a>`ArrayShimSpec.mkArray`

If the call has a result, it is a new exclusive array with `len` copies of the immediate, at the next free address, and the old cells are as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_mk_array`.
- **Domain:** The length and the element are immediates.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.BitpackArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: all elements, and that one object is made.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_mk_array` of the Lean runtime (C++).

### <a id="ArrayShimSpec.pushImm"></a>`ArrayShimSpec.pushImm`

Appending an immediate to an exclusive array of immediates gives an exclusive array with the element at the end. It is the same cell, or a new cell and the old one is freed.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_push`.
- **Domain:** Count 1, no persistent mark, all elements and the new one immediates.
- **Outside the domain:** For an array that several threads can see, count 1 in the model must not stand for the C count -1: C then copies.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `dropLocalChain_sound_aux`, `joint_array`, `lax_array`, `model2_array`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: both outcomes, with and without spare capacity.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_push`. That count 1 means the C count 1 is a condition on the relation of heap and memory.

### <a id="ArrayShimSpec.fgetImm"></a>`ArrayShimSpec.fgetImm`

If reading an element with a `Nat` index has a result, it is the immediate that stands there, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fget_borrowed`, `lean_native_rt_array_fget`.
- **Domain:** The index is an immediate in range and the element there is an immediate. The array may be shared or persistent.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `packRegion_sound`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: exclusive, shared and persistent arrays.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_fget`.

### <a id="ArrayShimSpec.ugetImm"></a>`ArrayShimSpec.ugetImm`

If reading an element with a `USize` index has a result, the index was a `USize` in range, the result is the element there, and the heap is as before.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_uget_borrowed`, `lean_native_rt_array_uget`.
- **Domain:** Arrays of immediates. That the index is in range is a conclusion: the outside semantics must have no result for another index.
- **Outside the domain:** C does not check the index in a release build. On an array from which an element was removed, `lean_native_rt_array_uget` at index 0 returned the old word. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `packRegion_sound`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** Split it: the index in range as a premise at the place of use, and the value as the law. The pass then has to find the bound in the program.

### <a id="ArrayShimSpec.fsetPost"></a>`ArrayShimSpec.fsetPost`

From a result of writing an immediate with a `Nat` index follows a second judgement about the same call, with a stronger postcondition: the result is an exclusive array with the new element at the index, which is in range; if the argument was an array, the length and the other elements are as before. By itself the law does not give a result, or that the index is in range: for that, `ExternSerial` must give the second judgement an outcome.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_fset`.
- **Domain:** Index and value are immediates; the array may be shared.
- **Outside the domain:** C does not check the index in a release build: `lean_native_rt_array_fset` at index 0 of an empty array returned an array of size 0. The array had been emptied by `lean_array_pop`, which leaves the old word in the slot; C releases that word when it writes the new one. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `joint_array`, `lax_array`, `model2_array`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: exclusive, shared and persistent arrays, with pointers among the elements; indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** As for `ugetImm`: make the bound a premise.

### <a id="ArrayShimSpec.fsetReplaceImm"></a>`ArrayShimSpec.fsetReplaceImm`

Writing an immediate over an immediate in an exclusive array happens in place: a judgement about the write into the first of two such arrays holds of the heap with this element replaced. And each postcondition that is true of the same write into the second array is a judgement about the call there. The two result heaps need not be equal.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fset`.
- **Domain:** Two exclusive arrays of the same length at the same address, with an immediate at the index in both.
- **Outside the domain:** For an array that several threads can see, count 1 in the model must not stand for the C count -1: C then copies.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `coalesceOverwrite_sound`, `fsetExcl`, `joint_array`, `laterOverwrites_sound`, `lax_array`, `model2_array`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the write in place; no test compares two arrays of one length.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_fset` for exclusive arrays.

### <a id="ArrayShimSpec.usetExclImm"></a>`ArrayShimSpec.usetExclImm`

If writing an immediate with a `USize` index to an exclusive array of immediates has a result, the index was a `USize` in range and the write happened in place.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_uset`.
- **Domain:** Count 1, no persistent mark, all elements immediates. That the index is in range is a conclusion.
- **Outside the domain:** C does not check the index in a release build: `lean_native_rt_array_uset` at index 0 of an empty array returned an array of size 0. The array had been emptied by `lean_array_pop`, which leaves the old word in the slot; C releases that word when it writes the new one, so an empty slot that nothing has set is no example. So the law is false of an `ext` that gives every call that returns in C a result.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `packRegion_sound`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.BitpackArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: indices in range only.
- **Since:** #529.
- **How to remove or narrow it:** As for `ugetImm`: make the bound a premise.

### <a id="ArrayShimSpec.arraySize"></a>`ArrayShimSpec.arraySize`

If the call has a result, it is the length of the array as a `USize`, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_size`.
- **Domain:** A live array with fewer than 2^63 elements, also shared or persistent.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `packRegion_sound`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the word, and that nothing changed.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_size`: one read of the header.

### <a id="ArrayShimSpec.arrayGetSize"></a>`ArrayShimSpec.arrayGetSize`

If the call has a result, it is the length of the array as an immediate `Nat`, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_get_size`.
- **Domain:** A live array with fewer than 2^63 elements, also shared or persistent.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `packRegion_sound`, `rewrite_sim`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the number, and that nothing changed.
- **Since:** #529.
- **How to remove or narrow it:** Verify `lean_array_get_size`. `RangeShimSpec.size` speaks of the same function with a smaller bound.

### <a id="ArrayShimSpec.pureQuery"></a>`ArrayShimSpec.pureQuery`

A borrowed read and the two functions for the size leave the heap as it is, for all arguments with which they have a result.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_fget_borrowed`, `lean_native_rt_array_size`, `lean_native_rt_array_get_size`.
- **Domain:** All arguments for which the outside semantics has a result.
- **Used by:** `arr_spec`, `arrayShimSpec_extOn`, `cFsetMixedExt_spec`, `joint_array`, `lax_array`, `model2_array`, `sim_callExtern_pureQuery`, `withHeld_array`.
- **Final theorems:** `bitpackArray_contractFrom`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `unboxScalarArray_contractFrom`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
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
- **Outside the domain:** `lowBit_small` in `LeanNative/Proofs/Passes/RangeSpecWitness.lean`: for a word the answer of C is the lowest bit, so the law without the condition on objects is false for the word 3.
- **Outside the domain:** An immediate of 2^63 or more is in the domain, but no word stands for it. C boxes 2^63 to the word 1 and answers 1; the law asks for 0. Whether the final theorems can go without this case is open.
- **Used by:** `anyWord_range`, `lax_range`, `model2_range`, `strExt_range`, `tests_ok`, `wide_step`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: numbers below and from 2^63, the latter as big numbers on the heap.
- **Since:** #433.
- **How to remove or narrow it:** Ask that an immediate is below 2^63. The start states of the final theorems do not bound immediates, so this needs a premise there.

### <a id="RangeShimSpec.unbox"></a>`RangeShimSpec.unbox`

For an immediate below 2^63 the result is that number. For any other value the result may be any word, and another one at each call. The heap is as before, and the call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox`.
- **Domain:** All values; the word is fixed for immediates below 2^63 only. Values that are no objects are in the domain too.
- **Outside the domain:** `fixed_refused` in `LeanNative/Proofs/Continuity/RtUnbox.lean`: one oracle, `shifts`, does not meet the laws together with the older form of `RangeShimSpec.unbox`, in which the word depends only on the value and the heap. For a pointer `shifts` answers `unbox` with the pointer shifted right by one bit; memory and addresses stay. Proved for the relation `Holds 2`, a table that declares `unbox` (`rtTable table'`), each `Stops` and each `Safe` that admits the heap of the witness; neither for every oracle that gives half the address nor for every relation. `two_maps` and `unbox_laws` show that the present form can hold.
- **Used by:** `lax_range`, `model2_range`, `strExt_range`, `unbox_imm`, `unboxed`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word for a small number, some word for a pointer.
- **Since:** #433.
- **How to remove or narrow it:** Verify `lean_unbox`: one shift.

### <a id="RangeShimSpec.box"></a>`RangeShimSpec.box`

Boxing a word below 2^63 gives the immediate and changes nothing. The call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box`.
- **Domain:** Words of type `i64` below 2^63.
- **Outside the domain:** For 2^63 the C function gives the word of the number 0.
- **Used by:** `anyWord_range`, `finish_ok`, `lax_range`, `model2_range`, `simulation`, `strExt_range`, `wide_step`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words below 2^63.
- **Since:** #433.
- **How to remove or narrow it:** Verify `lean_box`: a shift and an or.

### <a id="RangeShimSpec.arith"></a>`RangeShimSpec.arith`

If an arithmetic function on two small numbers has a result, and the exact result is below 2^63, it is this number and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_add`, `lean_native_rt_nat_sub`, `lean_native_rt_nat_mul`, `lean_native_rt_nat_div`, `lean_native_rt_nat_mod`.
- **Domain:** Both operands and the result are immediates below 2^63.
- **Used by:** `anyWord_range`, `callRule_ok`, `lax_range`, `model2_range`, `strExt_range`, `wide_step`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: all five functions, compared with `Arith.eval`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the fast paths in `lean.h`; the path for big numbers is outside the domain.

### <a id="RangeShimSpec.cmp"></a>`RangeShimSpec.cmp`

If a comparison of two small numbers has a result, it is 1 or 0 as the numbers say, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_dec_lt`, `lean_native_rt_nat_dec_le`, `lean_native_rt_nat_dec_eq`.
- **Domain:** Both operands are immediates below 2^63.
- **Used by:** `anyWord_range`, `callRule_ok`, `lax_range`, `model2_range`, `strExt_range`, `wide_step`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: all three functions, compared with `Cmp.eval`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the fast paths in `lean.h`.

### <a id="RangeShimSpec.ofNat"></a>`RangeShimSpec.ofNat`

If the conversion of a small number to a machine word has a result, it is the number modulo the width, and the heap is as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_uint8_of_nat`, `lean_native_rt_uint32_of_nat`, `lean_native_rt_uint64_of_nat`, `lean_native_rt_usize_of_nat`.
- **Domain:** Immediates below 2^63.
- **Used by:** `anyWord_range`, `callRule_ok`, `lax_range`, `model2_range`, `strExt_range`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the functions of the table `ofNat`.
- **Since:** #433.
- **How to remove or narrow it:** Verify the functions of `lean.h`.

### <a id="RangeShimSpec.toNat"></a>`RangeShimSpec.toNat`

If the conversion of a machine word to a number has a result, the argument was a word of the type of that function. If its value is below 2^63, the result is that number and the heap is as before.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_uint8_to_nat`, `lean_native_rt_uint16_to_nat`, `lean_native_rt_uint32_to_nat`, `lean_native_rt_uint64_to_nat`, `lean_native_rt_usize_to_nat`.
- **Domain:** All arguments. That the word has the type of the function is a conclusion.
- **Outside the domain:** C cannot tell a word of type `i64` from one of type `usize`, so the outside semantics has to refuse the other type.
- **Used by:** `anyWord_range`, `callRule_ok`, `lax_range`, `model2_range`, `strExt_range`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.Replace.ArrayWrapper`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words of the right type.
- **Since:** #433.
- **How to remove or narrow it:** Make the type of the argument a premise: the signature of the function gives it at each call.

### <a id="RangeShimSpec.size"></a>`RangeShimSpec.size`

If a function for a length has a result, it is an immediate that is not larger than the bound in the table `sizes`. The law leaves open what the call does to the heap.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_array_get_size`, `lean_native_rt_byte_array_size`, `lean_native_rt_string_utf8_byte_size`.
- **Domain:** All arguments for which the outside semantics has a result.
- **Outside the domain:** A model with an array longer than the bound breaks the law, for example the array of 2^61 elements that `ArrayShimSpec.arrayGetSize` allows. Memory cannot hold such an array.
- **Used by:** `anyWord_range`, `callRule_ok`, `lax_range`, `model2_range`, `strExt_range`, `withHeld_range`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the bound, on small objects.
- **Since:** #433.
- **How to remove or narrow it:** Derive it from a bound on the size of an allocation, stated once for the relation of heap and memory.

## <a id="NatShimSpec"></a>`NatShimSpec`

`LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec` in `LeanNative/Proofs/Passes/NatCountdownSpecProofs.lean`.

### <a id="NatShimSpec.test"></a>`NatShimSpec.test`

The test for a scalar answers 1 for an immediate below 2^63 and 0 for every other object, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_scalar`.
- **Domain:** Objects: immediates of any size, and pointers, live or not. The answer is given by an equivalence, so the call has exactly this result.
- **Outside the domain:** An immediate of 2^63 or more, as for `RangeShimSpec.test`.
- **Used by:** `entry`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: numbers below 2^63, numbers from 2^63 as big numbers on the heap.
- **Since:** #317.
- **How to remove or narrow it:** The same as `RangeShimSpec.test`. No final theorem uses `NatShimSpec`: the pipeline does not run the pass that needs it.

### <a id="NatShimSpec.unbox"></a>`NatShimSpec.unbox`

Unboxing gives the number, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox`.
- **Domain:** Immediates below 2^63.
- **Used by:** `entry`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word for a small number.
- **Since:** #317.
- **How to remove or narrow it:** Verify `lean_unbox`: one shift. No final theorem uses `NatShimSpec`: the pipeline does not run the pass that needs it.

### <a id="NatShimSpec.eq"></a>`NatShimSpec.eq`

The comparison answers 1 if the two numbers are equal and 0 if not, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_dec_eq`.
- **Domain:** Both are immediates below 2^63.
- **Used by:** `fast`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.RangeSpec`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: pairs of small numbers.
- **Since:** #317.
- **How to remove or narrow it:** Verify the fast path in `lean.h`. No final theorem uses `NatShimSpec`: the pipeline does not run the pass that needs it.

### <a id="NatShimSpec.sub"></a>`NatShimSpec.sub`

The subtraction gives the difference, or 0 if the second number is larger, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_sub`.
- **Domain:** Both are immediates below 2^63.
- **Used by:** `fast`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: pairs of small numbers.
- **Since:** #317.
- **How to remove or narrow it:** Verify the fast path in `lean.h`. No final theorem uses `NatShimSpec`: the pipeline does not run the pass that needs it.

### <a id="NatShimSpec.cast"></a>`NatShimSpec.cast`

The conversion gives the number as a 64-bit word, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_uint64_of_nat`.
- **Domain:** Immediates below 2^63.
- **Used by:** `fast`, `natWord_of_cast`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: small numbers.
- **Since:** #317.
- **How to remove or narrow it:** Verify the function of `lean.h`. No final theorem uses `NatShimSpec`: the pipeline does not run the pass that needs it.

## <a id="RtLawsOn"></a>`RtLawsOn`

`LeanNative.Proofs.Lowering.RtSim.RtLawsOn` in `LeanNative/Proofs/Lowering/RtLaws.lean`.

### <a id="RtLawsOn.wf"></a>`RtLawsOn.wf`

In every related heap each address has at most one cell, and every pointer, also one in a field, is below the next free address.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Rel`.
- **Domain:** All heaps and memories in `Pre` that `Rel` relates. `Rel` is a parameter of the theorems. It is defined for the model of the witnesses only, not for the objects of the C runtime.
- **Used by:** `base_laws`, `cons_laws`, `grow`, `laws_congr`, `no_laws_with_frozen_count`, `pipeline_emit_llvm_rt_counts`, `rc_sim`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #509.
- **How to remove or narrow it:** Prove it when `Rel` is defined for the C runtime. It is a condition on the relation `Rel` between heap and memory, not on a C function.

### <a id="RtLawsOn.inj"></a>`RtLawsOn.inj`

Two live cells never have the same 64-bit pointer.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Rel`.
- **Domain:** All heaps and memories in `Pre` that `Rel` relates. `Rel` is a parameter of the theorems. It is defined for the model of the witnesses only, not for the objects of the C runtime.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `no_laws_without_stop`, `ptrEq_answer`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #509.
- **How to remove or narrow it:** Prove it when `Rel` is defined, from the fact that the allocator hands out disjoint blocks. It is a condition on the relation `Rel` between heap and memory, not on a C function.

### <a id="RtLawsOn.ext"></a>`RtLawsOn.ext`

For every declared runtime function, and every postcondition `Q` that its LNIR0 semantics `ext` admits: the call in memory does not return, and `Stops` allows that, or its result stands for a value and a heap that satisfy `Q`. Afterwards `Rel` holds for the new heap and memory, each address that was given out before keeps its pointer, and the next free address has not gone down.

- **Kind:** behaviour of C.
- **C functions:** each function that the table `sig` of the theorem declares.
- **Domain:** `Pre` holds of heap and memory, the arguments are related and of the declared types, and their pointers were given out. `Q` must be such that every value and heap that satisfies it is in `Safe`, the range where C counts. The answer is a function of the name, the arguments and the memory. So a C function that depends on something else, such as a clock, input or another thread, has no such oracle, unless that state is in the memory.
- **Outside the domain:** `rejects_alias` in `LeanNative/Proofs/Continuity/RtWitness.lean`: `string_append` with one exclusive string as both arguments: C leaves the call undefined, so `ext` must have no result.
- **Outside the domain:** `no_laws_without_stop` in `LeanNative/Proofs/Continuity/RtModel.lean`: with `Stops := False` and `Safe := True`, no oracle meets the laws for a relation that relates any heap to a memory: memory is finite, and LNIR0 always allocates.
- **Outside the domain:** `fixed_refused` in `LeanNative/Proofs/Continuity/RtUnbox.lean`: one oracle, `shifts`, does not meet the laws together with the older form of `RangeShimSpec.unbox`, in which the word depends only on the value and the heap. For a pointer `shifts` answers `unbox` with the pointer shifted right by one bit; memory and addresses stay. Proved for the relation `Holds 2`, a table that declares `unbox` (`rtTable table'`), each `Stops` and each `Safe` that admits the heap of the witness; neither for every oracle that gives half the address nor for every relation.
- **Outside the domain:** A function that makes an object shared between threads, if `Rel` has no such object.
- **Outside the domain:** A function that releases an argument can run other code, as for `dec`. The law is then false if `ext` and `Rel` do not describe what that code does.
- **Used by:** `base_laws`, `cons_laws`, `extern_call`, `fixed_refused`, `isScalar_unit`, `laws_congr`, `rejects_silent`, `rejects_swapped`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: each function alone, for laws on values, addresses and types; no test relates a heap to memory.
- **Test:** `main` in `scripts/check_runtime_abi_sync.py`: the types of the functions in C and in the table.
- **Since:** #509.
- **How to remove or narrow it:** One proof for each function, or a smaller table of declared functions for each program.

### <a id="RtLawsOn.inc"></a>`RtLawsOn.inc`

Increasing the count of a value by one does in memory what LNIR0 says. An immediate stays as it is. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_inc`.
- **Domain:** `Pre`, the value is related, and the heap after is in `Safe`, the range where C counts. A persistent object (`m_rc = 0`) stands for a cell with the mark `pers`, which neither C nor LNIR0 counts, or, if `Rel` allows it, for an unmarked cell.
- **Outside the domain:** `no_laws_with_frozen_count` in `LeanNative/Proofs/Continuity/RtModel.lean`: with `Safe := True` the laws are false for a runtime with a pointer `p` that `dec` always accepts and that `is_exclusive_obj` never calls exclusive, as C treats a persistent object, if `Rel` lets an unmarked cell with a count of at least 1 stand at `p`. `inc` plays no part in it, and it is no statement about a limit of counts.
- **Outside the domain:** A count that reaches 2^31 changes its meaning in C. `Safe` has to exclude it.
- **Outside the domain:** LNIR0 counts a persistent object that has no mark `pers`, and C does not. `CountsAgree` allows such a cell while its count is at least 2.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `rc_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: persistent objects keep their bytes.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_inc` of `lean.h` for one thread.

### <a id="RtLawsOn.dec"></a>`RtLawsOn.dec`

Releasing one reference does in memory what LNIR0 says. If it was the last, the object and all that only it holds are freed. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_dec`.
- **Domain:** `Pre`, the value is related, and the heap after is in `Safe`, the range where C counts. A persistent object (`m_rc = 0`) stands for a cell with the mark `pers`, which neither C nor LNIR0 counts, or, if `Rel` allows it, for an unmarked cell.
- **Outside the domain:** `no_laws_with_frozen_count` in `LeanNative/Proofs/Continuity/RtModel.lean`: with `Safe := True` the laws are false for a runtime with a pointer `p` that `dec` always accepts and that `is_exclusive_obj` never calls exclusive, as C treats a persistent object, if `Rel` lets an unmarked cell with a count of at least 1 stand at `p`. `inc` plays no part in it, and it is no statement about a limit of counts.
- **Outside the domain:** The last release can run other code: the finalizer of an external object, or the code that ends a task or a promise. If that code does something that the heap after the release does not describe, the law is false. No premise names this case; that `Rel` relates no heap in which it can happen is a part of the assumption. A finalizer without an effect that heap and memory show is no problem.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `no_laws_with_frozen_count`, `rc_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: persistent objects keep their bytes.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_dec` and `lean_del_core`, and define `Rel` so that finalizers and tasks are excluded.

### <a id="RtLawsOn.get"></a>`RtLawsOn.get`

Reading an object field gives the pointer that stands there. It is borrowed, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get`.
- **Domain:** A constructor object (tag below 244), and an index in range.
- **Outside the domain:** `param_read` in `LeanNative/Proofs/Lowering/RtReads.lean`: a function that LCNF makes from Lean code can read field 0 of an array in LNIR0, so the condition on the run cannot be left out.
- **Outside the domain:** For an array the first word after the header is its size, not an element.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_get`, for the laws on addresses and the frame.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_ctor_get`: one load.

### <a id="RtLawsOn.getScalar"></a>`RtLawsOn.getScalar`

Reading a scalar field gives the bytes that stand there as a word, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get_uint8`, `lean_native_rt_ctor_get_uint16`, `lean_native_rt_ctor_get_uint32`, `lean_native_rt_ctor_get_uint64`.
- **Domain:** A constructor object, and an offset that is a multiple of the width. The check `rtCode` refuses the other offsets.
- **Outside the domain:** `rejects_unaligned` in `LeanNative/Proofs/Continuity/RtWitness.lean`: a read at an offset that is no multiple of the width: LNIR0 has a value, C leaves it undefined, and the laws leave the oracle free.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.ParLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of the four functions, for the laws on addresses and the frame.
- **Since:** #509, #519.
- **How to remove or narrow it:** Verify the four functions of `lean.h` for a little-endian machine.

### <a id="RtLawsOn.tag"></a>`RtLawsOn.tag`

Reading the tag gives the tag of the object, or the low 32 bits of the number for an immediate. The heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_obj_tag`.
- **Domain:** Values for which LNIR0 has an answer: live objects and immediates.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `objPre_step`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `obj_tag`, for the laws on addresses and the frame.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_obj_tag`.

### <a id="RtLawsOn.exclusive"></a>`RtLawsOn.exclusive`

The test for exclusive answers 1 exactly if the value points to an object with count 1 in LNIR0, which then has no mark `pers`. For an immediate it answers 0. The heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_exclusive_obj`.
- **Domain:** `Pre`, and the value is related. Values for which LNIR0 answers `isShared`: immediates, and live objects with a count of at least 1. The law does not ask for `Safe`. A live cell with the mark `pers` never has the count 1.
- **Outside the domain:** A cell with count 0 has no answer in LNIR0. In C, `m_rc = 0` marks a persistent object, and the answer is 0.
- **Outside the domain:** An object that is shared between threads and has the count 1 in the heap: C returns 0. A persistent object to which the heap gives the count 1 and no mark `pers`: the same. So `Rel` must admit neither.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `no_laws_with_frozen_count`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `speaks` in `LeanNative/Tests/RuntimeLawTests.lean`: the answer for persistent objects.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_is_exclusive`, with the relation of the counts in `Rel`.

### <a id="RtLawsOn.isScalar"></a>`RtLawsOn.isScalar`

The test for a scalar answers 1 for an immediate and 0 for a pointer to a live object. The heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_is_scalar`.
- **Domain:** Immediates that have a word (below 2^63), and pointers to live objects.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `objPre_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: numbers and pointers.
- **Since:** #509.
- **How to remove or narrow it:** Follows from the definition of the pointers in `Rel`, if they are even: C looks at one bit.

### <a id="RtLawsOn.box"></a>`RtLawsOn.box`

Boxing a word gives the word that stands for the immediate, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box`.
- **Domain:** Words of type `i64` below 2^63.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `letLit_step`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words below 2^63.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_box`: a shift and an or.

### <a id="RtLawsOn.unbox"></a>`RtLawsOn.unbox`

Unboxing an immediate gives the number, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox`.
- **Domain:** Immediates only. The law says nothing about a pointer. For a target with 64-bit pointers; on another it is false.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `obj_op_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word for a small number.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_unbox`: one shift.

### <a id="RtLawsOn.box32"></a>`RtLawsOn.box32`

Boxing a 32-bit word gives the immediate that LNIR0 says, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box_uint32`.
- **Domain:** Words of type `i32`.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `box_uint32`, for the laws on addresses and types; no test compares the result with this law.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_box_uint32` on a 64-bit machine.

### <a id="RtLawsOn.unbox32"></a>`RtLawsOn.unbox32`

Unboxing to 32 bits gives the word that LNIR0 says, and the heap is as before. The answer may change memory, for example the stack: afterwards `Rel` holds again between the heap and the new memory, and each address that was given out before keeps its pointer. The call may also not return, if `Stops` allows it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_unbox_uint32`.
- **Domain:** Values for which LNIR0 has an answer: immediates. For a target with 64-bit pointers; on another it is false.
- **Used by:** `base_laws`, `cons_laws`, `laws_congr`, `obj_op_step`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `unbox_uint32`, for the laws on addresses and types; no test compares the result with this law.
- **Since:** #509.
- **How to remove or narrow it:** Verify `lean_unbox_uint32` on a 64-bit machine.

### <a id="RtLawsOn.ctor"></a>`RtLawsOn.ctor`

An allocation, or the reuse of a cell, together with the calls that fill the fields, does in memory what the one LNIR0 step says. Each of these calls, also a setter in the middle, may stop instead, if `Stops` allows it. Afterwards `Rel` holds again, and each address that was given out before keeps its pointer.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_alloc_ctor`, `lean_native_rt_reuse_or_alloc_ctor`, `lean_native_rt_ctor_set`, `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** `Pre`. The LNIR0 step (`ctorSem`) succeeds, and the heap after it is in `Safe`. Tag below 244, fewer than 256 object fields, fewer than 1024 bytes of scalars, each of a type that has a setter and each at a multiple of its width (`scAligned`). The fields are related and their pointers were given out. A cell to reuse is an immediate or a constructor object.
- **Outside the domain:** `array_reuse` in `LeanNative/Proofs/Lowering/RtReads.lean`: LNIR0 reuses the cell of an array; C frees it and takes new memory, so such a reuse is outside.
- **Outside the domain:** A reuse releases the fields of the old cell, so `Rel` must exclude the same objects as for `dec`. The setters release nothing.
- **Outside the domain:** The tag 244 stands for a promise in C. The compiler accepts it; the check `rtEmitOK` refuses it.
- **Used by:** `base_laws`, `cons_laws`, `ctor_step`, `grow`, `laws_congr`, `shift_laws`, `unbox_laws`.
- **Final theorems:** `build_emit_llvm_rt_from`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the call that stores one object field.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the calls that store scalars; the two allocations are in `excluded`.
- **Since:** #509, #519.
- **How to remove or narrow it:** Verify `lean_alloc_ctor` and the setters. A law for each call alone would need a relation for cells that are half filled.

## <a id="Runtime"></a>`Runtime`

`ThreadRules.LL.Runtime` in `LeanNative/Proofs/Par/LL/Model.lean`.

### <a id="Runtime.own_keep"></a>`Runtime.own_keep`

That a block is a live object which the caller alone holds depends only on the first 8 bytes of the block, and on the block being allocated.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Own`.
- **Domain:** All memories and blocks. `Own` is a parameter; this law says what it may look at.
- **Used by:** `keep`, `run_free`, `run_set`, `run_spawn`, `start_one`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #312, #365.
- **How to remove or narrow it:** Define `Own` for the C runtime as a condition on the header. The witness `runtime` in `Par/LL/Witness.lean` is a model that meets the five laws; it is not the C code.

### <a id="Runtime.alloc"></a>`Runtime.alloc`

The allocation returns a new object: a writable block at a multiple of 8, large enough for header and data, that overlaps no old block. The old blocks and their bytes stay, the caller owns the new block, and there is room for one object less.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_alloc_ctor`.
- **Domain:** Tag 0, no object fields, 16, 24 or 32 bytes of scalars, in a memory with sound blocks (`Heap`: the allocated blocks are not empty, do not overlap, and lie between address 1 and 2^64) and with room for one more such object (`Room`).
- **Outside the domain:** The C code ends the process when memory runs out. The premise `Room` excludes this; `par-room` in the map assumes it at the start.
- **Used by:** `run_alloc`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #312, #365.
- **How to remove or narrow it:** Verify `lean_alloc_ctor` with the allocator. The witness `runtime` in `Par/LL/Witness.lean` is a model that meets the five laws; it is not the C code.

### <a id="Runtime.set"></a>`Runtime.set`

The store writes the word at its place in the block and returns. The allocated blocks stay the same, every other byte in them too, and so does the room for new objects (`Room`). The law says nothing about bytes outside the allocated blocks.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint64`.
- **Domain:** An allocated block that the caller owns, an offset that is a multiple of 8, and the word inside the block, in a memory with sound blocks (`Heap`: the allocated blocks are not empty, do not overlap, and lie between address 1 and 2^64) and with room for some number of objects (`Room`), which may be 0.
- **Used by:** `run_set`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for a constructor object.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #312, #365.
- **How to remove or narrow it:** Verify `lean_ctor_set_uint64`: one store. The witness `runtime` in `Par/LL/Witness.lean` is a model that meets the five laws; it is not the C code.

### <a id="Runtime.get"></a>`Runtime.get`

The read returns the word that stands there, and memory is exactly as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get_uint64`.
- **Domain:** An allocated block that the caller owns, an offset that is a multiple of 8, and the word inside the block, in a memory with sound blocks (`Heap`: the allocated blocks are not empty, do not overlap, and lie between address 1 and 2^64). The law does not ask for `Room`.
- **Used by:** `run_join`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.ParLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_get_uint64`, for the laws on addresses and the frame.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #312, #365.
- **How to remove or narrow it:** Verify `lean_ctor_get_uint64`: one load. The witness `runtime` in `Par/LL/Witness.lean` is a model that meets the five laws; it is not the C code.

### <a id="Runtime.dec"></a>`Runtime.dec`

The release of an owned object returns; it frees its block and no other. The bytes of the other blocks stay, and there is still room for as many new objects as before (`Room`).

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_dec`.
- **Domain:** An allocated block for which `Own` holds, in a memory with sound blocks (`Heap`: the allocated blocks are not empty, do not overlap, and lie between address 1 and 2^64) and with room for some number of objects (`Room`), which may be 0. `Own` is a parameter; what is meant is an object without object fields and with one reference.
- **Outside the domain:** The freed block leaves the list of blocks at once. An allocator that keeps it in a list of its own still counts it as free here.
- **Used by:** `run_dec`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #312, #365.
- **How to remove or narrow it:** Verify `lean_dec` for an exclusive object without object fields. The witness `runtime` in `Par/LL/Witness.lean` is a model that meets the five laws; it is not the C code.

## <a id="Threads"></a>`Threads`

`ThreadRules.LL.Threads` in `LeanNative/Proofs/Par/LL/Threads.lean`.

### <a id="Threads.none"></a>`Threads.none`

In every memory, the state in which no job runs is possible.

- **Kind:** invariant of the representation.
- **C functions:** none, it is about `Live`.
- **Domain:** All memories. `Live` is a parameter: which jobs run in which memory.
- **Used by:** `rest`, `threads_ok`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #365.
- **How to remove or narrow it:** Prove it when `Live` is defined for real threads. The witness `threads` in `Par/LL/Witness.lean` meets the five laws in a model in which a job is evaluated on its own when it starts (`Schedule.sched`); it is not the C library.

### <a id="Threads.call"></a>`Threads.call`

A call that the parent makes while threads run does not disturb them, if each job still has the ranges that it was given, with the same bytes.

- **Kind:** invariant of the representation.
- **C functions:** each function in `H`, all of `Runtime`.
- **Domain:** The functions in the list `H` of the theorem, which the parent calls while jobs run. The memory after the call has sound blocks (`Heap`), still has what each running job was given (`Stays`), and the same bytes there. `Stays`: each range inside a block that the job only reads, or that it owns, lies after the call in one block inside the old one, which can still be written if the job owns the range and the old block could be. So the blocks may be others, and smaller.
- **Outside the domain:** A function that has an effect on a running thread without writing to the bytes of its job, such as one that cancels it.
- **Used by:** `live_call`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #365.
- **How to remove or narrow it:** Prove it when `Live` is defined. The premise on the bytes is proved for each call. The witness `threads` in `Par/LL/Witness.lean` meets the five laws in a model in which a job is evaluated on its own when it starts (`Schedule.sched`); it is not the C library.

### <a id="Threads.work"></a>`Threads.work`

When the parent does a job itself, by a call of the function that a thread would run, the running jobs are not disturbed.

- **Kind:** invariant of the representation.
- **C functions:** none, the parent calls a function of the module.
- **Domain:** A memory with sound blocks (`Heap`), and a job that runs to its end from it, by a call that gives the same under every outside semantics and that takes only the steps which `Job.Step` allows; its bytes lie inside allocated blocks and are apart from those of the running jobs: no byte that one job owns is touched by another, but bytes that both only read may be shared (`Apart`).
- **Used by:** nothing.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #365.
- **How to remove or narrow it:** Prove it when `Live` is defined. The witness `threads` in `Par/LL/Witness.lean` meets the five laws in a model in which a job is evaluated on its own when it starts (`Schedule.sched`); it is not the C library.

### <a id="Threads.create"></a>`Threads.create`

`pthread_create` always returns. It answers something else than 0 and no thread was started, for whatever reason; or it answers 0, the job runs, and its thread id is in the cell. It takes at most `cost` of the room for new objects (`Room`). The allocated blocks stay the same, and in them it changes only this cell and the bytes that the new or a running job owns. The law says nothing about bytes outside the allocated blocks.

- **Kind:** behaviour of C.
- **C functions:** `pthread_create`.
- **Domain:** A memory with sound blocks (`Heap`), and a cell for the thread id: a multiple of 8, with its 8 bytes inside one allocated block that may be written (`Cell`), and touched neither by the new nor by a running job. The start function is that of the module, with its argument and no attributes; it, the functions that it calls, and those that these call are all functions of the module, the last ones call nothing, and none of them has an `alloca` (`shallow`, at most two calls deep). So there is no recursion, and no call of an outside function, not even of create or join. Apart from that, the whole module declares no outside function whose name begins with `pthread_` but these two (`onlyJoins`). The job, evaluated on its own, reaches its end; its bytes are inside allocated blocks and apart from those of the running jobs: no byte that one job owns is touched by another, but bytes that both only read may be shared (`Apart`).
- **Outside the domain:** Two jobs of which one owns a byte that the other reads or owns: excluded by `Apart`.
- **Used by:** `spawn_ok`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.ParLower`.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #365.
- **How to remove or narrow it:** A model of threads with a memory shared by all, and a proof that jobs with separate bytes do in it what each does alone. The witness `threads` in `Par/LL/Witness.lean` meets the five laws in a model in which a job is evaluated on its own when it starts (`Schedule.sched`); it is not the C library.

### <a id="Threads.join"></a>`Threads.join`

`pthread_join` answers 0. The job is then done: its bytes are the final ones, the word at `q` is what its start function returned, and the other jobs still run. The room for new objects (`Room`) and the allocated blocks stay the same, and in the blocks only this word and the bytes that this job or a running one owns change. The law says nothing about bytes outside the allocated blocks.

- **Kind:** behaviour of C.
- **C functions:** `pthread_join`.
- **Domain:** A memory with sound blocks (`Heap`), a job that runs, with the id that `pthread_create` gave, and a cell `q`: a multiple of 8, with its 8 bytes inside one allocated block that may be written (`Cell`), and touched by no running job. Each job is joined once: the law takes it out of the list.
- **Outside the domain:** C may answer an error for a thread that is detached or was joined before. Such an id is not in the list of running jobs.
- **Used by:** `join_ok`.
- **Final theorems:** `fold_module_source`, `sum_module_source`, `threads_ok`, `threads_ok_checked`, `threads_ok_fold`.
- **Compiler code:** `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.ParLower`.
- **Test:** `check_parallel` in `verification/demo_par_sum_squares.py`: a run of the whole program with real threads: the starts, the joins and the value of each chunk. No test looks at this law alone, and no CI job runs this script.
- **Since:** #365.
- **How to remove or narrow it:** As for `create`. The witness `threads` in `Par/LL/Witness.lean` meets the five laws in a model in which a job is evaluated on its own when it starts (`Schedule.sched`); it is not the C library.

## <a id="Contracts"></a>`Contracts`

`LeanNative.Replace.Contracts` in `LeanNative/Proofs/Replace/ArrayWrapperProof.lean`.

### <a id="Contracts.outside"></a>`Contracts.outside`

The module declares none of the names of the three runtime functions, of the function for the feature word and of the entry. So a call of such a name leaves the module.

- **Kind:** namespace check.
- **C functions:** `lean_native_rt_array_size`, `lean_native_rt_usize_to_nat`, `lean_native_rt_mk_empty_array_with_capacity`.
- **Domain:** All modules. It says nothing about C.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** none.
- **Since:** #405.
- **How to remove or narrow it:** A decided check on the names in the module.

### <a id="Contracts.size"></a>`Contracts.size`

The size of an array is its number of elements as a `USize`; the call returns and leaves the heap as it is.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_array_size`.
- **Domain:** A live array of immediates (`UInt32` elements), with 24 + 8n below 2^63. It may be shared.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: the word, and that nothing changed.
- **Since:** #405.
- **How to remove or narrow it:** Verify `lean_array_size`: one read of the header.

### <a id="Contracts.toNat"></a>`Contracts.toNat`

The conversion gives the number as an immediate, leaves the heap as it is, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_usize_to_nat`.
- **Domain:** Words of type `usize` below 2^63.
- **Outside the domain:** From 2^63 on, C gives a big number, which is an object.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.Replace.ArrayWrapper`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words of this type.
- **Since:** #405.
- **How to remove or narrow it:** Verify `lean_usize_to_nat`.

### <a id="Contracts.empty"></a>`Contracts.empty`

The call gives a new exclusive array without elements, at an address where nothing lives, with room for `n` elements; the other cells stay as they are. The law is read as: every result is of this kind.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_mk_empty_array_with_capacity`.
- **Domain:** An immediate `n` with 24 + 8n below 2^63.
- **Outside the domain:** Such a call can run out of memory, and then C ends the program. The outside semantics must admit every postcondition that all results satisfy, and the theorem then says nothing about a run that ends so.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`.
- **Test:** `arrayShimCheck` in `LeanNative/Tests/RuntimeLawTests.lean`: header, size, capacity, and that one object is made.
- **Since:** #405.
- **How to remove or narrow it:** Verify `lean_mk_empty_array_with_capacity`.

### <a id="Contracts.cpuWord"></a>`Contracts.cpuWord`

The function for the feature word returns a word whose bits are true of the processor (`Cpu`), and leaves the heap as it is.

- **Kind:** domain clause.
- **C functions:** the function `cpuWord` of the wrapper.
- **Domain:** One argument, a size. `Cpu` is a parameter of the theorem.
- **Outside the domain:** A processor that changes what it can do between this call and that of the entry.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #405.
- **How to remove or narrow it:** `verification/machine-code/x86-64/entry` takes the truth of the word as a premise too (`Entry.wrapper_on_machine`). What is missing is a proof about the C code that asks the processor.

### <a id="Contracts.entry"></a>`Contracts.entry`

The machine code of the entry answers 0 and changes nothing in the heap, or it answers something else and has made the second array `f xs`.

- **Kind:** behaviour of C.
- **C functions:** the function `entry` of the wrapper.
- **Domain:** The first array is live, with 24 + 8n below 2^63; the second is live, exclusive, empty and has room for n elements; the word of features is true of the processor.
- **Used by:** `arrayWrapper_ok`.
- **Final theorems:** `arrayWrapper_ok`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #405.
- **How to remove or narrow it:** `verification/machine-code/x86-64/entry` derives it from a premise on the machine call: `Entry.wrapper_on_machine`.

## <a id="SumLaw"></a>`SumLaw`

`LeanNative.Proofs.Passes.RangeSpecBack.SumLaw` in `LeanNative/Proofs/Passes/RangeSpecBack.lean`.

If an addition has a result and this is an immediate below 2^63, each operand is an immediate that is not above it.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_nat_add`.
- **Domain:** Calls with two `Nat` objects, also big numbers. The statement has no condition on the operands, so it also speaks of calls with another number of operands, or with one that is no such object (a word, an immediate of 2^63 or more): if such a call has a run whose result is an immediate below 2^63, each operand must be an immediate that is not above it. The C function takes two `Nat` objects and is not meant for those calls, and no test covers them. The law says nothing where the result is anything else than an immediate below 2^63, and not that the sum is right.
- **Used by:** `joint_sum`, `reach_later`, `stay_ok`.
- **Final theorems:** none in the map.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.RangeSpec`.
- **Test:** `faults` in `LeanNative/Tests/RuntimeLawTests.lean`: `Sum`, over small and big numbers; the planted `nat_add`, which cuts off large sums, must break this law and no other.
- **Test:** `judge` in `LeanNative/Tests/RuntimeLawTests.lean`: its case `.sum`: on Linux, in the runs of the linked `nat_add`, an immediate result below 2^63 must not be below any operand that is a `Nat`; single runs, no proof.
- **Since:** #554.
- **How to remove or narrow it:** Verify `lean_nat_add` with its path for big numbers. No final theorem uses the law: it serves `stay_ok`, which says when a way back is of no use. If it were false, a loop could stay slow; its result would be right.

## <a id="SetterSpec"></a>`SetterSpec`

`LeanNative.Proofs.Passes.ScalarSetter.SetterSpec` in `LeanNative/Proofs/Passes/ScalarSetter.lean`.

If a scalar setter on a new object has a result, its argument was a word of the type of the field, and exactly this field has the new value.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** The object is the cell that was allocated last, exclusive, and the offset is the start of a field and a multiple of its width. That the word has the type of the field is a conclusion.
- **Outside the domain:** C cannot tell a word of type `i64` from one of type `usize`, so the outside semantics has to refuse the other type.
- **Used by:** 97 declarations in 29 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `factor_passSound`, `foldScalarInit_passSound`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for all four widths.
- **Since:** #327, #426, #519, #531.
- **How to remove or narrow it:** For words of the right type it is what `ShimAgreeOn.sset` says of a constructor, if `ext` has `ExternDet` and `ExternSerial`. The type of the word would then be a premise.

## <a id="ObjSetterSpec"></a>`ObjSetterSpec`

`LeanNative.Proofs.Passes.UnpackExt.ObjSetterSpec` in `LeanNative/Proofs/Passes/UnpackExt.lean`.

Storing an object in a field of an exclusive constructor changes exactly that field: the call has a result with `Q` if and only if `Q` holds of that heap.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** A live object with count 1, a tag below 244, at most 255 fields, the index in range; the value is an object, which may be dead.
- **Used by:** 14 declarations in 8 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: tags 0 to 243, up to 255 fields, freed objects and the object itself as the value.
- **Since:** #527.
- **How to remove or narrow it:** For a stored pointer to a live object that is not the object itself, and for an immediate, it follows from `ShimAgreeOn.oset` (for `CtorObj`, or any condition that the object satisfies) together with `ExternDet` and `ExternSerial` (`setter_of_oset` in `SetterContract.lean`). For a dead pointer and for the object itself it does not (`setter_adds`): there the law says more. Verify `lean_ctor_set`: one store.

## <a id="ObjDeleteSpec"></a>`ObjDeleteSpec`

`LeanNative.Proofs.Passes.UnpackExt.ObjDeleteSpec` in `LeanNative/Proofs/Passes/UnpackExt.lean`.

After the call the cell of the object is gone and nothing else has changed: what its fields point to stays, with its counts. Only this direction: that the call returns is not claimed.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_del_object`.
- **Domain:** A live object without the mark `pers`. The law asks nothing about the count.
- **Outside the domain:** A persistent object: `lean_del_object` frees every object that is no tagged scalar, that one too, and the law does not speak of it. Also the same as for `ShimAgreeOn.del`: a persistent object that has no mark in the model is in the domain, and C could not free it alone.
- **Used by:** `UnpackShims`, `delete_adds`, `delete_of_shims`, `joint_unpack`, `loop_firing`, `model2_shims`, `runModule_refines`, `sink_firing`, `unpackLoops_modRefines_own`, `wide_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `runModule_refines`.
- **Compiler code:** `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `delShallow` in `LeanNative/Tests/RuntimeLawTests.lean`: the cell is freed and its children stay; the object is always exclusive.
- **Since:** #526.
- **How to remove or narrow it:** It follows from `ShimAgreeOn.del` together with `ExternDet` and `ExternSerial` (`delete_of_shims` in `SetterContract.lean`), so it says nothing new about C; `since` is the number of that law. No theorem takes all three. The theorems about a build take this law, inside `UnpackLawful`, and their other premises do not give it (`delete_adds` in `DeleteContract.lean`).

## <a id="NatWordSpec"></a>`NatWordSpec`

`LeanNative.Proofs.Passes.UnpackExt.NatWordSpec` in `LeanNative/Proofs/Passes/UnpackExt.lean`.

The conversion of a small `Nat` gives the number as a 64-bit word, changes nothing, and returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_uint64_of_nat`.
- **Domain:** Immediates below 2^63.
- **Used by:** `UnpackShims`, `delete_adds`, `joint_unpack`, `loop_firing`, `model2_shims`, `natWord_of_cast`, `runModule_refines`, `sink_firing`, `unpackLoops_modRefines_own`, `wide_step`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `runModule_refines`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: small numbers.
- **Since:** #317.
- **How to remove or narrow it:** It is one direction of `NatShimSpec.cast` (`natWord_of_cast` in `UnpackExt.lean`), so it says nothing new about C; `since` is the number of that law. Before, no final theorem used that law. Verify the function of `lean.h`.

## <a id="UnpackLawful"></a>`UnpackLawful`

`LeanNative.Proofs.Passes.UnpackLoopsPass.UnpackLawful` in `LeanNative/Proofs/Passes/UnpackWitness.lean`.

What the stage `unpackLoops` needs: it leaves the module as it is, or three things hold: the runtime obeys `UnpackShims` (`ObjSetterSpec`, `ObjDeleteSpec`, `NatWordSpec` and `RangeShimSpec`), the set `A` contains the four functions that the new code calls (`UnpackLoops.reserved`), and the module calls outside only functions of `A`, whose laws on addresses are assumed.

- **Kind:** domain clause.
- **C functions:** `lean_native_rt_ctor_set`, `lean_native_rt_del_object`, `lean_native_rt_is_scalar`, `lean_native_rt_uint64_of_nat`, `lean_native_rt_box`, `lean_native_rt_unbox`, `lean_native_rt_nat_add`, `lean_native_rt_nat_sub`, `lean_native_rt_nat_mul`, `lean_native_rt_nat_div`, `lean_native_rt_nat_mod`, `lean_native_rt_nat_dec_lt`, `lean_native_rt_nat_dec_le`, `lean_native_rt_nat_dec_eq`, `lean_native_rt_uint8_of_nat`, `lean_native_rt_uint32_of_nat`, `lean_native_rt_usize_of_nat`, `lean_native_rt_uint8_to_nat`, `lean_native_rt_uint16_to_nat`, `lean_native_rt_uint32_to_nat`, `lean_native_rt_uint64_to_nat`, `lean_native_rt_usize_to_nat`, `lean_native_rt_array_get_size`, `lean_native_rt_byte_array_size`, `lean_native_rt_string_utf8_byte_size`.
- **Domain:** All modules; for one that the stage does not change it holds without an assumption. `Measure.lean` evaluates the parts that a program decides; no build does.
- **Used by:** 17 declarations in 6 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.BitpackArray`, `LeanNative.Transform.Decision.UnboxScalarArray`, `LeanNative.Transform.Eligible.UnboxScalarArray`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.Replace.ArrayWrapper`, `LeanNative.Transform.UnboxScalarArray`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the part about the setter.
- **Test:** `delShallow` in `LeanNative/Tests/RuntimeLawTests.lean`: the part about `del_object`.
- **Test:** `natShim` in `LeanNative/Tests/RuntimeLawTests.lean`: the word of a small number; the rows of `RangeShimSpec` name the tests of the others.
- **Since:** #527.
- **How to remove or narrow it:** The parts about `A` are decided for each module. The part about C is `UnpackShims`; each of its laws has a row.

## <a id="callsLawful"></a>`callsLawful`

`LeanNative.Proofs.Passes.PipelineUp.callsLawful` in `LeanNative/Proofs/Passes/PipelineUp.lean`.

The module calls outside only functions of the set `A`, on entry or after the stages `InlineGuard` and `CopyForward`.

- **Kind:** namespace check.
- **C functions:** the functions of the set `A` that the theorem takes.
- **Domain:** All modules. For a given `A` and module it is decided. It looks at the names of calls, not at what a closure holds.
- **Outside the domain:** With `ExtRenameOn` and `ExtDeadOn`, `A` must leave out `get_stdout`, so a module that calls it both on entry and after the two stages does not pass. With the two `From` laws `A` can contain it.
- **Used by:** 24 declarations in 9 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #405.
- **How to remove or narrow it:** A set `A` that contains no function for which the laws on addresses are false. They are false of a C function that gives an address as a number, or a number that depends on one, such as a hash of it. One that returns a pointer which it was given does not break them.

## <a id="ExtRename"></a>`ExtRename`

`LeanNative.Proofs.Passes.HeapRename.ExtRename` in `LeanNative/Proofs/Passes/OmniEvalRename.lean`.

An outside function does not look at addresses: when the addresses from `n₀` on are renamed, `ext` admits the call with renamed arguments in the renamed heap, with the postcondition that some extension of the renaming carries a result satisfying `Q` to this result.

- **Kind:** behaviour of C.
- **C functions:** all outside functions of the program.
- **Domain:** All outside functions of the program, all arguments and heaps for which it admits the call, and all renamings that keep the addresses below `n₀`.
- **Outside the domain:** `addrTag_not_extRename` in `LeanNative/Proofs/Passes/ExtOn.lean`: a function that returns an address as a number, in a program with any module.
- **Outside the domain:** **`lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`** return the address of an object that the Lean runtime holds, and a renaming may move it.
- **Outside the domain:** `lean_native_rt_unbox` and `lean_native_rt_unbox_uint32` on a pointer give a number made from the address.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Used by:** 127 declarations in 51 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `bitpackArray_contractFrom`, `installPar_refines`, `perceus_upFrom_contract`, `unboxScalarArray_contractFrom`, `unbox_passSoundFrom`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: values and heaps under other addresses. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #86.
- **How to remove or narrow it:** Use the form for a set of functions, `ExtRenameOn` or `ExtRenameFrom`.

## <a id="ExtRenameOn"></a>`ExtRenameOn`

`LeanNative.Proofs.Passes.ExtOn.ExtRenameOn` in `LeanNative/Proofs/Passes/ExtOn.lean`.

`ExtRename`, only for the functions of a set `A`: when the addresses from `n₀` on are renamed, `ext` admits the call with renamed arguments in the renamed heap, with the postcondition that some extension of the renaming carries a result satisfying `Q` to this result.

- **Kind:** behaviour of C.
- **C functions:** each function in the set `A` of the theorem.
- **Domain:** The functions of `A`. A theorem about the pipeline assumes either this law for every `n₀`, or `ExtRenameFrom`, which asks for it only for every `n₀` from `N` on. The theorems about threads take a law for one `n₀` only: `installPar_observes` this one, for the next free address of its starting heap, and `installPar_refines` `ExtRename`, for a given `n₀`.
- **Outside the domain:** `withHeld_not_laws` in `LeanNative/Proofs/Passes/PipelineHeld.lean`: a function that returns an object held at an address since before the start; it meets the form with `N` (`withHeld_laws`).
- **Outside the domain:** **`lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`** return the address of an object that the Lean runtime holds, and a renaming may move it.
- **Outside the domain:** `lean_native_rt_unbox` and `lean_native_rt_unbox_uint32` on a pointer give a number made from the address.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Used by:** 96 declarations in 32 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `installPar_observes`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_refines`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: values and heaps under other addresses. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #405.
- **How to remove or narrow it:** The form with `N`, `ExtRenameFrom`, holds for more functions. Verify each function of `A`.

## <a id="ExtRenameFrom"></a>`ExtRenameFrom`

`LeanNative.Proofs.Passes.DeadRel.ExtRenameFrom` in `LeanNative/Proofs/Passes/DeadPass.lean`.

`ExtRenameOn` for each `n₀` from `N` on, that is only for renamings that keep every address below `N`. `N` is above the address of each object that the runtime holds before the start.

- **Kind:** behaviour of C.
- **C functions:** each function in the set `A` of the theorem.
- **Domain:** The functions of `A`.
- **Outside the domain:** `addrWord_not_laws` in `LeanNative/Proofs/Passes/PipelineHeld.lean`: for every `N`: a function that makes a number from the address, as `lean_native_rt_unbox` of a pointer and `lean_native_rt_ptr_addr` do.
- **Outside the domain:** A function that builds an object after the start and keeps it in the runtime, as `lean_obj_once` does for some constants.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Used by:** 24 declarations in 11 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUpFrom`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: values and heaps under other addresses. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #502.
- **How to remove or narrow it:** Verify each function of `A`. In a model, functions that return an object held before the start meet it (`withHeld_laws`); that the C code of `get_stdout` and `get_stderr` does is assumed.

## <a id="ExtDeadOn"></a>`ExtDeadOn`

`LeanNative.Proofs.Passes.DeadRel.ExtDeadOn` in `LeanNative/Proofs/Passes/DeadPass.lean`.

An outside function does not depend on cells that are missing in the second heap, under any renaming of the live ones: `ext` admits the call with renamed arguments in the renamed heap, with the postcondition that some extension of the renaming carries a result satisfying `Q` to this result.

- **Kind:** behaviour of C.
- **C functions:** each function in the set `A` of the theorem.
- **Domain:** The functions of `A`, and each pair of heaps in the relation `DRel`: live objects of the first that the second lacks must be out of reach of the arguments.
- **Outside the domain:** `withHeld_not_laws` in `LeanNative/Proofs/Passes/PipelineHeld.lean`: a function that returns an object held at an address since before the start.
- **Outside the domain:** **`lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`** return the address of an object that the Lean runtime holds, and a renaming may move it.
- **Outside the domain:** `lean_native_rt_unbox` and `lean_native_rt_unbox_uint32` on a pointer give a number made from the address.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Outside the domain:** Functions that compare addresses, as for `ExtDeadOnFrom`.
- **Used by:** 18 declarations in 8 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `optimizeAll_refinesUp`, `optimizeModule_refinesUp`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: the same call with fewer cells in memory. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #405.
- **How to remove or narrow it:** The form with `N`, `ExtDeadOnFrom`, holds for more functions.

## <a id="ExtDeadOnFrom"></a>`ExtDeadOnFrom`

`LeanNative.Proofs.Passes.DeadRel.ExtDeadOnFrom` in `LeanNative/Proofs/Passes/DeadPass.lean`.

`ExtDeadOn`, only for renamings that keep every address below `N`.

- **Kind:** behaviour of C.
- **C functions:** each function in the set `A` of the theorem.
- **Domain:** The functions of `A`, as for `ExtDeadOn`.
- **Outside the domain:** `addrEq_not_laws` in `LeanNative/Proofs/Passes/PipelineHeld.lean`: for every `N`: a function that compares two pointers, one of which dangles, as `lean_native_rt_ptr_eq` and `lean_native_rt_st_ref_ptr_eq` do.
- **Outside the domain:** `isZero_not_dead` in `LeanNative/Proofs/Passes/OwnHeldReject.lean`: for `N = 1`: a model function that tells a cell from a missing one.
- **Outside the domain:** `lean_native_rt_ptr_addr` returns the address. `lean_native_rt_get_set_stdout`, `_get_set_stderr` and `_get_set_stdin` keep their argument in the runtime and return the object kept before.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Used by:** 22 declarations in 10 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_refinesUpFrom`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: the same call with fewer cells in memory. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #502.
- **How to remove or narrow it:** Verify each function of `A`. For `lean_native_rt_string_dec_eq` and `lean_native_rt_sarray_dec_eq`, which compare pointers before the contents, neither the law nor its negation is shown; they stay out of `A`.

## <a id="ExtDeadFrom"></a>`ExtDeadFrom`

`LeanNative.Proofs.Passes.DeadRel.ExtDeadFrom` in `LeanNative/Proofs/Passes/DeadSim.lean`.

`ExtDeadOnFrom` for all outside functions of a program, not only those of a set `A`.

- **Kind:** behaviour of C.
- **C functions:** all outside functions of the program.
- **Domain:** All outside functions of the program, as for `ExtDeadOn`.
- **Outside the domain:** `addrEq_not_laws` in `LeanNative/Proofs/Passes/PipelineHeld.lean`: for every `N`: a function that compares two pointers, one of which dangles, as `lean_native_rt_ptr_eq` and `lean_native_rt_st_ref_ptr_eq` do.
- **Outside the domain:** `isZero_not_dead` in `LeanNative/Proofs/Passes/OwnHeldReject.lean`: for `N = 1`: a model function that tells a cell from a missing one.
- **Outside the domain:** `lean_native_rt_ptr_addr` returns the address. `lean_native_rt_get_set_stdout`, `_get_set_stderr` and `_get_set_stdin` keep their argument in the runtime and return the object kept before.
- **Outside the domain:** `lean_native_rt_apply_*` and compiled functions outside the module run other code, for example the function in a closure. The law must hold for that code too, and nothing checks it. A closure of `ptrAddrUnsafe` breaks it.
- **Used by:** 15 declarations in 4 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `perceus_upFrom_contract`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: the same call with fewer cells in memory. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #502.
- **How to remove or narrow it:** Use the form for a set of functions, `ExtDeadOnFrom`.

## <a id="ExtNorm"></a>`ExtNorm`

`LeanNative.Proofs.Passes.ValNorm.ExtNorm` in `LeanNative/Proofs/Passes/ValNormPost.lean`.

If each word among the arguments and in the object fields of the heap is within the width of its type, so is each word that the outside function returns or leaves in an object field. It may be added to every postcondition that `ext` admits. It says nothing about scalar fields.

- **Kind:** domain clause.
- **C functions:** each outside function.
- **Domain:** All outside functions of the program, for arguments and heaps with words in range.
- **Used by:** 125 declarations in 43 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `guardForward_modRefines`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `selectConvert_passSound`, `unbox_passSoundFrom`, `wordPeephole_passSound`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: the word that comes back is within its type. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #69.
- **How to remove or narrow it:** Follows from the C types: a function that returns `uint8_t` returns 8 bits. State it in the model of words.

## <a id="ObjExt"></a>`ObjExt`

`LeanNative.Proofs.Passes.ObjTypes.ObjExt` in `LeanNative/Proofs/Passes/ObjTypesProofs.lean`.

An outside function returns an object where its signature says object, and leaves a heap in which every object field is an object. It may be added to every postcondition that `ext` admits. That a pointer is live is not said.

- **Kind:** behaviour of C.
- **C functions:** each outside function.
- **Domain:** Functions outside the module with a signature, arguments that are objects where it says so, and a heap in which every object field is an object.
- **Used by:** 47 declarations in 20 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_pipeline_emit_llvm_sim_fn_from`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeAll_refinesUp`, `optimizeAll_refinesUpFrom`, `optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_refines`, `optimizeModule_refinesUp`, `optimizeModule_refinesUpFrom`, `pipeline_emit_llvm_rt_counts`, `pipeline_emit_llvm_rt_from`, `pipeline_emit_llvm_sim_fn_from`, `pipeline_lower_sim_fnJ_from`, `pipeline_lower_sim_fn_from`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem_from`, `pipeline_lower_sim_from`, `runModule_passSound`, `runModule_refines`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: results and fields that must be objects. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #433.
- **How to remove or narrow it:** Follows from the C types for the result. For the heap, verify each function.

## <a id="ExternDet"></a>`ExternDet`

`LeanNative.Semantics.ExternDet` in `LeanNative/Semantics/Equiv.lean`.

What `ext` admits for one call is closed under conjunction: if it admits each of two postconditions, it admits both together. This does not say that the call has one result: an `ext` that admits `Q` exactly if both of two outcomes satisfy `Q` has this law and `ExternSerial`.

- **Kind:** domain clause.
- **C functions:** each outside function.
- **Domain:** All outside functions, arguments and heaps.
- **Outside the domain:** An `ext` that admits a postcondition when some possible result satisfies it, for a function with two possible results: it admits `= 0` and `= 1`, but not both together.
- **Used by:** 70 declarations in 31 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `installPar_observes`, `installPar_refines`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeModule_modRefinesOn_own`, `optimizeModule_modRefinesOn_own_ranges`, `pipeline_emit_llvm_sim_fn`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_mem`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #7.
- **How to remove or narrow it:** It holds of every `ext` that admits `Q` exactly if one fixed result satisfies `Q`, and of every `ext` that admits `Q` exactly if each possible outcome does. These are not the only ones: an `ext` that admits what holds for all but finitely many outcomes has the law too.

## <a id="ExternSerial"></a>`ExternSerial`

`LeanNative.Semantics.ExternSerial` in `LeanNative/Semantics/Equiv.lean`.

A call for which `ext` admits a postcondition has at least one outcome: some value and heap satisfy it.

- **Kind:** domain clause.
- **C functions:** each outside function.
- **Domain:** All outside functions, arguments and heaps for which `ext` admits something.
- **Outside the domain:** An `ext` that admits every postcondition for a call that does not return, or that ends the process.
- **Used by:** 19 declarations in 11 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `installPar_observes`, `installPar_refines`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #7.
- **How to remove or narrow it:** It holds exactly if `ext` admits for no call a postcondition that no value and heap satisfy. So for a call that does not return, `ext` may admit nothing, or only postconditions that can be satisfied.

## <a id="ExtOwnSig"></a>`ExtOwnSig`

`LeanNative.Proofs.Passes.Own.ExtOwnSig` in `LeanNative/Proofs/Passes/OwnPass.lean`.

An outside function takes and leaves references as the table `extSig` says: it releases the owned arguments, leaves the borrowed ones, returns an owned object or no pointer, and changes no cell that the caller can still reach.

- **Kind:** behaviour of C.
- **C functions:** each function to which the table `extSig` gives a row.
- **Domain:** All names, with arguments that the caller owns or borrows as the table says (`CallPre`). The theorem leaves the table open.
- **Outside the domain:** `giveBorrowed_not_rowLaw` in `LeanNative/Proofs/Passes/OwnTable.lean`: a function that returns its borrowed argument without a new reference: in the table a result is always owned.
- **Used by:** 59 declarations in 23 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `optimizeAll_modRefinesOn_own`, `optimizeAll_modRefinesOn_own_ranges`, `optimizeModule_modRefinesOn_own`, `optimizeModule_modRefinesOn_own_ranges`, `pipeline_emit_llvm_sim_fn`, `pipeline_lower_sim`, `pipeline_lower_sim_fn`, `pipeline_lower_sim_fnJ`, `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_mem`, `rowLaw_of_tableSig`.
- **Compiler code:** the law names no C function.
- **Test:** `test` in `verification/continuity/ownership.py`: runs the functions of the table `ownership.json` and looks at the reference counts of the arguments.
- **Since:** #133.
- **How to remove or narrow it:** For the table `ownership.json` it follows from one `RowLaw` for each of the 101 rows (`extOwnSig_tableSig`). For an empty table it is proved (`extOwnSig_empty`).

## <a id="RowLaw"></a>`RowLaw`

`LeanNative.Proofs.Passes.Own.RowLaw` in `LeanNative/Proofs/Passes/OwnTable.lean`.

What one row of the table says about its function: it takes the owned arguments, leaves the borrowed ones, returns an owned object or no pointer, and changes no cell that the caller can still reach.

- **Kind:** behaviour of C.
- **C functions:** the function of the row, one of 101 in `ownership.json`.
- **Domain:** All values and heaps of the model that fit the row, also ones that no run has, such as a word outside its width or a count that no longer moves. There too, what `ext` admits must have the law.
- **Outside the domain:** `giveBorrowed_not_rowLaw` in `LeanNative/Proofs/Passes/OwnTable.lean`: a function that returns its borrowed argument without a new reference: in the table a result is always owned.
- **Used by:** `extOwnSig_empty`, `extOwnSig_tableSig`, `giveBorrowed_not_rowLaw`, `rowLaw_const`, `rowLaw_of_tableSig`.
- **Final theorems:** `extOwnSig_tableSig`.
- **Compiler code:** the law names no C function.
- **Test:** `test` in `verification/continuity/ownership.py`: runs the functions of the table `ownership.json` and looks at the reference counts of the arguments.
- **Since:** #452.
- **How to remove or narrow it:** One proof for each function. `rowLaw_const` is one, for a model function.

## <a id="OracleAgree"></a>`OracleAgree`

`LeanNative.Proofs.Ingest.OracleAgree` in `LeanNative/Proofs/Ingest/IngestRel.lean`.

An outside function behaves the same in the source semantics and in LNIR0: each judgement about the source call holds of the call in LNIR0, with the arguments that are kept.

- **Kind:** domain clause.
- **C functions:** each callee in the table of the theorem.
- **Domain:** The callees in the table that the theorem takes. A callee without arguments that is no C function is read as a constant (`constReadSym`).
- **Used by:** 67 declarations in 21 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #268.
- **How to remove or narrow it:** Define both semantics from one. The functions of `ShimAgreeOn` are not covered here.

## <a id="ApplyAgree"></a>`ApplyAgree`

`LeanNative.Proofs.Ingest.ApplyAgree` in `LeanNative/Proofs/Ingest/IngestRel.lean`.

What the source semantics says about the call of a closure (`LProg.applyCall`), `lean_native_rt_apply_<n>` does in LNIR0. This covers `lean_apply_<n>` of the runtime, the counts of the captured values and the code of the closure, also when that code is a function of the same program.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_apply_1`, `lean_native_rt_apply_2`, `lean_native_rt_apply_3`, `lean_native_rt_apply_4`, `lean_native_rt_apply_5`, `lean_native_rt_apply_6`, `lean_native_rt_apply_7`, `lean_native_rt_apply_8`, `lean_native_rt_apply_9`, `lean_native_rt_apply_10`, `lean_native_rt_apply_11`, `lean_native_rt_apply_12`, `lean_native_rt_apply_13`, `lean_native_rt_apply_14`, `lean_native_rt_apply_15`, `lean_native_rt_apply_16`.
- **Domain:** 1 to 16 arguments, every closure. With the default `applyCall`, which allows no call, the law is empty and the theorem says nothing about runs that call a closure.
- **Outside the domain:** `silent_oracle_not_agree` in `LeanNative/Proofs/Ingest/IngestApplyWitness.lean`: an LNIR0 semantics that never admits a call, if the source semantics admits one.
- **Outside the domain:** The law does not say that the call returns. A closure that does not return has no evaluation only if `applyCall` rejects every postcondition for that call, and no law asks this.
- **Used by:** 51 declarations in 15 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.ClosureUnbox`.
- **Test:** none.
- **Since:** #517.
- **How to remove or narrow it:** A semantics of closures that runs the code behind them.

## <a id="ExtResultsConform"></a>`ExtResultsConform`

`LeanNative.Proofs.Ingest.ExtResultsConform` in `LeanNative/Proofs/Ingest/LCNFConform.lean`.

An outside function returns a value of the declared type, and leaves a heap in which every object field is an object. It may be added to every postcondition that the source semantics admits.

- **Kind:** behaviour of C.
- **C functions:** each callee in the table of the theorem.
- **Domain:** The callees in the table, arguments of the declared types, and a heap in which every object field is an object.
- **Outside the domain:** `idL_not_freeResults` in `LeanNative/Proofs/Ingest/IngestSoundWitness.lean`: the law without the condition on the arguments is false: the C identity function returns the word that it gets.
- **Used by:** 56 declarations in 16 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #268.
- **How to remove or narrow it:** Follows from the C types for the result. For the heap, verify each function.

## <a id="ApplyResultsConform"></a>`ApplyResultsConform`

`LeanNative.Proofs.Ingest.ApplyResultsConform` in `LeanNative/Proofs/Ingest/LCNFConform.lean`.

When the source semantics allows the call of a closure, the result is an object, and every object field of the heap that it leaves is an object. The law does not say that the call returns.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_apply_1`, `lean_native_rt_apply_2`, `lean_native_rt_apply_3`, `lean_native_rt_apply_4`, `lean_native_rt_apply_5`, `lean_native_rt_apply_6`, `lean_native_rt_apply_7`, `lean_native_rt_apply_8`, `lean_native_rt_apply_9`, `lean_native_rt_apply_10`, `lean_native_rt_apply_11`, `lean_native_rt_apply_12`, `lean_native_rt_apply_13`, `lean_native_rt_apply_14`, `lean_native_rt_apply_15`, `lean_native_rt_apply_16`.
- **Domain:** 1 to 16 arguments, all of them and the closure objects, in a heap in which every object field is an object. Every closure, also when its code is a function of the same program.
- **Outside the domain:** `word_oracle_not_conform` in `LeanNative/Proofs/Ingest/IngestApplyWitness.lean`: a source semantics in which the call of a closure gives a word, not an object.
- **Used by:** 52 declarations in 14 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `ingest_sound_closed`, `ingest_sound_closed_world`, `ingest_sound_final`, `ingest_sound_folded`, `ingest_sound_part`, `ingest_sound_part_world`, `lcnf_build_emit_llvm_sim_fn_from`, `lcnf_part_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`, `lcnf_pipeline_emit_llvm_sim_fn`, `lcnf_pipeline_emit_llvm_sim_fn_from`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.ClosureUnbox`.
- **Test:** none.
- **Since:** #517.
- **How to remove or narrow it:** A semantics of closures that runs the code behind them.

## <a id="ExtRaises"></a>`ExtRaises`

`LeanNative.Proofs.Lowering.RtSim.ExtRaises` in `LeanNative/Proofs/Lowering/RtCounts.lean`.

A declared function with the bound `w` in `grow` raises the count of no cell without the mark `pers` by more than `w`. For each postcondition that `ext` admits, it also admits a stronger one under which: the next free address does not go down; the cells in `P` are the same before and after; each cell outside `P` has the mark `pers`, whatever its count, or a count of at most `w + 1`, or was there without the mark before and has at most `w` more than then; and neither the result nor a cell outside `P` points into `P`.

- **Kind:** behaviour of C.
- **C functions:** each function to which `grow` gives a bound.
- **Domain:** Each address of `P` is below the next free address. The arguments do not point into `P`, and no cell outside `P` does; the cells in `P` may point to each other. The law says nothing about the cells outside `P` that are gone, and `ext` may admit other results as well.
- **Outside the domain:** A function that can return an object in `P`. So the objects that `get_stdout`, `get_stderr` and the constants return must not be in `P`; if they are persistent, their cells must have the mark.
- **Outside the domain:** A function that copies a shared array, or fills one with an object: no bound holds for all its arguments.
- **Used by:** `all_raises`, `append_raises`, `joint_raises`, `joint_together`, `keeps_of_countsOK`, `keeps_of_incs`, `pair_emitted`, `pipeline_emit_llvm_rt_counts`, `program_counts`, `say_emitted_counts`.
- **Final theorems:** `pipeline_emit_llvm_rt_counts`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #508.
- **How to remove or narrow it:** Verify each function that `grow` names.

## <a id="ExtTags"></a>`ExtTags`

`LeanNative.Proofs.Lowering.RtSim.ExtTags` in `LeanNative/Proofs/Lowering/RtReads.lean`.

A declared function makes no constructor object into something else. For each postcondition that `ext` admits, it also admits a stronger one under which the next free address does not go down, each live object is below it, and each live object at an address that was given out before is a constructor object or has the tag that it had before.

- **Kind:** behaviour of C.
- **C functions:** each function in the set `ok` of the theorem.
- **Domain:** The functions in `ok`, in a heap whose live objects are all below the next free address. `ext` may admit other results as well.
- **Used by:** 13 declarations in 6 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_emit_llvm_rt_counts`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #508.
- **How to remove or narrow it:** Verify each function in `ok`. A new object has a new address in LNIR0, so memory that C uses again does not break the law.

## <a id="ShimOwn"></a>`ShimOwn`

`LeanNative.Proofs.Lowering.ObjRel.ShimOwn` in `LeanNative/Proofs/Lowering/ObjMono.lean`.

`inc` and `dec` do in memory what the heap says for one reference; a release that frees an object frees what only it holds. Both return, and the allocator knows the blocks that are left.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_inc`, `lean_native_rt_dec`.
- **Domain:** A memory that holds the heap (`HeapMemS`: each live cell has a tag below 244 and fewer than 256 fields, so none is an array), in a state of the allocator (`R`) that knows its blocks. For `inc` the counts after, for `dec` those before are below 2^31; for `dec` the heap has at most 2^64 cells.
- **Outside the domain:** `strictRt_not_freeInc` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law for `inc` without the bound on the counts after: from 2^31 - 1 the count cannot rise.
- **Outside the domain:** `strictRt_not_freeDecFrame` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: a law that also keeps every byte outside the live objects: the allocator writes its own records there.
- **Used by:** 39 declarations in 10 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `inc` and `dec`, for the laws on addresses and the frame; no test relates a heap to memory.
- **Since:** #182.
- **How to remove or narrow it:** Verify `lean_inc` and `lean_dec` of `lean.h`. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimBox64"></a>`ShimBox64`

`LeanNative.Proofs.Lowering.ObjRel.ShimBox64` in `LeanNative/Proofs/Lowering/ObjRel.lean`.

Boxing a word gives the word of the immediate, unboxing it gives the number back. Memory is exactly as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box`, `lean_native_rt_unbox`.
- **Domain:** Words `n` with 2n + 1 below 2^64, and for `unbox` the words that stand for an immediate.
- **Used by:** 34 declarations in 10 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `rangeShim` in `LeanNative/Tests/RuntimeLawTests.lean`: words below 2^63.
- **Since:** #405.
- **How to remove or narrow it:** Verify `lean_box` and `lean_unbox`: a shift each. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimProj"></a>`ShimProj`

`LeanNative.Proofs.Lowering.ObjRel.ShimProj` in `LeanNative/Proofs/Lowering/ObjShim.lean`.

Reading an object field gives the pointer or immediate that stands there. Memory is exactly as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get`.
- **Domain:** A memory that holds the heap (`HeapMemS`: each live cell has a tag below 244 and fewer than 256 fields, so none is an array), in a state of the allocator (`R`) that knows its blocks; a live object that has the field, and an index below 2^31.
- **Outside the domain:** `strictRt_not_freeProj` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law without the condition that the allocator knows the blocks: the witness reads at address 8, which was never handed out.
- **Used by:** 31 declarations in 10 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of `ctor_get`, for the laws on addresses and the frame.
- **Since:** #191.
- **How to remove or narrow it:** Verify `lean_ctor_get`: one load. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimSGet"></a>`ShimSGet`

`LeanNative.Proofs.Lowering.ObjRel.ShimSGet` in `LeanNative/Proofs/Lowering/ObjScalar.lean`.

Reading a scalar field gives the word that stands there. Memory is exactly as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_get_uint8`, `lean_native_rt_ctor_get_uint16`, `lean_native_rt_ctor_get_uint32`, `lean_native_rt_ctor_get_uint64`.
- **Domain:** A memory that holds the heap (`HeapMemS`: each live cell has a tag below 244 and fewer than 256 fields, so none is an array), in a state of the allocator (`R`) that knows its blocks; a live object with a field of this type at the offset, which is a multiple of the width and below 2^31.
- **Outside the domain:** `strictRt_not_freeSGet` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law without the condition that the allocator knows the blocks.
- **Outside the domain:** `strictRt_not_unalignedSGet` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law without the condition that the offset is a multiple of the width.
- **Used by:** 39 declarations in 14 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.ParLower`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of the four functions, for the laws on addresses and the frame.
- **Since:** #198.
- **How to remove or narrow it:** Verify the four functions of `lean.h`: one load each. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimBox32"></a>`ShimBox32`

`LeanNative.Proofs.Lowering.ObjRel.ShimBox32` in `LeanNative/Proofs/Lowering/ObjMono.lean`.

Boxing a 32-bit word gives the word of the immediate; unboxing gives the low 32 bits of the number. Memory is exactly as before.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_box_uint32`, `lean_native_rt_unbox_uint32`.
- **Domain:** All 32-bit words, and for `unbox_uint32` the words that stand for an immediate. For a target with 64-bit pointers.
- **Used by:** 37 declarations in 10 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Analysis.RangePlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.Transform.NatCountdownSpec`, `LeanNative.Transform.RangeSpec`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `byHand` in `LeanNative/Tests/RuntimeLawTests.lean`: cases of the two functions, for the laws on addresses and types.
- **Since:** #202.
- **How to remove or narrow it:** Verify the two functions of `lean.h`. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimAllocS"></a>`ShimAllocS`

`LeanNative.Proofs.Lowering.ObjRel.ShimAllocS` in `LeanNative/Proofs/Lowering/ObjAllocS.lean`.

The allocation returns a new block at a multiple of 8, with the header of an exclusive constructor of this tag and number of fields, apart from every live object. The old objects stay.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_alloc_ctor`.
- **Domain:** A memory that holds the heap (`HeapMemS`: each live cell has a tag below 244 and fewer than 256 fields, so none is an array), in a state of the allocator (`R`) that knows its blocks and has room for the object and 8 bytes more, beside the room that is to be left afterwards. Tag below 244, fewer than 256 object fields, fewer than 1024 bytes of scalars.
- **Outside the domain:** `strictRt_not_freeAlloc` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: a law without the bound on the number of fields: the witness asks for 256.
- **Outside the domain:** `strictRt_not_freeAllocFrame` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: a law that also keeps every old byte: the allocator writes its own records.
- **Used by:** 40 declarations in 12 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`.
- **Test:** none.
- **Since:** #200.
- **How to remove or narrow it:** Verify `lean_alloc_ctor` with the allocator. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimCSet"></a>`ShimCSet`

`LeanNative.Proofs.Lowering.ObjRel.ShimCSet` in `LeanNative/Proofs/Lowering/ObjInit.lean`.

The store writes the 8 bytes of the pointer at its field and changes no other byte.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set`.
- **Domain:** A constructor that the allocator knows (`CtorBlock`) with more than `i` object fields.
- **Outside the domain:** `strictRt_not_freeCSet` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law without the condition that a constructor is there: the witness stores at address 0.
- **Used by:** 39 declarations in 11 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `objSetter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, with tags 0 to 243 and up to 255 fields.
- **Since:** #201.
- **How to remove or narrow it:** Verify `lean_ctor_set`: one store. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="ShimSSet"></a>`ShimSSet`

`LeanNative.Proofs.Lowering.ObjRel.ShimSSet` in `LeanNative/Proofs/Lowering/ObjScalarSet.lean`.

The store writes the bytes of the scalar at the offset and changes no other byte.

- **Kind:** behaviour of C.
- **C functions:** `lean_native_rt_ctor_set_uint8`, `lean_native_rt_ctor_set_uint16`, `lean_native_rt_ctor_set_uint32`, `lean_native_rt_ctor_set_uint64`.
- **Domain:** A constructor that the allocator knows (`CtorBlock`), and an offset behind the object fields, a multiple of the width, below 2^31, with the scalar inside the block.
- **Outside the domain:** `strictRt_not_freeSSet` in `LeanNative/Proofs/Lowering/ObjLawCex.lean`: the law without the condition that a constructor is there: the witness stores at address 0.
- **Used by:** 43 declarations in 13 modules, named in `verification/continuity/runtime-laws.json`.
- **Final theorems:** `pipeline_lower_sim_fn_obj_calls_mem`, `pipeline_lower_sim_fn_obj_calls_mem_from`, `pipeline_lower_sim_fn_obj_mem`, `pipeline_lower_sim_fn_obj_mem_from`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, `sipRoundV1Boxed_pipeline_bytemem_correct`.
- **Compiler code:** `LeanNative.Analysis.UnpackPlan`, `LeanNative.Backend.LLVMLower`, `LeanNative.Backend.ParLLVMCheck`, `LeanNative.Backend.RuntimeAbi`, `LeanNative.IR.IngestValidate`, `LeanNative.IR.LCNFIngest`, `LeanNative.Transform.FoldScalarInit`, `LeanNative.Transform.UnpackLoops`.
- **Test:** `setter` in `LeanNative/Tests/RuntimeLawTests.lean`: the bytes that change, for all four widths.
- **Since:** #198.
- **How to remove or narrow it:** Verify the four functions of `lean.h`: one store each. `strictRt` in `ObjLawCex.lean` is a model of the runtime with the asserts of `lean.h`, and meets it; it is not the C code.

## <a id="Ordinary"></a>`Ordinary`

`ThreadRules.Ordinary` in `LeanNative/Proofs/Par/Refine.lean`.

The outside semantics `E` admits no call of a name that the threaded loop reserves: the operations on threads, and the two new functions that the transformation adds for `f`.

- **Kind:** domain clause.
- **C functions:** none, it is about the names that `E` knows.
- **Domain:** All names and calls.
- **Used by:** `installPar_observes`, `installPar_refines`.
- **Final theorems:** `installPar_observes`, `installPar_refines`.
- **Compiler code:** the law names no C function.
- **Test:** none.
- **Since:** #365.
- **How to remove or narrow it:** A decided check that no outside function of the program has one of these names.

## <a id="OutsideOK"></a>`OutsideOK`

`LeanNative.Replace.OutsideOK` in `LeanNative/Proofs/Replace/CallersProof.lean`.

A function outside the module that is called with words of the types of its signature returns a word of its type. It may be added to every postcondition that the outside semantics admits.

- **Kind:** behaviour of C.
- **C functions:** each function outside the module that it calls.
- **Domain:** The functions with a signature that the module calls and does not declare. For objects the law says nothing.
- **Used by:** `checked_eval`, `every_call_words`, `installed_program`.
- **Final theorems:** `every_call_words`, `installed_program`.
- **Compiler code:** the law names no C function.
- **Test:** `laws` in `LeanNative/Tests/RuntimeLawTests.lean`: the word that comes back is within its type. Each function runs in three states of memory; `judge` compares the runs.
- **Since:** #394.
- **How to remove or narrow it:** Follows from the C types. The Lean source says that nothing checks it.
