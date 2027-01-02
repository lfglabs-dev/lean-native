# Map of proof continuity

<!-- Made by verification/continuity/proof_map.py --write from map.json and levels.json. -->

From a Lean declaration to the bytes that run. This page is generated: change `verification/continuity/map.json`, then run `python3 -I verification/continuity/proof_map.py --write`.

It extends the inventory in `report.py`, which takes its theorem lists from the same file. The theorems for the one program
`SipRound` (all premises shown for that program) stay in `report.py`, `SLICE_INSTANCES`.

How to read it: a chain is as strong as its weakest edge. No route has a chain of proved edges from the source to the file.
For each program the edges `lcnf`, `object`, `stock` and `link` are trusted.

`--check` compares this page with the data, and looks whether the files and names in the data exist in the tree; `--check-premises` lets Lean read the hypotheses
and the axioms of each theorem. What they do not check is in the
[README](../verification/continuity/README.md#what-the-checks-of-the-map-say): above all, whether a theorem speaks about the function that
production runs, and whether the sentence for a premise describes it well. That was done by reading. **The sentences on this page are written by hand, and no check finds a false one**; only numbers and lists that a table takes from `levels.json` are measured.

## Categories

Five are classes of an edge, here from strong to weak. Two are lists beside the edges.

- **proved** (proved for all inputs): a theorem covers all inputs. Of an edge, no premise is open. Of a pass, no premise is open but the one that its contract `PassSound` always has: what the caller observes is in `ObsClosed` ([obs-closed](#law-obs-closed)). Nobody proves that of a caller; the table of the passes marks it "of the contract", and it stands at every pass whose theorem gives this contract.
- **conditionally proved**: a theorem covers all inputs that meet its premises, and at least one premise is open, or an assumption stands beside the theorem. Each is named at the edge.
- **validated** (translation validation): a checker looks at each program or build, and what it does not accept is not used. Whether the checker itself is proved stands at the edge.
- **tested** (tested only): no theorem and no checker, only tests of some programs.
- **trusted**: assumed. Tests may exist; they are named at the edge.
- **known contract violation**: an input is known for which an edge or a law, as it is stated here, is false.
- **unsupported fragment**: code that a route does not take: the build stops, or the code goes another way.

## Coverage at five levels

Measured at commit `d4d6ed4ce092` on 2027-01-02, for the 24 programs in `benchmarks/ordinary/programs`, on the route `hybrid`, by

```sh
lake build LeanNativeProofs && python3 -I verification/continuity/levels.py --measure
```

It runs for each program `MeasureLevels.lean` (30 s in all, at most 2 s), `Measure.lean` (1020 s in all, at most 174 s), `MeasureRuntimeCalls.lean` (233 s in all, at most 19 s), `MeasureIngestBlockers.lean` (24 s in all, at most 1 s) and writes [`levels.json`](../verification/continuity/levels.json), which has a row for each function.

The page does not say whether files have changed since then. `levels.json` has a digest for each group of files on which the numbers depend; `proof_map.py --check` compares them with the tree and prints a warning.

The numbers say which functions meet the conditions that a script can evaluate on a program. **Some of these conditions let a call through only because a law about the function called is assumed.** The rows with the laws `-from` assume them for `lean_native_rt_apply_*`, which runs any closure, and for compiled Lean functions `l_*` outside the module, without a look at their code; if these calls are refused (`opt_from_strict` in `levels.json`), the rows are 0. The laws of the runtime and the conditions at entry stay assumed for each of them (see [Premises](#premises)), so no number here counts functions that are proved from source to file. Ingestion and the later edges have rows of their own.

### Transformations

The passes of the route `hybrid` up to the optimization of LNIR0 and the choice of the cone, in order: those of the driver, and the stages of `defaultPasses` that `optimizeModuleCore` runs. Later steps of the same build also change what is emitted and have no row: `annotateExtAttrs` puts ABI attributes into the LLVM module (edge [attrs](#attrs)), and `stripOverriddenCDefs` and `constReadWrappers` change the text of `stock.c` (edge [stock](#stock)). Not here, because the default build does not run them: the loops of `--enable-dataflow` (edge [dataflow](#dataflow)), a replaced kernel ([install](#install)), threads ([par-plan](#par-plan)). The category is that of the pass alone, inside the semantics of LNIR0 (`const-fold`: of LCNF; `source-rewrite` works on `Expr`, and Lean's kernel checks its equations). **A pass that is proved alone does not make the pipeline proved:** the edge `opt` keeps its class, and its theorems need the laws of all passes together. 

**What a theorem about a pass gives.** The passes called proved have `PassSound ext Adm (fun _ => True) pass`, for every behaviour `ext` of outside functions and every condition `Adm` at entry. It says for every module `m` (`ModRefines`): each function that `m` finds by name is found in the new module too, with the same parameters, and what its old body guarantees from an entry in `Adm` its new body guarantees too, with the same `ext`. "Guarantees" is `OmniEval` with a postcondition; if the old body has none, for example because it does not end or its meaning is not defined, nothing is said. The postcondition must be `ObsClosed`: it may look only at the value as a tree, and at the liveness and the trees of the chosen roots, not at addresses. The other passes of the edge `opt` give the same under their premises; `perceus-reuse` gives it only for the fewer postconditions in `ObsUp`, which stay true when more becomes live or defined. For a row of the edge `opt` the column has the open premises of the theorem named there, and the condition at entry by its Lean name. They are not read from the source text: the theorem is registered in `map.json`, and `--check-premises` compares its premises, what it gives and its statement with the compiled theorem. `--check` asks that what it gives names the function that the pipeline runs. It admits "proved" only for `PassSound ext Adm (fun _ => True)` of that function, with `ext` and `Adm` free and no premise besides those of the definition. For a pass of another edge the column has the open premises of the general theorems of that edge.

"Changes" counts declarations that differ after the pass, also by new numbers of variables only. For `source-rewrite` it counts the functions that were replaced, not those where the rewrite was refused; for `const-fold` it compares the input of `foldDecls` with its output.

| Pass | Edge | Theorem about the pass | Category | Open premises | Changes something in | Declarations | Note |
|---|---|---|---|---|---|---|---|
| source-rewrite | [rewrite](#rewrite) | none | **validated** | no theorem; see [rewrite](#rewrite) | 1 of 24 | 1 | works on `Expr`, before LNIR0; Lean's kernel checks an equation for each rewrite; there is no general theorem |
| const-fold | [fold](#fold) | `fold_sound` in `Ingest/ConstFoldSound.lean` | **conditionally proved** | [constant-body](#law-constant-body) | 0 of 24 | 0 |  |
| unpack-loops | [opt](#opt) | `runModule_refines` in `Passes/UnpackLoopsPass.lean` | **conditionally proved** | [obj-setter](#law-obj-setter), [obj-delete](#law-obj-delete), [nat-word](#law-nat-word), [range-shim](#law-range-shim), [unpack-lawful](#law-unpack-lawful), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start) (`unpackAdm ∧ objAdm`), [obs-closed](#law-obs-closed) (of the contract) | 6 of 24 | 22 |  |
| inline-cases (stage 1) | [opt](#opt) | `guardForward_modRefines` in `Passes/InlineForward.lean` | **conditionally proved** | [ext-norm](#law-ext-norm), [adm-pass](#law-adm-pass) (`inlineAdm`), [obs-closed](#law-obs-closed) (of the contract) | 24 of 24 | 361 | the theorem is about this stage and the `copy-forward` after it, together |
| copy-forward (stage 2 and 8) | [opt](#opt) | `copyForward_passSound` in `Passes/CopyForwardProofs.lean` | **proved** | [obs-closed](#law-obs-closed) (of the contract) | 24 of 24 | 370 | the count is over both stages |
| fold-scalar-init (stage 3) | [opt](#opt) | `foldScalarInit_passSound` in `Passes/FoldScalarInitProofs.lean` | **conditionally proved** | [setter](#law-setter), [obs-closed](#law-obs-closed) (of the contract) | 0 of 24 | 0 |  |
| scalar-join-args (stage 4) | [opt](#opt) | `factor_passSound` in `Passes/ScalarJoinArgsProofs.lean` | **conditionally proved** | [setter](#law-setter), [obs-closed](#law-obs-closed) (of the contract) | 6 of 24 | 10 |  |
| unbox-scalar-tuple (stage 5 and 9) | [opt](#opt) | `unbox_passSoundFrom` in `Passes/UnboxPass.lean` | **conditionally proved** | [ext-rename-from](#law-ext-rename-from), [ext-norm](#law-ext-norm), [adm-pass](#law-adm-pass) (`startsFrom N unboxAdm`), [obs-closed](#law-obs-closed) (of the contract) | 6 of 24 | 20 | the count is over both stages |
| unbox-scalar-array (stage 6) | [opt](#opt) | `unboxScalarArray_contractFrom` in `Passes/UnboxScalarArrayProofs.lean` | **conditionally proved** | [ext-rename-from](#law-ext-rename-from), [array-shim](#law-array-shim), [adm-pass](#law-adm-pass) (`startsFrom N unboxAdm`), [obs-closed](#law-obs-closed) (of the contract) | 0 of 24 | 0 |  |
| bitpack-array (stage 7) | [opt](#opt) | `bitpackArray_contractFrom` in `Passes/BitpackArrayProofs.lean` | **conditionally proved** | [ext-rename-from](#law-ext-rename-from), [array-shim](#law-array-shim), [adm-pass](#law-adm-pass) (`startsFrom N unboxAdm`), [obs-closed](#law-obs-closed) (of the contract) | 0 of 24 | 0 |  |
| perceus-reuse (stage 10) | [opt](#opt) | `perceus_upFrom_contract` in `Passes/PassContract.lean` | **conditionally proved** | [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [adm-pass](#law-adm-pass) (`startsFrom n₀ perceusAdm`), [obs-up](#law-obs-up) | 22 of 24 | 67 | the theorem gives `PassContractUp` only; `PassContract`, so `ModRefines` for all postconditions in `ObsClosed`, is refuted for the entry state `strongAdm` by `perceus_not_contract_of_heapAlias` (`PassContract.lean`), for every `ext` |
| range-spec (stage 11) | [opt](#opt) | `runModule_passSound` in `Passes/RangeSpecProofs.lean` | **conditionally proved** | [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-pass](#law-adm-pass) (`entryAdm`), [obs-closed](#law-obs-closed) (of the contract) | 15 of 24 | 50 | for every plan. If a loop `f` has a way back from its slow part, and another function calls `f` with literals for the parameters that the loop reads up to its first choice, the pass may put the slow part into a function `f._slow` of its own; its checks must succeed |
| kway-loop-reassoc (stage 12) | [opt](#opt) | `kwayLoopReassoc_passSound` in `Passes/KWayLoopReassocProofs.lean` | **proved** | [obs-closed](#law-obs-closed) (of the contract) | 1 of 24 | 1 |  |
| simd-loop-specialize (stage 13) | [opt](#opt) | `simdLoopSpecialize_passSound` in `Passes/SimdLoopSpecializeProofs.lean` | **proved** | [obs-closed](#law-obs-closed) (of the contract) | 1 of 24 | 2 |  |
| select-convert (stage 14) | [opt](#opt) | `selectConvert_passSound` in `Passes/SelectConvertProofs.lean` | **conditionally proved** | [ext-norm](#law-ext-norm), [adm-pass](#law-adm-pass) (`wpAdm`), [obs-closed](#law-obs-closed) (of the contract) | 2 of 24 | 6 |  |
| word-peephole (stage 15) | [opt](#opt) | `wordPeephole_passSound` in `Passes/WordPeepholePass.lean` | **conditionally proved** | [ext-norm](#law-ext-norm), [adm-pass](#law-adm-pass) (`wpAdm`), [obs-closed](#law-obs-closed) (of the contract) | 5 of 24 | 12 |  |
| signed-div-branch (stage 16) | [opt](#opt) | `signedDivBranch_passSound` in `Passes/SignedDivBranchProofs.lean` | **proved** | [obs-closed](#law-obs-closed) (of the contract) | 0 of 24 | 0 |  |
| closeNativeCone | [cone](#cone) | `retained_lookup` in `Continuity/SelectionAndLookup.lean`, `closeNativeCone_eq_fastCone` in `Continuity/EmitContinuity.lean` | **conditionally proved** | [names-nodup](#law-names-nodup), [roundtrip-ok](#law-roundtrip-ok) | 24 of 24 | 32 | "changes": functions that lose their native code |

### Functions

A function is a declaration of the program with a body in Lean's LCNF and at least one parameter. Size: LCNF steps of its source body (`Code.size`), kept through all edges. The last two columns use two different graphs of syntax, and neither says what a run reaches. Source graph: an edge to each function of the program that the LCNF body calls or makes a closure of (`fap` and `pap`). Optimized module: direct calls only, taken before `closeNativeCone` chooses the native functions; the address of a function and what `lean_native_rt_apply_*` runs make no edge. Calls inside code outside the program make no edge in either. A function that two programs contain counts twice; one that a pass adds (`unpackLoops`, `range-spec`) does not count. All rows but the first count native functions only.

| Edge | Condition | functions (size) | of these, in the source graph of `main` | by direct calls of `main` in the optimized module |
|---|---|---|---|---|
|  | in the program | 806 (9985) | 289 (8673) | 149 (6225) |
| [cone](#cone) | **native**: LLVM code of its own, not stock C | 735 (8238) | 251 (6980) | 118 (4986) |
| [ingest](#ingest) | **ingestion only**: `ingest_sound_closed_world` | 685 (8005) | 249 (6904) | 116 (4910) |
| [opt](#opt) | `callsLawful`, laws `ext-rename` and `ext-dead` | 0 (0) | 0 (0) | 0 (0) |
| [opt](#opt) | `callsLawful`, laws with `-from`, **assumed** for `apply_*` and `l_*` | 432 (5039) | 150 (4307) | 68 (2980) |
| [opt](#opt) | laws with `-from`, `apply_*` and `l_*` refused | 0 (0) | 0 (0) | 0 (0) |
| [opt](#opt) | `pipeOwnFrontOK`, rows of `ownership.json` | 106 (624) | 41 (415) | 18 (252) |
| [opt](#opt) | `pipeOwnFrontOK`, rows of `ownership.json`, and `callsLawful` for the module | 0 (0) | 0 (0) | 0 (0) |
| [opt](#opt) | `pipeOwnFrontOK`, empty table | 26 (114) | 13 (64) | 0 (0) |
| [opt](#opt) | `pipeOwnOK`, rows of `ownership.json` | 42 (260) | 16 (169) | 9 (130) |
| [opt](#opt) | `pipeOwnOK`, rows of `ownership.json`, and `callsLawful` for the module | 0 (0) | 0 (0) | 0 (0) |
| [opt](#opt) | `pipeOwnOK`, empty table | 12 (56) | 6 (33) | 0 (0) |
| [lower](#lower) | words only | 12 (51) | 12 (51) | 0 (0) |
| [heap](#heap) | the theorems with `HeapMem` | 0 (0) | 0 (0) | 0 (0) |
| [heap](#heap) | `rtEmitOK` | 640 (7274) | 233 (6214) | 106 (4387) |
| [heap](#heap) | `rtEmitOK`, `countsOK` | 26 (114) | 13 (64) | 0 (0) |
| [heap](#heap) | `rtEmitOK`, `countsOK` with bounds | 96 (577) | 37 (370) | 17 (237) |
| [heap](#heap) | `rtEmitOK`, `readsOK` alone | 139 (1080) | 49 (831) | 25 (659) |
| [opt](#opt), [lower](#lower), [cone](#cone), [attrs](#attrs), [print](#print) | **later edges**: `pipeline_emit_llvm_sim_fn_from`, laws assumed for `apply_*` and `l_*` | 7 (31) | 7 (31) | 0 (0) |
| [opt](#opt), [lower](#lower), [heap](#heap), [cone](#cone), [attrs](#attrs), [print](#print) | **later edges**: `pipeline_emit_llvm_rt_counts` with bounds, the same for both checks; laws assumed for `apply_*` and `l_*` | 20 (138) | 12 (104) | 3 (57) |
| [opt](#opt), [lower](#lower), [heap](#heap), [cone](#cone), [attrs](#attrs), [print](#print) | one of these two, `apply_*` and `l_*` refused | 0 (0) | 0 (0) | 0 (0) |
| [ingest](#ingest), [opt](#opt), [lower](#lower), [heap](#heap), [cone](#cone), [attrs](#attrs), [print](#print) | **both sides**: `ingest_sound_closed_world`, and `pipeline_emit_llvm_sim_fn_from` or `pipeline_emit_llvm_rt_counts` with bounds; laws assumed for `apply_*` and `l_*` | 20 (138) | 12 (104) | 3 (57) |

A program brings its own copy of a helper, told apart here by name and size. "Words only": 12 functions are 2 distinct helpers (`l_isDigit`, size 7: 1 times, `l_next`, size 4: 11 times). Of these, with `pipeline_emit_llvm_sim_fn_from`: 7 functions are 2 distinct helpers (`l_isDigit`, size 7: 1 times, `l_next`, size 4: 6 times).

Of the functions that meet the conditions of both sides, direct calls of `main` in the optimized module reach: of the 7 with `pipeline_emit_llvm_sim_fn_from`, **none**; of the 20 with `pipeline_emit_llvm_rt_counts` with bounds, 3: `l_Tree_find` in bst_insert (size 28), `l_Tree_size` in bst_insert (size 14), `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00run_spec__1` in union_find (size 15). A call through a closure or through code outside the program is not seen.

How to read the rows:

- Three things are kept apart. **The body itself** (local): a check looks at this function only. **All it reaches** (transitive): every row for `ingest`, `lower`, `heap`, `pipeOwnOK` and `pipeOwnFrontOK` counts a function only if the check accepts it and all functions of the program or module that it reaches; the rows of `callsLawful` need the whole module. **Behaviour assumed of outside functions**: a name in a list, a bound in `readBounds` or a row in `ownership.json` lets a call through, and the law about that function stays assumed. The [appendix](#appendix-where-the-conditions-stop) says where the first and the second differ.
- `ingest`: where a function calls a closure, the theorem rests on the laws `apply-results` and `apply-agree`, assumed for every closure. With the older `ingest_sound_final` the row would be 0: it asks its conditions of a whole file, and `main` has a world parameter.
- `opt`: the theorems speak of a whole module, so one call outside the list takes away all its functions. Each program prints and so calls `get_stdout`, which returns an object that the runtime holds; `ext-dead` is false for it. `Measure.lean` refuses a constant that `lean_obj_once` builds after the start, for which `ext-rename-from` and `ext-dead-from` are false, and functions that the table `RuntimeAbi` does not have. `apply_*` and `l_*` (compiled Lean code outside the module) are let in without a look at their C code. That the list of refused names is complete is not proved.
- `pipeOwnFrontOK` and `pipeOwnOK`: these checks look at one function and what it reaches, and so do their rows. The theorems (`optimizeModule_modRefinesOn_own_ranges`, `optimizeModule_modRefinesOn_own`) also ask, for the whole module, that it calls outside only functions of a set `A` (`extCallsIn A m = true`) for which `ext-rename` holds with every `n₀` (`ExtRenameOn A ext n₀`). Every program prints, and `ext-rename` is false for `get_stdout`, so this fails in all of them. The rows "and `callsLawful` for the module" add the condition; they use the weaker `callsLawful`, which also admits the module after its first two stages, and are 0 even so. So these theorems cover no function of the programs; the rows without the condition only say how far the check of ownership gets.
- "The theorems with `HeapMem`" are counted only for functions outside the fragment of words. What `objects` lists in `levels.json` for a function is not every use of an object: it has seven labels (allocation, with reuse; change of a reference count; constant of the module; call of a closure; call of the runtime; call of another function that is not in the module; cases on an object). The object operations that LNIR0 has as `.letOp` have no label: box, unbox, reading a field or a scalar field, the tag, the test for sharing, the address of a function. So an empty list does not say that the function uses no object.
- `cone`, `attrs` and `print` have no row: that no name stands twice is part of `optEmitFnOK`, and the theorems of the other two hold for every module that the build emits.
- `heap`: the theorems with `HeapMem` admit calls only to native functions of words, whatever the ownership table says. Those about calls of the runtime hold for any relation between heap and memory that meets the laws; none is defined for the C runtime. `readBounds` in `MeasureRuntimeCalls.lean` has the bounds; they are not proved. The row "`readsOK` alone" takes every declared function as one that keeps constructor objects. The row of `pipeline_emit_llvm_rt_counts` evaluates both checks with `readBounds` and the same `W`, as the theorem asks. Without `countsOK` and `readsOK`, `pipeline_emit_llvm_rt_from` needs two conditions on the run (`rt-keeps`, `rt-reads`) that no script decides.
- "Later edges" starts behind `unpackLoops`. No count says that a theorem applies to a linked program. `build-exe` does not report these numbers, and the field `proved_decls` of its receipt is not one of them: on `hybrid` it lists every native function.
- What keeps functions out of `ingest`, by construct: the last table of the [appendix](#appendix-where-the-conditions-stop).

### Computational kernels

The rule, decided by `MeasureLevels.lean`: a kernel is a function of the table above that lies on a cycle of the source graph, that is, of calls of functions of the program and closures made of them (`fap` and `pap`). This is syntax: it does not say that the function repeats anything in a run, and repetition without such a cycle is not counted, for example inside a function of Lean's library that is called and not specialized, or by a closure that is given to other code. The rows are those above. A loop by jumps needs no rule: in Lean's LCNF a join point is in scope only in the code after it, never in its own body (`Check.lean` of the compiler), so jumps make no cycle. Not seen: recursion through a closure that is kept in a mutable reference. A function that calls a loop and is not on the cycle itself is no kernel.

| Condition | kernels (size) | of these, in the source graph of `main` | by direct calls of `main` in the optimized module |
|---|---|---|---|
| in the program | 134 (5746) | 130 (5673) | 121 (5075) |
| **native**: LLVM code of its own, not stock C | 124 (5172) | 120 (5099) | 115 (4872) |
| **ingestion only**: `ingest_sound_closed_world` | 122 (5096) | 118 (5023) | 113 (4796) |
| `callsLawful`, laws with `-from`, **assumed** for `apply_*` and `l_*` | 76 (3257) | 72 (3184) | 68 (2980) |
| `pipeOwnFrontOK`, rows of `ownership.json` | 21 (294) | 19 (275) | 18 (252) |
| `pipeOwnOK`, rows of `ownership.json` | 11 (149) | 9 (130) | 9 (130) |
| `rtEmitOK` | 112 (4573) | 108 (4500) | 103 (4273) |
| `rtEmitOK`, `countsOK` with bounds | 19 (256) | 17 (237) | 17 (237) |
| `rtEmitOK`, `readsOK` alone | 26 (640) | 24 (621) | 24 (621) |
| **later edges**: `pipeline_emit_llvm_rt_counts` with bounds, the same for both checks; laws assumed for `apply_*` and `l_*` | 5 (76) | 3 (57) | 3 (57) |
| **both sides**: `ingest_sound_closed_world`, and `pipeline_emit_llvm_sim_fn_from` or `pipeline_emit_llvm_rt_counts` with bounds; laws assumed for `apply_*` and `l_*` | 5 (76) | 3 (57) | 3 (57) |

No kernel meets these conditions: `callsLawful`, laws `ext-rename` and `ext-dead`; laws with `-from`, `apply_*` and `l_*` refused; `pipeOwnFrontOK`, rows of `ownership.json`, and `callsLawful` for the module; `pipeOwnFrontOK`, empty table; `pipeOwnOK`, rows of `ownership.json`, and `callsLawful` for the module; `pipeOwnOK`, empty table; words only; the theorems with `HeapMem`; `rtEmitOK`, `countsOK`; **later edges**: `pipeline_emit_llvm_sim_fn_from`, laws assumed for `apply_*` and `l_*`; one of these two, `apply_*` and `l_*` refused.

In the optimized modules 124 functions are on a cycle of direct calls, with those that a pass added; direct calls lead from `main` to 115 of them.

### Complete programs

`main` and what it reaches in the two graphs, per program. The category is the weakest class of an edge on the way from the source to the file; the numbers say how far the theorems between LCNF and LLVM text get. A letter in the last column is a reason from the second table, with the number of functions where it is about functions. The reasons overlap; repairing one frees no program.

The weakest edges, trusted for every program on the route `hybrid`: [front](#front), [lcnf](#lcnf), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [lto](#lto), [link](#link), [run](#run).

| Program | Weakest category | In the source graph of `main` | of these native | of these under the theorem of `ingest` alone | native, by direct calls of `main` in the optimized module | of these under one theorem of the later edges | What blocks |
|---|---|---|---|---|---|---|---|
| bignum_fib | trusted | 6 | 5 | 5 | 2 | 0 | a d f g2 i2 j2 |
| bit_count | trusted | 10 | 9 | 9 | 2 | 0 | a d f g2 h2 i2 j2 |
| bst_insert | trusted | 11 | 10 | 10 | 6 | 2 | a d f g6 i3 j3 |
| calculator | trusted | 19 | 18 | 18 | 10 | 0 | a d f g10 h7 i9 j10 |
| edit_distance | trusted | 13 | 12 | 12 | 7 | 0 | a d e g7 i7 j7 |
| exceptions | trusted | 8 | 7 | 7 | 2 | 0 | a d f g2 i2 j2 |
| graph_bfs | trusted | 10 | 9 | 9 | 4 | 0 | a d e g4 i4 j4 |
| hashmap_churn | trusted | 19 | 18 | 18 | 10 | 0 | a d e g10 i6 j2 |
| json_parse | trusted | 18 | 15 | 13 | 9 | 0 | a b2 c2 d f g9 i9 j7 |
| kmeans | trusted | 16 | 3 | 3 | 0 | 0 | a b12 d e |
| knapsack | trusted | 8 | 7 | 7 | 2 | 0 | a d f g2 i2 j2 |
| merge_sort | trusted | 13 | 12 | 12 | 6 | 0 | a d f g6 i5 j6 |
| order_report | trusted | 13 | 12 | 12 | 8 | 0 | a d f g8 i5 j7 |
| poly_eval | trusted | 9 | 8 | 8 | 3 | 0 | a d e g3 h3 i3 j3 |
| prefix_sums | trusted | 10 | 9 | 9 | 4 | 0 | a d f g4 i4 j4 |
| priority_queue | trusted | 13 | 12 | 12 | 4 | 0 | a d f g4 i4 j4 |
| records | trusted | 9 | 8 | 8 | 4 | 0 | a d f g4 i3 j4 |
| rle | trusted | 17 | 16 | 16 | 10 | 0 | a d e g10 i10 j7 |
| state_monad | trusted | 9 | 8 | 8 | 2 | 0 | a d f g2 i2 j2 |
| string_builder | trusted | 8 | 7 | 7 | 3 | 0 | a d f g3 i3 j2 |
| text_format | trusted | 9 | 8 | 8 | 3 | 0 | a d e g3 i2 j2 |
| union_find | trusted | 12 | 11 | 11 | 4 | 1 | a d f g4 i3 j3 |
| utf8_decode | trusted | 10 | 9 | 9 | 3 | 0 | a d e g3 i3 j3 |
| wordcount | trusted | 19 | 18 | 18 | 10 | 0 | a d e g10 i8 j5 |

|  | Edge | What blocks | Programs | Functions |
|---|---|---|---|---|
| a | [cone](#cone) | `main` itself stays in stock C | 24 |  |
| b | [cone](#cone) | another function in the source graph of `main` stays in stock C | 2 | 14 |
| c | [ingest](#ingest) | a native function in the source graph of `main` fails the conditions of `ingest_sound_closed_world` | 1 | 2 |
| d | [opt](#opt) | the module calls a function for which `ext-rename` or `ext-dead` is not assumed (`callsLawful`), or `UnpackLawful` fails | 24 |  |
| e | [opt](#opt) | the same with `ext-rename-from` and `ext-dead-from`, assumed for `apply_*` and `l_*` | 9 |  |
| f | [opt](#opt) | both conditions hold with these laws only because they are assumed for `apply_*` or `l_*`, whose code nobody looked at | 15 |  |
| g | [lower](#lower) | a native function that direct calls of `main` reach in the optimized module is outside the fragment of words | 23 | 118 |
| h | [heap](#heap) | one of the functions of `g` fails `rtEmitOK` | 3 | 12 |
| i | [heap](#heap) | one of the functions of `g` fails `countsOK`, also with bounds read in C | 23 | 101 |
| j | [heap](#heap) | one of the functions of `g` fails `readsOK` | 23 | 93 |

What the functions of `g` have, by syntax: call of the runtime 118, reference count 109, allocation 86, cases on an object 38, constant of the module 33, call of a function that is not in the module 28.

### Executables

What is checked of the file that runs, by route. No row proves a relation between the file and the LLVM text: the edges `object`, `lto` and `link` are trusted. **No route of `build-exe` validates the bytes of the linked file against a theorem**, so the number of the 24 programs for which a build does that is 0. A hash in a receipt says which file it was, not that it is right. Tests that compile and run programs are named at the edges; they are not listed here.
The symbol names come from machine code, and that is not always what is linked. Without LTO it is the linked object. With ThinLTO and `canFatLto` it is the file `.nolto.o` that `clang -r` makes of the object, without the bitcode; the link optimizes the bitcode. With `--lto=thin` where `canFatLto` fails, `lnir.o` is only bitcode, and the names come from `lnir.check.o`, a second compile of the same text, which is not linked. A build with no native function reads no symbols.
The sentences in the table were written after reading the code. `--check` sees only that each function named there exists, not that it does what the sentence says.

| Route | In the receipt | Read before the link | Checked in the linked file | In CI only |
|---|---|---|---|---|
| `hybrid`, `olean` | nothing | if some function is native: symbol names of `lnir.o` and `stock.o`, by `nm`: `machineSymbols` in `LeanNative/Driver/BuildExe.lean` | nothing | nothing |
| `dataflow` | nothing | if some function is native: symbol names of `lnir.o` and `stock.o`, by `nm`: `machineSymbols` in `LeanNative/Driver/BuildExe.lean` | nothing | for three programs, built with `--lto=off`: which named functions call which in the linked file, by disassembly, and runs. The bytes of one function of each are read and compared with a changed copy of the same file, which tests the comparison; no expected bytes and no theorem stand behind them: `elf_case` in `verification/demo_ir01_sum_squares.py`, `elf_case` in `verification/demo_ir06_adler32.py`, `elf_case` in `verification/demo_ir11_max_segment_sum.py`, `byte_mutation_case` in `verification/demo_ir01_sum_squares.py`, `byte_mutation_case` in `verification/demo_ir06_adler32.py`, `byte_control` in `verification/demo_ir11_max_segment_sum.py` |
| `hybrid-off` | nothing | if some function is native: symbol names of `lnir.o` and `stock.o`, by `nm`: `machineSymbols` in `LeanNative/Driver/BuildExe.lean` | nothing | for one program, `SipRound`: the bytes of four functions (`l_sipRoundV1`, `l_rotl64Sip`, `l_sipRoundV0`, `l_rotl32Chacha`) in `lnir.o` and in the linked file, against bytes with a theorem in `X86TranslationValidation.lean`; no relocation in them; the call of `l_sipRoundV1` from `_lean_main`; symbols, runs, and changed files that must be refused: `validate_slice_artifact` in `verification/continuity/validate_artifact.py`, `check_symbol_partition_and_relocations` in `verification/continuity/validate_artifact.py` |
| `lnir` | nothing | if some function is native: symbol names of `lnir.o`, by `nm`: `machineSymbols` in `LeanNative/Driver/BuildExe.lean` | nothing | for one program, `SipRound` with a `main` of its own: the 29 bytes of `l_sipRoundV1` that have a theorem stand exactly once in the linked file; symbols of `lnir.o` and `driver_main.o`; two runs. The optimizer has put the calculation into `_lean_main`, so these 29 bytes are not what runs there: the code in `_lean_main` is compared with no theorem, only changed, to see that the exit code changes: `validate_zero_emitc_lnir_artifact` in `verification/continuity/validate_artifact.py` |
| `kernel` | SHA-256 of the file: `finishBuild` in `LeanNative/Driver/Main.lean` | if some function is native: symbol names of `lnir.o` and `stock.o`, by `nm`: `machineSymbols` in `LeanNative/Driver/BuildExe.lean` | nothing | for the kernels of one check: runs, and the code of the kernel by disassembly: `code` in `verification/first-kernel/check.py` |
| `threads` | SHA-256 of the file; also when the parallel build is refused and the file is built without it: `withFields` in `LeanNative/Driver/Par.lean`, `sequentialJson` in `LeanNative/Driver/Par.lean` | if some function is native: symbol names of `lnir.o` and `stock.o`, by `nm`. Before the link, the symbols of every object given to the linker (`driver_main.o` if there is one, `lnir.o`, `stock.o`), by `nm`; judged after the link: `lnir.o` defines each parallel function once and leaves `pthread_create`, `pthread_join` and `abort` undefined, and no other object defines one of them: `machineSymbols` in `LeanNative/Driver/BuildExe.lean`, `inputSymbols` in `LeanNative/Driver/Par.lean`, `objectsOk` in `LeanNative/Driver/Par.lean` | where the thread functions come from, by `nm`, and the stack that the worker can use, by disassembly; no check of the code against a model: `parLinkOk` in `LeanNative/Driver/Par.lean`, `stackOk` in `LeanNative/Driver/ParStack.lean` | nothing |
| `emit-llvm` | nothing | nothing | nothing | nothing |
| `machine-code` | SHA-256 of the file, in the answers of `x86-entry check` and `arm64-code check`; no receipt of `build-exe`: `check` in `verification/machine-code/x86-64/entry/Main.lean`, `main` in `verification/machine-code/arm64/plans/Main.lean` | nothing before the link; the check reads, after it, the objects of the callers that are given with the file: every use of the entry in them is a direct call in an allowed function, and no calling function is defined twice: `callSites` in `verification/machine-code/image/Image/Check.lean`, `definers` in `verification/machine-code/image/Image/Check.lean` | for each plan: the bytes of the entry at its symbol in `.symtab`, and its branches, by a proved checker. For the entry, and on x86-64 also for `cpu_feature_word`: the load segments; that no dynamic relocation writes there and no other program header (RELRO, for example) touches it; that no dynamic symbol and no second symbol names it; that each calling function stands in the file with the bytes of its object, up to relocations, once, and its calls reach the entry. Not checked: callers in objects that are not given, and code that does not call the entry. Run by hand on a program that a person linked: `check` in `verification/machine-code/image/Image/Check.lean`, `checked` in `verification/machine-code/x86-64/entry/Entry/Files.lean` | nothing |

## Known violations

Each row contradicts an edge or a law as it stands here. A case that a law excludes by a condition is no violation; the register of runtime laws lists those; stock Lean calls the same C functions and has no such laws. Where another page or row tells the case, the table only links to it. "An assumption": no theorem of this project is false by the row, but those with this premise say nothing about such a program.

The sentences are written by hand. `--check` sees only that the edges, laws and tests exist and that a quoted text stands at the place it links to. It does not see whether a statement, an input or what was seen is true.

| Violation | Contradicts | Statement and smallest input | What happens | Stock Lean | What is false | Test |
|---|---|---|---|---|---|---|
| <a id="violation-reserved-unsafe-rec"></a>reserved-unsafe-rec | edge [lcnf](#lcnf) | A metaprogram gives the compiled code of `f` with a declaration `f._unsafe_rec`, and changes the record that Lean keeps of the source of `f` to agree with it. Without the change of the record the build stops, also if source text alone declares `f._unsafe_rec`. Beside an `opaque` `f` for which Lean keeps no such record a body of the same type passes; no theorem knows more of that `f` than its type. Input: `noncomputable def f : Nat → Nat \| 0 => 1 \| n+1 => f n`; a `run_cmd` adds the `partial`-marked `f._unsafe_rec := fun _ => 99`, writes this body into `Lean.Elab.Structural.eqnInfoExt` for `f` and compiles `f`; `@[implemented_by f] def h (n : Nat) : Nat := f n`, `def main : IO Unit := IO.println s!"{h 0}"`; `h 0 = 1` is a theorem. | **wrong value**. The program prints 99. `isForgedRec` compares the body with that record. Built by hand on 2027-01-01 with `--backend=hybrid`. | The same: it prints 99. | only an assumption | `stopped` in `LeanNative/Tests/ReservedNameTests.lean`: (`ForgedRec`, `MetaRec`) without the change of the record all three backends stop the build; no test has the change |
| <a id="violation-reserved-redarg"></a>reserved-redarg | edge [lcnf](#lcnf) | A user declaration named `f._redArg` would be called in place of the part of that name that the compiler makes of `f`. The build stops. Input: `@[noinline] def f (n : Nat) (_ : Unit) : Nat := n + 1`, then `@[noinline] def f._redArg (_ : Nat) : Nat := 666`, `def main : IO Unit := IO.println (f 0 ())`; `f 0 () = 1` holds by `rfl`. | **refused build**. The build stops before code is made: the declaration has a name that the compiler gives to parts of `f` (`UserCode.rivals`). The names of the other parts (`_boxed`, `_lam_N`, `_elam_N`, `_closed_N`, `_boxed_const_N`, `_at_…spec_N`) stop it too. A proof with such a name gives no code and passes, unless it is `extern` or `export`. | Wrong value: its C prints 666, with an assertion violation in `getImpureDeclIndices` on stderr. If `f._redArg` stands before `f`, clang refuses the C text. | only an assumption | `stopped` in `LeanNative/Tests/ReservedNameTests.lean`: (`AfterF`, `BeforeF`, `ByMacro`, `BoxedByMacro`, `Closed`) all three backends stop the build and leave no executable |
| <a id="violation-library-redarg"></a>library-redarg | edge [lcnf](#lcnf) | A user declaration with the name of a part that the compiler made of a library function (`List.lengthTR._redArg`) would be compiled as a call of that part. The build stops. Input: `noncomputable def List.lengthTR._redArg (_ : @& List Nat) : Nat := 666`, `def main : IO Unit := IO.println s!"{List.lengthTR._redArg [1]}"`; `List.lengthTR._redArg [1] = 666` holds by `rfl`. | **refused build**. The build stops before code is made: the compiler already knows the name from another module (`UserCode.rivals`). | Wrong value: its C prints 1, with an assertion violation in `TagDeclarationExtension.tag` on stderr. | only an assumption | `stopped` in `LeanNative/Tests/ReservedNameTests.lean`: (`Nonc`) all three backends stop the build and leave no executable |
| <a id="violation-world-given-back"></a>world-given-back | edge [lcnf](#lcnf) | A definition can take the world of an `ST` action apart and return the old one. For the kernel the action is then undone; the compiled code has no world, and the write stays. Input: `put σ r := fun w => match (r.swap 5 : ST σ Nat) w with \| .mk m _ => .mk (7 + m - m) w` and `skip σ r := fun w => .mk 7 w`, for `r : ST.Ref σ Nat`, are equal by a theorem. `equal` compares the sum of their result and `r.get` after them, each in a `runST` of its own; `equal = true` is a theorem. | **wrong value**. The program prints `false`, and the receipt lists `l_put` and `l_skip` as native; `l_equal` is stock C. Built by hand on 2027-01-01 with `--backend=hybrid`; `--backend=lnir` refuses the program. | The same: it prints `false`. | only an assumption | no test |
| <a id="violation-reference-retagged"></a>reference-retagged | edge [lcnf](#lcnf) | A definition can build an `ST.Ref` again for another state type from its public fields. A `runST` inside a pure function then writes to a reference from outside. Input: `retag r := ⟨r.ref, r.h⟩ : ST.Ref σ Nat → ST.Ref τ Nat`, and `swapIn r n := runST fun τ => ST.Prim.Ref.swap (retag (τ := τ) r) n`, called twice on one reference with equal arguments; that both calls give the same is a theorem. | **wrong value**. The comparison of the two results prints `false`, and the receipt lists `l_retag`, `l_swapIn` and `l_both` as native. Built by hand on 2027-01-01 with `--backend=hybrid`; `--backend=lnir` refuses the program. | The same: it prints `false`. | only an assumption | no test |
| <a id="violation-unsafe-writes-constant"></a>unsafe-writes-constant | edge [lcnf](#lcnf) | An `unsafe` function can write to the object of a constant that safe functions read. Input: `def box : Nat × Nat := seed 2`, `def safeFn (_ : Unit) : Nat := box.1`, and an `unsafe` function called by `main` that casts `box` to `IO.Ref Nat` and sets it to 666; `safeFn () = 42` holds by `rfl`. | **wrong value**. The program prints 666. The `unsafe` functions are stock C, and the receipt lists `l_safeFn`, which reads the constant, as native. Built by hand on 2027-01-01 with `--backend=hybrid`; `--backend=lnir` refuses the program. | The same: it prints 666. | only an assumption | no test |
| <a id="violation-implemented-by"></a>implemented-by | edge [lcnf](#lcnf) | `implemented_by` replaces a function by one that computes something else. A macro can write it, so that the source of the function does not show it. Input: `def other (_ : Nat) : Nat := 666`, `macro "quiet " "def " n:ident ":=" v:term : command => `(@[implemented_by other, noinline] def $n : Nat → Nat := $v)`, `quiet def f := fun n => n + 1`, `def main : IO Unit := IO.println (f 0)`; `f 0 = 1` holds by `rfl`. | **wrong value**. The program prints 666, and the receipt lists `l_other` as native. | The same: it prints 666. | only an assumption | `unsafeStep` in `LeanNative/Tests/StockCodegenPrograms.lean`: native code prints what stock Lean prints for an attribute that names another function; the attribute is written by hand there |
| <a id="violation-cpass"></a>cpass | edge [lcnf](#lcnf) | A pass that the program adds to Lean's compiler with `@[cpass]` changes the code of a function. Input: `sumSquares n` is the fold `acc + x * x` over `List.range n`; a `@[cpass]` pass at the end of phase `base` replaces its body by its parameter; argument 5, where the definition gives 30. | **wrong value**. The program prints 5. Built by hand on 2027-01-01 with `--backend=hybrid`: the receipt lists `l_sumSquares` as native. | The same: it prints 5. | only an assumption | `pass` in `LeanNative/Tests/StockCodegenPrograms.lean`: (`Pass`) the program prints 5 and no loop is rewritten by `--enable-dataflow`; the test does not look whether the function is native |
| <a id="violation-register-folder"></a>register-folder | edge [lcnf](#lcnf) | A folder that the program registers with `ConstantFold.registerFolder` replaces an operation by another. Input: `sumSquares n` is the fold `acc + x * x` over `List.range n`; a folder for `UInt64.add` returns `UInt64.sub`; argument 5, where the definition gives 30. | **wrong value**. The program prints 18446744073709551586. Built by hand on 2027-01-01 with `--backend=hybrid`: the receipt lists `l_sumSquares` as native. | The same: it prints 18446744073709551586. | only an assumption | `folder` in `LeanNative/Tests/StockCodegenPrograms.lean`: (`Folder`) the program prints that number and no loop is rewritten by `--enable-dataflow`; the test does not look whether the function is native |
| <a id="violation-extern"></a>extern | edge [lcnf](#lcnf) | `@[extern]` binds a definition to the C function of another one. Its caller is native and calls that. Input: `def other (n : UInt64) : UInt64 := n + 1`, `@[extern "l_other"] def f (n : UInt64) : UInt64 := n`, `@[noinline] def g (n : UInt64) : UInt64 := f n * 2`, `def main : IO Unit := IO.println s!"{g 5} {other 1}"`; the definition gives `g 5 = 10`. | **wrong value**. Built by hand on 2027-01-01 with `--backend=hybrid`: it prints 12 for `g 5`, and the receipt lists `l_g` as native. | The same: it prints 12. | only an assumption | no test |
| <a id="violation-csimp-axiom"></a>csimp-axiom | edge [lcnf](#lcnf) | `@[csimp]` accepts an equation that is only an axiom of the program. The compiler replaces the function, and nothing on the way reports the axiom. Input: `def f (n : UInt64) : UInt64 := n`, `def f' (n : UInt64) : UInt64 := n + 1`, `axiom lie : @f = @f'`, `attribute [csimp] lie`, `@[noinline] def g (n : UInt64) : UInt64 := f n * 2`, `def main : IO Unit := IO.println s!"{g 5}"`; the definition gives `g 5 = 10`. The axiom is false, so the program's logic is inconsistent and also proves `g 5 = 12`. | **wrong value**. Built by hand on 2027-01-01 with `--backend=hybrid`: it prints 12, and the receipt lists `l_g` as native. With a proved equation the value stays right (`Csimp` in `StockCodegenPrograms.lean`, which prints 30). | The same: it prints 12. | only an assumption | no test |
| <a id="violation-stream-address"></a>stream-address | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead) | Told in [ExtRename](runtime-laws.md#ExtRename): `lean_native_rt_get_stdout`; [ExtDeadOn](runtime-laws.md#ExtDeadOn): `lean_native_rt_get_stdout`. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-address-as-word"></a>address-as-word | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRename](runtime-laws.md#ExtRename): “on a pointer give a number”; [ExtRenameFrom](runtime-laws.md#ExtRenameFrom): `addrWord_not_laws`; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `lean_native_rt_ptr_addr`. | **no wrong output known** | the same | only an assumption | `known` in `LeanNative/Tests/RuntimeLawTests.lean`: the exact number of cases in which `unbox` and `unbox_uint32` break the laws; none for `ptr_addr` |
| <a id="violation-dangling-compare"></a>dangling-compare | edge [opt](#opt), law [ext-dead](#law-ext-dead), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `addrEq_not_laws`. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-kept-by-the-runtime"></a>kept-by-the-runtime | edge [opt](#opt), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRenameFrom](runtime-laws.md#ExtRenameFrom): `lean_obj_once`; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `_get_set_stderr`. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-address-in-a-closure"></a>address-in-a-closure | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRename](runtime-laws.md#ExtRename): “A closure of `ptrAddrUnsafe` breaks it”; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): “A closure of `ptrAddrUnsafe` breaks it”. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-index-not-checked"></a>index-not-checked | edge [opt](#opt), law [array-shim](#law-array-shim) | Told in [ArrayShimSpec.ugetImm](runtime-laws.md#ArrayShimSpec.ugetImm): “C does not check the index”; [ArrayShimSpec.fsetPost](runtime-laws.md#ArrayShimSpec.fsetPost): “C does not check the index”; [ArrayShimSpec.usetExclImm](runtime-laws.md#ArrayShimSpec.usetExclImm): “C does not check the index”. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-immediate-too-large"></a>immediate-too-large | edge [opt](#opt), law [range-shim](#law-range-shim), law [init-ok](#law-init-ok) | Told in [RangeShimSpec.test](runtime-laws.md#RangeShimSpec.test): “C boxes 2^63 to the word 1”; [NatShimSpec.test](runtime-laws.md#NatShimSpec.test): “An immediate of 2^63 or more”. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-result-is-kept-object"></a>result-is-kept-object | edge [heap](#heap), law [rt-raises](#law-rt-raises) | Told in [ExtRaises](runtime-laws.md#ExtRaises): “can return an object in `P`”. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-release-runs-code"></a>release-runs-code | edge [heap](#heap), law [rt-ext](#law-rt-ext) | Told in [RtLawsOn.ext](runtime-laws.md#RtLawsOn.ext): “A function that makes an object shared between threads”; [RtLawsOn.ext](runtime-laws.md#RtLawsOn.ext): “A function that releases an argument can run other code”. | **no wrong output known** | the same | only an assumption | no test |
| <a id="violation-write-to-persistent"></a>write-to-persistent | edge [heap](#heap) | Told in [heap](#heap), not covered: “A write to a persistent reference”. | **no wrong output known** | the same | only an assumption, and no theorem of this map has it | `writers` in `LeanNative/Tests/RuntimeLawTests.lean`: the exact number of cases in which the three functions, and `ctor_set_tag`, write to such an object |
| <a id="violation-musttail-riscv"></a>musttail-riscv | edge [object](#object) | Told in [tail-stack](#trust-tail-stack): “RISC-V backend can reject a surviving `musttail` call”. | **refused build** | It writes no `musttail`, so it has no such error. | only an assumption | no test |

## Unsupported, by edge

What the code refuses at each edge, and what becomes of it. Gathered by reading the named functions; the check only tests that they exist.

| Edge | What | Then | Decided by |
|---|---|---|---|
| [front](#front) | A source that Lean does not elaborate | the build stops | `withElaboratedFile` in `LeanNative/Driver/BuildExe.lean` |
| [olean](#olean) | A module without a fresh `.olean`, or for which reading it fails before validation: its source is read, and without a source the build stops | another route | `withIngestInput`, `findFreshOlean?` in `LeanNative/Driver/BuildExe.lean` |
| [rewrite](#rewrite) | A source without a loop word, with a word, attribute, option or command that may change the compiler, or with an import outside `Init` and `Std` | left as it was | `wanted` in `LeanNative/Driver/SourceRewrite.lean` |
| [rewrite](#rewrite) | A definition for which no rule gives a checked equation, or where the new one could do more work or show an effect | left as it was | `define?`, `reach?`, `moreWork?` in `LeanNative/Driver/SourceRewrite.lean`, `LeanNative/Driver/Silent.lean` |
| [lcnf](#lcnf) | A table of Lean's compiler that holds code under another name, or twice | the build stops | `misplaced?` in `LeanNative/IR/ConstFold.lean` |
| [lcnf](#lcnf) | A constant of the program or of a library that the compiler can take for one of its own or of another module, if both are of one package or some file can mean both by the name. A proof stops the build only if it is `extern`, `export` or a forged `f._unsafe_rec`. A library that cannot be read for such names | the build stops | `refuseTakenName` in `LeanNative/IR/IngestValidate.lean` |
| [lcnf](#lcnf) | A C name that the toolchain, another function of the file or the runtime has too | the build stops | `toolchainSymbolCollision?`, `exportSymbolCollision?`, `shimSymbolCollision?` in `LeanNative/IR/IngestValidate.lean` |
| [lcnf](#lcnf) | A copy of a library loop that is not the code this compiler knows | stock C | `whileCopies`, `loopRefusal?` in `LeanNative/Driver/BuildExe.lean`, `LeanNative/IR/LCNFIngest.lean` |
| [fold](#fold) | A constant whose body is not computed to a word: objects, `Nat`s beyond a word, calls outside the list, constants that are refused | left as it was | `constLit?`, `foldable`, `refused` in `LeanNative/IR/ConstFold.lean` |
| [ingest](#ingest) | Code from which `unsafe` can be reached. The whole file, if no one environment shows all code of the libraries | stock C | `policyDecls`, `refusedUnsafe` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A constant (no parameters), and a declaration with `extern` | stock C | `ingestLocalImpureModule`, `lowerImpureDecl` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | `Float` and `Float32`, in a type or a field | stock C | `classifyImpureType?`, `ssetShim?` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | String literals, `Nat` literals beyond an immediate, closures of an `extern` function, calls of a closure with more than 16 arguments or an unboxed result | stock C | `lowerImpureCode` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A wrapper with packed arguments, and a call of it or of a function that only stock C may call | stock C | `refusedCallee` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A call of an `extern` with inline C text, or of a primitive that is declared again with another meaning | stock C | `inlineExternCallers`, `foreignPrimCallers` in `LeanNative/IR/IngestValidate.lean` |
| [ingest](#ingest) | A function whose translation the validator does not accept, and the small parts of a loop that stock C keeps | stock C | `ingestValidatedModule`, `partsOfStockLoops` in `LeanNative/IR/IngestValidate.lean` |
| [dataflow](#dataflow) | A function that is not `UInt64 → UInt64`, is no known loop, or has other code under the plain toolchain | left as it was | `dataflowSig?`, `tryCheckedDataflow`, `stockCandidates` in `LeanNative/Driver/BuildExe.lean` |
| [opt](#opt) | A module that the check of the first stage does not accept: nothing is inlined in it | left as it was | `accepts` in `LeanNative/Transform/InlineGuard.lean` |
| [opt](#opt) | A module for which `unpackLoops` has no plan that `build` accepts | left as it was | `runModule` in `LeanNative/Transform/UnpackLoops.lean` |
| [opt](#opt) | Code that no rule of a stage matches | left as it was | `defaultPasses` in `LeanNative/Transform/Pipeline.lean` |
| [offer](#offer) | A function for which no kernel term is found, or whose equation or program the gate refuses | another route | `kernelOf?`, `accept`, `programRefusal` in `LeanNative/Driver/KernelOffer.lean`, `LeanNative/Driver/ReplaceGate.lean` |
| [handover](#handover) | A kernel that cannot be installed in the second process, or an error there before the program is finished: the reason goes into the file `refusal`, and the build goes on without the kernel | another route | `attempt`, `runKernelInstall` in `LeanNative/Driver/KernelRoute.lean`, `LeanNative/Driver/Main.lean` |
| [install](#install) | A module or a text in which something else than the kernel, or no call of it, is left | another route | `closedRefusal`, `textRefusal`, `install` in `LeanNative/Driver/ReplaceGate.lean`, `LeanNative/Driver/KernelRoute.lean` |
| [cone](#cone) | `_lean_main`, initializers, a function that calls one of stock C without a known signature, and one that the lowering refuses | stock C | `closeNativeCone` in `LeanNative/Driver/BuildExe.lean` |
| [whole](#whole) | A program with one function that is not native, a constant that is read, or a `main` with more than one argument | the build stops | `classifyFromIngested`, `planBackendDispatch` in `LeanNative/Driver/BuildExe.lean`, `LeanNative/Driver/BackendMode.lean` |
| [whole](#whole) | A direct import of the program other than `Init` | the build stops | `classifyAndEmitSource` in `LeanNative/Driver/BuildExe.lean` |
| [whole](#whole) | Native code that still refers to a Lean function `l_*` outside `lnir.o` | the build stops | `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean` |
| [par-plan](#par-plan) | Another host than x86-64 Linux with glibc, and options that the route does not take | the build stops | `workersOf` in `LeanNative/Driver/Par.lean` |
| [par-plan](#par-plan) | A program without a loop that is a sum or fold of a known form | another route | `planOf`, `pickRecognised` in `LeanNative/Driver/Par.lean` |
| [par-install](#par-install) | A made name that is taken, a program with initializers, a function that cannot be installed | another route | `installRefusal`, `hasStartup` in `LeanNative/Driver/Par.lean` |
| [lower](#lower) | A function or a module that the lowering does not accept or that does not parse back | stock C | `lowerDeclToFn`, `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean` |
| [heap](#heap) | A runtime function without a row in the table of the ABI | stock C | `lookupRuntimeShim?` in `LeanNative/Backend/RuntimeAbi.lean` |
| [par-lower](#par-lower) | A threaded text that the check refuses | another route | `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean` |
| [attrs](#attrs) | A module whose text with attributes does not parse back to the same tree | the build stops | `verifyAnnotatedExtAttrs?` in `LeanNative/Backend/ExtAttrs.lean` |
| [attrs](#attrs) | A target that the driver does not know (`.hostUnknown`) | the build stops | `verifyAnnotatedExtAttrs?` in `LeanNative/Backend/ExtAttrs.lean` |
| [print](#print) | A module that does not parse back to the same tree | the build stops | `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean` |
| [print](#print) | `--simd` with another command than `build-exe` and `emit-llvm`, without a program, in `build-exe` with another backend than `hybrid`, or with `--dataflow-workers` | the build stops | `runMain` in `LeanNative/Driver/Main.lean` |
| [lnir-main](#lnir-main) | A program without a native `_lean_main`, or one where it has more than one parameter | the build stops | `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean` |
| [object](#object) | Text that clang does not compile, for example a call marked `musttail` that the backend for RISC-V cannot make ([musttail-riscv](#violation-musttail-riscv)) | the build stops | `compileGenerated`, `runCheckedCmd` in `LeanNative/Driver/BuildExe.lean` |
| [object](#object) | `--cpu` given twice, with a value that is not in the list for the processor, with another backend than `hybrid`, or, other than `x86-64`, with `--dataflow-workers`; a level for which clang names no processor or no features | the build stops | `ofArgs`, `resolve` in `LeanNative/Driver/CpuLevel.lean` |
| [lto](#lto) | A toolchain whose clang does not pass the probe, and macOS, if `--lto` is not given: without LTO. With `--lto=thin` only `lnir.o` is bitcode, and `stock.o` is not optimized with it | another route | `canFatLto`, `buildLtoMode` in `LeanNative/Driver/BuildExe.lean`, `LeanNative/Driver/Main.lean` |
| [link](#link) | A native object that lacks a native function, or a stock object that defines one | the build stops | `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean` |
| [link](#link) | A function of an imported module of the user: only `driver_main.o`, `lnir.o`, `stock.o` and `cpu.o` are linked with the libraries of Lean, so the name stays undefined and the linker stops | the build stops | `buildExecutableFromClassified`, `linkWithLeanRuntime` in `LeanNative/Driver/BuildExe.lean` |
| [link](#link) | An object in which `nm` finds no defined symbol; a `stock.o` that names a symbol `lean_native_rt_*`; a native object that defines an initializer or a closed term | the build stops | `machineSymbols`, `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean` |
| [par-link](#par-link) | A file in which the thread functions, a made symbol or the stack use is not as expected | another route | `parLinkOk`, `stackOk` in `LeanNative/Driver/Par.lean`, `LeanNative/Driver/ParStack.lean` |
| [mc-gate](#mc-gate) | A function whose equation the kernel does not accept or whose compiled code is another | the build stops | `acceptEquation`, `codeRefusalUnsafe` in `LeanNative/Driver/ReplaceGate.lean`, `verification/machine-code/x86-64/entry/Entry/Code.lean` |
| [mc-compile](#mc-compile) | A kernel term for which the search finds no code | the build stops | `compile` in `verification/machine-code/x86-64/lower/X86Lower/Search.lean` |
| [mc-entry](#mc-entry) | A plan for which there is no entry, or whose bytes the checker does not accept | the build stops | `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean` |
| [mc-link](#mc-link) | A linked file in which the entry or a call of it is not where it should be | the build stops | `check` in `verification/machine-code/image/Image/Check.lean` |
| [mc-call](#mc-call) | A program in which the check of the plan or of `cpu_feature_word` fails, for example a caller that is not allowed. `x86-entry check` gives the reason and exit code 1; no build runs it | the build stops | `check`, `checked` in `verification/machine-code/x86-64/entry/Main.lean`, `verification/machine-code/x86-64/entry/Entry/Files.lean` |

No refusal of a program was found at [stock](#stock), [shims](#shims), [stock-object](#stock-object), [run](#run), [mc-load](#mc-load), [mc-word](#mc-word), [mc-wrapper](#mc-wrapper), [mc-cpu](#mc-cpu). This says only that reading the code there found no test that turns a program away. A step can still stop the build, because a tool fails or a file is missing: clang, the linker, `lean_native_rt.c`. What does not fit the assumption of the edge is not reported as such.

## Who gives a premise

- **runtime law**: a statement about the runtime or other outside code; nothing proves it of the linked code.
- **checked at run time**: the compiled program tests it.
- **checked per program**: the compiler tests it for each program and refuses when it fails.
- **nobody**: nothing in the production route tests or proves it.
- **step**: the production step itself returned this result; without it there is nothing to prove.
- **run**: only says which function, arguments and evaluation the statement is about.

## Routes

| Route | How to get it | CI | Edges in order |
|---|---|---|---|
| `hybrid`: hybrid, with ThinLTO | `build-exe X.lean --backend=hybrid`, where `canFatLto` holds (the clang of the toolchain, not macOS, the probe `fatLtoLinks` links) and no kernel is replaced. `--backend=hybrid` must be written: without it the command uses `lnir` | yes | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [lto](#lto), [link](#link), [run](#run) |
| `hybrid-off`: hybrid, without LTO | `--backend=hybrid --lto=off`; also the default where `canFatLto` fails; `--lto=thin` is still obeyed there, see the edge [lto](#lto) | yes; with a comparison of the linked bytes of four functions with theorems (one program) | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `olean`: hybrid from a compiled module | `--from-olean M`, or `LEAN_NATIVE_USE_PREBUILT_OLEAN=1` with a fresh `.olean`; without LTO unless asked | yes | [olean](#olean), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `kernel`: hybrid with a replaced loop kernel | the hybrid route when `KernelRoute.attempt` finds a theorem that the gate accepts; without LTO unless `--lto` is given; not with `--enable-dataflow` or `--no-kernel` | `KernelRouteTests` when the test library is built | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [offer](#offer), [handover](#handover), [install](#install), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `threads`: hybrid with a threaded loop | `--backend=hybrid --enable-dataflow --dataflow-workers=W`, W from 2 to 16, x86-64 Linux with glibc; any refusal builds one of the other routes | the checks on modules; no threaded program is built and run there | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [dataflow](#dataflow), [opt](#opt), [cone](#cone), [par-plan](#par-plan), [par-install](#par-install), [lower](#lower), [heap](#heap), [par-lower](#par-lower), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [par-link](#par-link), [run](#run) |
| `dataflow`: hybrid with loops rewritten for vectorizing | `--backend=hybrid --enable-dataflow` | yes | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [dataflow](#dataflow), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `emit-llvm`: only the LLVM text | `emit-llvm X.lean`; ends at the edge `print`. Without an input it prints a fixed sample | only the fixed sample | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print) |
| `lnir`: everything native, no stock C | `--backend=lnir`, and `build-exe` without `--backend`; refuses a program that does not lower whole | yes; the bytes of one function of one program are looked for in the linked file | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [whole](#whole), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [lnir-main](#lnir-main), [shims](#shims), [object](#object), [link](#link), [run](#run) |
| `machine-code`: machine code from Lean, by hand | no command of `lean-native` goes this way. The packages in `verification/machine-code/` have own commands: `x86-entry offer`, `accept`, `check`, `arm64-code object`, `check` and `image object`, `check`. A person must link the program | no build. CI checks the manifests of the CPU models (`manifest.py`), not the theorems | [mc-gate](#mc-gate), [mc-compile](#mc-compile), [mc-entry](#mc-entry), [mc-link](#mc-link), [mc-load](#mc-load), [mc-word](#mc-word), [mc-call](#mc-call), [mc-wrapper](#mc-wrapper), [mc-cpu](#mc-cpu) |

## Edges

| Edge | From → to | Class | Open premises of its general theorems |
|---|---|---|---|
| [front](#front) | Lean source file → elaborated environment | **trusted** | - |
| [olean](#olean) | compiled module (.olean) → environment and impure LCNF | **trusted** | - |
| [rewrite](#rewrite) | elaborated environment → environment of the source with proved definitions for some functions | **validated** | - |
| [lcnf](#lcnf) | declaration in the environment → impure LCNF body | **trusted** | - |
| [fold](#fold) | impure LCNF → impure LCNF with constants of known value replaced | **conditionally proved** | 1 runtime law |
| [ingest](#ingest) | impure LCNF → LNIR0 | **conditionally proved** | 18 runtime law; 17 nobody |
| [dataflow](#dataflow) | LNIR0 → LNIR0 with rewritten loops | **conditionally proved** | none; one assumption beside the theorems |
| [opt](#opt) | LNIR0 → optimized LNIR0 | **conditionally proved** | 16 runtime law; 10 nobody |
| [offer](#offer) | a theorem `f = k.denote` in the program → accepted kernel term k | **validated** | - |
| [handover](#handover) | module, stock C and proof in `build-exe` → the same in the process `kernel-install` | **trusted** | - |
| [install](#install) | optimized LNIR0 → LNIR0 with the body of f replaced by `lower f k` | **conditionally proved** | 1 runtime law; 3 checked per program; 2 nobody |
| [cone](#cone) | optimized LNIR0 → the declarations that become native | **conditionally proved** | 1 checked per program; 1 nobody |
| [whole](#whole) | optimized LNIR0 → the same module without outside signatures | **tested** | - |
| [par-plan](#par-plan) | LNIR0 function and its Lean source → plan of a loop (sum or fold) | **conditionally proved** | 1 runtime law |
| [par-install](#par-install) | closed LNIR0 with the marked loop → LNIR0 with a parallel start and its workers | **conditionally proved** | 4 runtime law; 6 nobody |
| [lower](#lower) | selected LNIR0 → LLVM syntax tree | **conditionally proved** | 11 runtime law; 11 nobody |
| [heap](#heap) | heap of LNIR0 (objects) → bytes in memory and calls of the runtime | **conditionally proved** | 21 runtime law; 17 nobody |
| [par-lower](#par-lower) | LNIR0 with the threaded loop → LLVM syntax tree with calls of pthreads | **conditionally proved** | 3 runtime law; 1 checked per program; 3 nobody |
| [attrs](#attrs) | LLVM syntax tree → the same with extension attributes | **conditionally proved** | 1 nobody |
| [print](#print) | LLVM syntax tree → LLVM text | **proved** | - |
| [stock](#stock) | environment and list of native declarations → stock C without the native functions | **trusted** | - |
| [lnir-main](#lnir-main) | nothing → driver_main.c | **trusted** | - |
| [shims](#shims) | runtime/lean_native_rt.c and lean.h → runtime bitcode | **trusted** | - |
| [object](#object) | LLVM text and runtime bitcode → lnir.o | **trusted** | - |
| [stock-object](#stock-object) | stock C → stock.o | **trusted** | - |
| [lto](#lto) | lnir.o and stock.o, each with machine code and bitcode → one optimized program | **trusted** | - |
| [link](#link) | objects and Lean's runtime → executable file | **trusted** | - |
| [par-link](#par-link) | executable file with a threaded loop → the same file, accepted | **validated** | - |
| [run](#run) | executable file → result, output, end | **trusted** | - |
| [mc-gate](#mc-gate) | elaborated environment and a theorem `f = spec` → plan for `f` | **validated** | - |
| [mc-compile](#mc-compile) | kernel term `K` of the plan → machine code of the kernel | **conditionally proved** | 3 nobody |
| [mc-entry](#mc-entry) | kernels for several processors → one entry: guard, choice of the kernel, return | **conditionally proved** | 1 checked per program; 2 nobody |
| [mc-link](#mc-link) | bytes of the entry and the other objects → linked file with these bytes; each branch that the check reports from the given objects reaches them | **validated** | 1 runtime law; 1 checked per program |
| [mc-load](#mc-load) | linked file → memory of the process | **trusted** | - |
| [mc-word](#mc-word) | instructions `cpuid` and `xgetbv` → the word that says which features the processor has | **conditionally proved** | 1 runtime law; 1 nobody |
| [mc-call](#mc-call) | a call of the entry in the linked file → the result of the Lean function in registers and memory | **conditionally proved** | 2 runtime law; 2 checked per program; 8 nobody |
| [mc-wrapper](#mc-wrapper) | LNIR0 wrapper around the entry → the array that the Lean function gives | **conditionally proved** | 1 runtime law; 4 nobody |
| [mc-cpu](#mc-cpu) | step of the CPU model → step of the processor | **trusted** | - |

Below, a path of a theorem without a folder of the repository at its front starts at `LeanNative/Proofs/`. Each theorem has the names of its open premises, also as a difference to another one of the edge; `map.json` has their text. Tests run in CI unless the page says otherwise. `AxiomAudit` covers the main package only: a theorem in a file of `verification/` is not in it, and `--check-premises --package` looks at its axioms.

### front

Lean source file → elaborated environment. **trusted**. Routes: `hybrid`, `hybrid-off`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `withElaboratedFile` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`: runs Lean's frontend by `elaborateFile`; the threaded route calls it from `buildParallel`

Assumed: Lean's parser, macros, elaborator and the elaborators and initializers of the imports give the declarations that the reader of the source file means.

Theorems:
- instance, `Continuity/ExprToLCNFContinuity.lean`: `rotl64Sip_kernel_expr_correct`, `sipRoundV0_kernel_expr_correct`, `sipRoundV1_kernel_expr_correct`, `rotl32Chacha_kernel_expr_correct`, `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end`. No open premise.
- refutation, `Continuity/ExprToLCNFContinuity.lean`: `expr_swapped_bvar_mutant_refuted`, `expr_wrong_const_mutant_refuted`, `expr_overapplied_hadd_refuted`, `expr_wrong_instance_hadd_refuted`, `expr_bare_prop_eq_refuted`, `expr_mismatched_binder_type_refuted`, `expr_dec_eq_bool_on_u64_refuted`, `expr_overapplied_beq_refuted`, `expr_wrong_instance_beq_refuted`, `expr_wrong_instance_ofnat_refuted`. No open premise.

Tests: `LeanNative/Tests/ExprLCNFSpecLock.lean` one source file, compared with its kernel terms and its LNIR0.

### olean

compiled module (.olean) → environment and impure LCNF. **trusted**. Routes: `olean`.

Done by:
- `ingestFromOleanRaw` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `withImportedOlean` in `LeanNative/Driver/BuildExe.lean`, called from `ingestFromOleanRaw`
- `importCompiled` in `LeanNative/IR/LCNFIngest.lean`, called from `withImportedOlean`: imports the program's module alone; for a `module`, without what its libraries hide
- `hydrateImpureFromMono` in `LeanNative/Driver/BuildExe.lean`, called from `withImportedOlean`: runs the last LCNF passes again on the stored mono phase
- `rewriteSelfInitInEmitC` in `LeanNative/Driver/BuildExe.lean`, called from `ingestFromOleanRaw`: edits the stock C text

Assumed: The `.olean` file was made from the source that the user means (only its time and its header are looked at), and the LCNF passes that are run again on its mono phase give what the compiler would have given.

Tests: `LeanNative/Tests/ToolchainExportHybridTests.lean`; `LeanNative/Tests/IngestCliGateTests.lean`.

### rewrite

elaborated environment → environment of the source with proved definitions for some functions. **validated**. Routes: `hybrid`, `hybrid-off`, `kernel`, `dataflow`.

Done by:
- `elaborate` in `LeanNative/Driver/SourceRewrite.lean`, called from `withElaboratedFile`: in place of `BuildExe.elaborateFile`, only for `--backend=hybrid` without `--no-rewrites`, and only for a source that `wanted` takes
- `afterCommand` in `LeanNative/Driver/SourceRewrite.lean`, called from `elaborate`: looks at the functions after each command with a loop; the environment stays as it was where a rewrite fails
- `define?` in `LeanNative/Driver/SourceRewrite.lean`, called from `attempt`
- `rewrite` in `LeanNative/Driver/FoldFusion.lean`, called from `define?`: proposes, and names what it moves; not trusted for the equation, trusted to name all of it
- `rewrite` in `LeanNative/Driver/BucketTable.lean`, called from `define?`: the same for one pass over a table instead of one pass per bucket; the kernel also checks the theorems of `BucketLaws` in the environment of the program
- `rewrite` in `LeanNative/Driver/TreeWalk.lean`, called from `define?`: the same for one walk over a tree instead of one per round; the kernel also checks the theorems of `WalkLaws` in the environment of the program

Checked by:
- `wanted` in `LeanNative/Driver/SourceRewrite.lean`, for the source, before it is elaborated. Checker proved: no. Leaves every source to stock Lean that can give a function other code than its definition
- `checked` in `LeanNative/Driver/SourceRewrite.lean`, for each rewrite. Checker proved: no. Lean's kernel checks `f = f._fused` at once, whatever options the source sets, and `define?` allows the three standard axioms only
- `reach?` in `LeanNative/Driver/Silent.lean`, for each function that is moved. Checker proved: no. All code that it can run is known to be silent and to end
- `isData` in `LeanNative/Driver/Silent.lean`, for each element and variable of a function that is moved. Checker proved: no. Refuses values that may hold code of the caller
- `sameArguments` in `LeanNative/Driver/Silent.lean`, for each new definition. Checker proved: no. The compiled code of both functions uses the same parameters; `sameToCallers` compares which ones they borrow and what they can return
- `moreWork?` in `LeanNative/Driver/Silent.lean`, for each new definition. Checker proved: no. Counts the calls in the compiled code of both functions; it does not know how often a loop runs

Not covered:
- That Lean's compiler uses the theorem as it is stated belongs to the edge `lcnf`, as for the `csimp` theorems of the core library.
- The time and the memory of the new definition.

Tests: `LeanNative/Tests/FoldFusionTests.lean` what is joined, what is left alone, and a wrong join that the kernel refuses; `LeanNative/Tests/BucketTableTests.lean` which pairs of loops become a table, which must stay, and equal results of both; `LeanNative/Tests/TreeWalkTests.lean` which rounds over a tree become one walk, which must stay, and equal results of both; `LeanNative/Tests/SourceRewriteTests.lean` installation, and each reason to refuse.

### lcnf

declaration in the environment → impure LCNF body. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `ingestValidatedModule` in `LeanNative/IR/IngestValidate.lean`, called from `ingestValidatedForMode`
- `refuseTakenName` in `LeanNative/IR/IngestValidate.lean`, called from `ingestValidatedModule`: stops the build on a constant outside the toolchain that the compiler can take for another. First, a `f._unsafe_rec` (`isForgedRec`) that is not `partial`-marked, or not beside an `f` of the same module and type that is neither `unsafe` nor `partial`-marked, or whose type is no proposition and which is not the source that Lean keeps of `f`, up to proofs; if Lean keeps none, `f` must be `opaque` and the body name no other `partial`-marked definition than an `_unsafe_rec`. Second, a name that the compiler gives to a part of an existing constant or knows from another module (`UserCode.rivals`), if both are of one package or some file outside the toolchain can mean both by it (`UserCode.clash`): what another package hides from a file counts there only if code that the file can see names it. A proof passes the second test and has no parts, unless it is `extern` or `export`. It stops also if a library cannot be read. It goes by names and by the record that Lean keeps of a source, and does not establish what Lean generated
- `ingestLocalImpureModule` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestValidatedModule`: reads what Lean's compiler stored in `impureExt`
- `policyDecls` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestLocalImpureModule`: marks what ingestion refuses: each definition from which an `unsafe` one can be reached, also when Lean marks it safe; if there is one, each part that the compiler made, unless accepted code calls it and its owner is not refused (a part that accepted code calls is still refused when its owner is) or it is the direct `_boxed` wrapper of an accepted function (accepted also when nothing calls it); every definition, if no one environment shows all code of the libraries or `isForgedRec` holds of a constant `f._unsafe_rec`; `refuseTakenName` has stopped the build before in the second case, and if a library cannot be read
- `whileCopies` in `LeanNative/Driver/BuildExe.lean`, called from `acceptedCopies`: decides which copies of the toolchain's `while` loop are read although Lean marks them `unsafe`: a second compile of the definition that reaches the copy must give the same code, and must have made a copy or a part of that loop where the first one has it

Assumed: The impure LCNF body that Lean's compiler stores for a declaration computes what the kernel term of the declaration says. This contains all `csimp`, `implemented_by` and `extern` attributes in reach, `unsafe` and `partial` code, and every LCNF pass.

Tests: `LeanNative/Tests/ContinuitySliceTests.lean` fixes the LCNF of one program.

### fold

impure LCNF → impure LCNF with constants of known value replaced. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `localImpureDecls` in `LeanNative/IR/ConstFold.lean`, called from `policyDecls`

Theorems:
- general, `Ingest/ConstFoldSound.lean`: `fold_sound`. Open premises: [constant-body](#law-constant-body).

Not covered:
- The theorem is inside the LCNF semantics (`LCNFEvalOn`, with any condition on the objects that are written). There a constant has the value of its LCNF body. The rest of the program reads the constant that stock C computes when the module starts; that both are equal is assumed.

Tests: `LeanNative/Tests/ConstFoldTests.lean`.

### ingest

impure LCNF → LNIR0. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `lowerImpureDecl` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestLocalImpureModule`
- `ingestValidatedModule` in `LeanNative/IR/IngestValidate.lean`, called from `ingestValidatedForMode`: drops declarations to stock C: collisions of names, callers of inline C, rejected ones
- `ingestValidatedForMode` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`

Checked by:
- `validatedByAny` in `LeanNative/IR/IngestValidate.lean`, for each declaration of each program. Checker proved: for uniqueness only: `ingest_validated_unique_core` says that it accepts at most one LNIR0 declaration for an LCNF body. It does not say that this one has the same meaning

Theorems:
- general, `Ingest/IngestPart.lean`: `ingest_sound_closed`. The older form, a special case: no function has a world parameter. Open premises: [part-closed](#law-part-closed), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [inputs-conform](#law-inputs-conform).
- general, `Ingest/IngestPart.lean`: `ingest_sound_part`. The older form of `ingest_sound_part_world`, a special case. Open premises: [part-checked](#law-part-checked), [part-outside](#law-part-outside), apply-results, apply-agree, shim-agree, inputs-conform.
- general, `Continuity/IngestPartEmit.lean`: `lcnf_part_emit_llvm_sim_fn`. The older form of `lcnf_part_emit_llvm_sim_fn_world`, a special case. Open premises: those of `ingest_sound_closed`, and [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `Ingest/IngestSoundFinal.lean`: `ingest_sound_final`. The older form: its conditions are about the whole file. Open premises: those of `ingest_sound_closed`, and [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), without part-closed.
- general, `Ingest/ConstFoldSound.lean`: `ingest_sound_folded`. The same with the constant folding in front. Open premises: those of `ingest_sound_final`, and [constant-body](#law-constant-body).
- general, `Continuity/IngestEmitContinuity.lean`: `lcnf_pipeline_emit_llvm_sim_fn`. From LCNF to the emitted LLVM text; scalar functions. Open premises: those of `lcnf_part_emit_llvm_sim_fn`, and prog-in-fragment, prog-sim-frag, driver-list, mangle-inj, without part-closed.
- general, `Continuity/IngestEmitContinuity.lean`: `lcnf_pipeline_emit_llvm_sim_fn_from`. The same with the weaker laws. Its conditions are about the whole file too, so it applies to none of the 24 programs. Open premises: those of `ingest_sound_final`, and [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), calls-in, ext-norm, [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-emit-ok](#law-opt-emit-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), args-ll, args-norm.
- general, `Continuity/UnpackEmit.lean`: `lcnf_build_emit_llvm_sim_fn_from`. The same for what a build runs, with `unpackLoops` between ingestion and `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: those of `lcnf_pipeline_emit_llvm_sim_fn_from`, and [unpack-lawful](#law-unpack-lawful).
- instance, `Ingest/IngestPartWitness.lean`: `part_sound_callInc`. A file that the older theorem refuses, and a function in it to which the new one applies. No open premise.
- refutation, `Ingest/IngestPartWitness.lean`: `whole_rejected`, `open_part_rejected`, `tabled_callee_rejected`, `wrong_module_rejected`. No open premise.
- support, `Ingest/IngestPart.lean`: `loweredIn_ingest`. Open premises: part-checked.
- support, `Ingest/IngestCert.lean`: `ingest_validated_unique`. Open premises: [validated](#law-validated).
- support, `Ingest/IngestCert.lean`: `ingest_validated_unique_core`. Open premises: validated.
- support, `LeanNative/IR/IngestValidate.lean`: `validatedByAny_eq`. No open premise.
- support, `Ingest/IngestCert.lean`: `validateDecl_eq_core`. No open premise.
- support, `Ingest/IngestCert.lean`: `validateDecl_unique`. Open premises: validated. Not in AxiomAudit: a step of `ingest_validated_unique`, which is listed.
- general, `Ingest/IngestPart.lean`: `ingest_sound_closed_world`. The strongest form. The meaning is kept, for one function and what it reaches, also when functions have a world parameter (`IO`): ingestion drops it, and the theorem drops its argument. Nothing is asked of the rest of the file. Open premises: those of `ingest_sound_closed`.
- general, `Ingest/IngestPart.lean`: `ingest_sound_part_world`. The same when the function calls others that are outside the fragment: they become a premise. Open premises: those of `ingest_sound_part`.
- general, `Continuity/IngestPartEmit.lean`: `lcnf_part_emit_llvm_sim_fn_world`. From LCNF to the emitted LLVM text, for scalar functions, which can have a world parameter. The conditions of ingestion are asked only of the selected part, those of optimization and emission of the whole module. Open premises: those of `lcnf_part_emit_llvm_sim_fn`.
- instance, `Ingest/IngestPartWorldWitness.lean`: `part_sound_outer`. A function with a world parameter, called with `◾` for it: the older check refuses this file, the new one accepts it. No open premise.
- instance, `Ingest/IngestPartWorldWitness.lean`: `part_sound_entry`. The called function of the same file, whose world parameter ingestion drops. No open premise.
- refutation, `Ingest/IngestPartWorldWitness.lean`: `old_check_rejects`, `untabled_call_rejected`, `untabled_part_rejected`, `wrong_class_rejected`, `polymorphic_world_rejected`. No open premise.
- refutation, `Ingest/IngestPartWorldWitness.lean`: `unmarked_copy_rejected`. The called function is marked `unsafe`. If the callee table does not name it as an accepted copy of the `while` loop, the check refuses. No open premise.
- refutation, `Ingest/IngestPartWorldWitness.lean`: `spin_no_run`. An accepted copy that calls itself without end is in the fragment, but has no evaluation: the theorem says nothing about it. No open premise.
- instance, `Ingest/IngestApplyWitness.lean`: `call_runs`. One run of a function that calls a closure with two arguments. What the closure does is fixed by the witness, and both laws are proved for it: it returns the first argument. It is not the code of a real closure. No open premise.
- refutation, `Ingest/IngestApplyWitness.lean`: `seventeen_rejected`, `word_arg_rejected`, `word_closure_rejected`, `world_arg_rejected`, `word_result_rejected`, `apply_symbol_rejected`, `word_oracle_not_conform`, `silent_oracle_not_agree`. No open premise.
- refutation, `Ingest/StoreWitness.lean`: `arrayC_not_shimAgree`. The laws of the setters without a condition on the object do not hold for an outside semantics that stores into an array as C does: into the header. The same outside semantics keeps the laws for constructors, which the theorems above ask for (`arrayC_shimAgree`). No open premise.
- refutation, `Ingest/StoreWitness.lean`: `array_store_stuck`. A store into an array has no run under the condition, so the theorems say nothing about it. No open premise.
- instance, `Ingest/StoreWitness.lean`: `ctor_store_runs`. A store into a constructor has one. No open premise.

Not covered:
- A function whose own body, or whose reached part, does not pass the checks of the theorem ([Functions](#functions) has their number; no build says which they are).
- From LCNF to the text in a module that prints, with one theorem. `lcnf_part_emit_llvm_sim_fn_world` asks the conditions of ingestion only of the selected part, but uses the old laws of the runtime. `lcnf_pipeline_emit_llvm_sim_fn_from` uses the weaker laws, but asks the conditions of ingestion of the whole file. No theorem has both. In both, optimization and emission have premises about the whole module.
- Code that ingestion refuses because Lean marks it `unsafe` (`refusedUnsafe`): it stays on stock C. The copies of eight loops of the toolchain (`while`, and loops over `Array` and `ByteArray`) that `BuildExe.whileCopies` accepts are covered like any other function. That such a copy means the same as the safe loop in the program is not proved (it rests on the toolchain's `@[implemented_by]` and compiler, see `TRUSTED.md`); `whileCopies` checks where it comes from. For a loop that does not end the source has no evaluation, so no theorem says anything about it (`spin_no_run`).
- The validator shares its tables with the ingestion: types, scalar primitives, names, padding, setters, signatures of callees and shims. A wrong row passes both.
- A scalar field that is read before it is written. C does not promise that the scalar bytes of a new constructor cell are 0, but both models start them at 0: ingestion writes zeros when it allocates, and the source model assumes them. No theorem says that a program never does this.
- A function that reaches one that the driver gave to stock C. Only `ingest_sound_part_world` allows that, with the premise that the C code of the callee does what its LCNF body says.
- A module that the stage `unpackLoops` changes: only `lcnf_build_emit_llvm_sim_fn_from` goes through that stage. The other theorems from LCNF to the text put `optimizeModule` directly behind ingestion, which a build does only where the stage changes nothing.
- A run that stores a field, a scalar or a tag into an object that is not a constructor (tag 244 or above). C does not define the setters there. It is not proved that Lean's compiler emits these stores for constructors only. The forms of the theorems with `_any` are without this condition, but their premise `ShimAgree` does not hold for C.

Tests: `LeanNative/Tests/IngestCliGateTests.lean`; `LeanNative/Tests/IngestEmitSpecLock.lean` two programs, all premises about the program shown; `LeanNative/Tests/ForeignPrimitiveTests.lean`; `LeanNative/Tests/ExportSymbolCollisionTests.lean`; `LeanNative/Tests/WhileLoopTests.lean` which copies of the `while` loop are accepted, and why others are refused; for functions that are not what their name says in `WhileLoopNameTests.lean` and, for changed toolchains, in `WhileLoopToolchainTests.lean`; `LeanNative/Tests/WhileLoopRunTests.lean` programs with `while` loops against stock Lean; loops that do not end are in `WhileLoopEndlessTests.lean`; `LeanNative/Tests/UnsafeCodeTests.lean` which declarations are refused because an `unsafe` definition can be reached from them, beside accepted ones; three such programs against stock Lean.

### dataflow

LNIR0 → LNIR0 with rewritten loops. **conditionally proved**. Routes: `threads`, `dataflow`.

Done by:
- `stockCandidates` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `wireCheckedDataflowModule` in `LeanNative/Driver/BuildExe.lean`, called from `classifyFromIngested`
- `tryCheckedDataflow` in `LeanNative/Driver/BuildExe.lean`, called from `wireCheckedDataflowModule`

Assumed: The old body, made by Lean's compiler, computes the kernel term of the source. The theorems compare the new body with that term, not with the old body.

Theorems:
- general, `Dataflow/WireSoundness.lean`: `wireCheckedDataflowModule_decl_sound`, `dataflowCandidates_lookup_sound`. No open premise.
- general, `Dataflow/CheckedSoundness.lean`: `tryCheckedDataflow_sound`. No open premise.

Not covered:
- The new body is proved equal to the kernel term of the source, in the empty program and the empty heap.
- Which candidates are left out so that stock C and native code agree (`reachedCalls`, `exactEq`) is by reading.

Tests: `LeanNative/Tests/DataflowLowerTests.lean` (not in CI); `LeanNative/Tests/DataflowRecurrenceTests.lean` (not in CI).

### opt

LNIR0 → optimized LNIR0. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `unpackLoops` in `LeanNative/Transform/Pipeline.lean`, called from `classifyFromIngested`: keeps the fields of an object in variables until a path needs the object, also over loops and join points; runs first, and leaves no record of a decision
- `optimizeWith` in `LeanNative/Transform/Decision/Pipeline.lean`, called from `classifyFromIngested`: the same function, with or without records of what each pass did
- `optimizeModuleCore` in `LeanNative/Transform/Pipeline.lean`, called from `optimizeWith`: sixteen stages

Checked by:
- `runModule` in `LeanNative/Transform/InlineGuard.lean`, for each module, in the compiler: no name twice, no reuse of a cell after inlining, no copy left after the second stage; if not, the module stays as it was. Checker proved: yes, `guardForward_modRefines`
- `runModule` in `LeanNative/Transform/UnpackLoops.lean`, for each module, in the compiler: `build` accepts the plan of the search, `ObjTypes.typed` accepts the module before and after, and `stackKept` finds no worker on a cycle through another function and no inlining that would be lost; if not, the module stays as it was. `UnpackPlan.settle` makes the plan and drops a loop that may need more stack after the later stages. Checker proved: yes, `runModule_refines`, for every plan; no theorem speaks of the stack

Theorems:
- general, `Passes/UnpackWitness.lean`: `optimizeAll_refinesUp`. The whole build step: `unpackLoops` and then `optimizeModuleCore`. The premises are those of `optimizeModule_refinesUp` and `unpack-lawful`. Open premises: [ext-rename](#law-ext-rename), [ext-dead](#law-ext-dead), [unpack-lawful](#law-unpack-lawful), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start), [obs-up](#law-obs-up).
- general, `Passes/UnpackWitness.lean`: `optimizeAll_refinesUpFrom`. The same with the weaker laws `ext-rename-from` and `ext-dead-from`. Open premises: those of `optimizeAll_refinesUp`, and [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [adm-start-from](#law-adm-start-from), without ext-rename, ext-dead, adm-start.
- general, `Passes/UnpackLoopsPass.lean`: `runModule_refines`. The new stage alone, for every plan and module, under the contracts `obj-setter`, `obj-delete`, `nat-word` and `range-shim` of the functions of the runtime that the new code calls or whose work it does itself. It does not assume that a call of an outside function leaves unused cells alone: before each such call that stays, the new code has built the objects again. Open premises: [obj-setter](#law-obj-setter), [obj-delete](#law-obj-delete), [nat-word](#law-nat-word), range-shim, unpack-lawful, ext-rename, calls-in, obj-ext, adm-start, [obs-closed](#law-obs-closed).
- general, `Passes/PipelineUp.lean`: `optimizeModule_refinesUp`. For every module, also where `range-spec` rewrites a loop. No premise about inlining. Open premises: those of `optimizeAll_refinesUp`, without unpack-lawful.
- general, `Passes/PipelineUp.lean`: `optimizeModule_refinesUpFrom`. The same with the weaker laws `ext-rename-from` and `ext-dead-from`, which a function that returns an object of the runtime, such as `get_stdout`, can meet; that its C code does is assumed. Open premises: those of `optimizeAll_refinesUpFrom`, without unpack-lawful.
- general, `Passes/InlComp.lean`: `optimizeModule_modRefinesOn_own`. For modules that pass the ownership check and in which `range-spec` changes nothing. Open premises: ext-rename, calls-in, ext-norm, [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-own-ok](#law-pipe-own-ok), [adm](#law-adm), obs-closed.
- general, `Passes/InlComp.lean`: `optimizeModule_modRefinesOn_own_ranges`. For modules that pass the ownership check, also where `range-spec` changes something. Instead of that check it assumes the laws of the runtime functions that `range-spec` puts in. Open premises: those of `optimizeModule_modRefinesOn_own`, and range-shim, obj-ext, [pipe-own-front-ok](#law-pipe-own-front-ok), [adm-ranges](#law-adm-ranges), without pipe-own-ok, adm.
- general, `Passes/UnpackOwn.lean`: `optimizeAll_modRefinesOn_own`. The ownership theorem for the whole build step, with `unpackLoops` in front. The check is about the module that this stage returns. It adds the premises `unpack-lawful` and `obj-ext`, and at entry the parameters declared `.obj` have to hold objects. Open premises: those of `optimizeModule_modRefinesOn_own`, and unpack-lawful, obj-ext, [adm-objects](#law-adm-objects), without adm.
- general, `Passes/UnpackOwn.lean`: `optimizeAll_modRefinesOn_own_ranges`. The same for the theorem with the laws of the runtime functions that the two loop passes put in. Open premises: those of `optimizeModule_modRefinesOn_own_ranges`, and unpack-lawful.
- support, `Passes/OwnTable.lean`: `extOwnSig_tableSig`. The premise `ExtOwnSig` follows from the law of each row of a table. A function without a row is claimed nothing about. Open premises: [row-law](#law-row-law), adm.
- support, `Passes/OwnTable.lean`: `rowLaw_of_tableSig`. The other direction: the premise says nothing less than the rows. Open premises: [table-unique](#law-table-unique), ext-own-sig, adm.
- instance, `Passes/OwnTable.lean`: `extOwnSig_empty`. The empty table claims nothing. Open premises: adm.
- instance, `Passes/OwnTable.lean`: `rowLaw_const`. A model of the runtime that obeys every row. It says nothing about the real one. Open premises: adm.
- refutation, `Passes/OwnTable.lean`: `giveBorrowed_not_rowLaw`. A function that returns its borrowed argument without a reference breaks the row that marks the argument as borrowed. So `array_get_borrowed` and its like have no row. The theorem speaks of this one row only. No open premise.
- support, `LeanNative/Transform/Pipeline.lean`: `optimizeModuleCore_eq`. `optimizeModuleCore` is the proved function without its statistics. No open premise.
- support, `Passes/InlineForward.lean`: `guard_eq`. The first stage is `InlineCases` where the check succeeds, and does nothing elsewhere. No open premise.
- support, `Passes/InlineForward.lean`: `guardForward_modRefines`. So the first two stages together refine every module. Open premises: ext-norm, [adm-pass](#law-adm-pass), obs-closed.
- support, `Passes/PipelineRefines.lean`: `optimizeModule_refines`. Older form; its user must show that the first stage is right and that no reused cell is shared. Open premises: those of `optimizeModule_refinesUp`, and [inline-premise](#law-inline-premise), [local-unique](#law-local-unique), obs-closed, without ext-dead, obs-up.
- instance, `Passes/PipelineUp.lean`: `projModule_run`. The theorem used on one run; all premises hold together, for a model of the runtime. No open premise.
- instance, `Passes/PipelineHeld.lean`: `printModule_run`. `optimizeModule_refinesUpFrom` used on one run of a module that calls `get_stdout`, for a model of the runtime. No open premise.
- instance, `Passes/PipelineInline.lean`: `typeModule_run`. The same for a module that the check of the first stage refuses. No open premise.
- refutation, `Passes/PipelineInline.lean`: `typeModule_unguarded`. Without the check the pipeline is wrong for this module. No open premise.
- refutation, `Passes/PipelineHeld.lean`: `printModule_old_premises`. For this module no set `A` meets the premises of `optimizeModule_refinesUp`: the old laws are false for a function that returns an object of the runtime. No open premise.
- support, `LeanNative/Transform/Decision/Pipeline.lean`: `optimizeWith_fst`. The program is the same whether the driver records decisions or not. No open premise.
- instance, `Passes/UnpackWitness.lean`: `loop_build`. All premises of `optimizeAll_refinesUp` hold together, for one module with a loop and a model of the runtime. Open premises: adm-start, obs-up.
- instance, `Passes/UnpackWitness.lean`: `loop_firing`. For the same module and a plan written by hand: the premises of `runModule_refines` hold, and no allocation is left in the two functions or the new worker. Open premises: adm-start, obs-closed.
- instance, `Passes/UnpackWitness.lean`: `bad_plans_refused`. Three plans that the check refuses: a worker with the name of a function, two workers with one name, and a module that defines the setter itself. No open premise.
- instance, `Passes/UnpackSinkWitness.lean`: `sink_firing`. The same for a function without a loop. A fresh object passes a join point and an addition of two `Nat`s. After a test for small operands it is built only in the branch that returns it; where the operands or the sum are not small it is built before the call. Open premises: adm-start, obs-closed.
- refutation, `Passes/UnpackSinkWitness.lean`: `untested_not_refines`. The addition in registers without the test for small operands does not refine the call. No open premise.
- instance, `Passes/UnpackOwn.lean`: `loop_own`. All premises of `optimizeAll_modRefinesOn_own` hold together, for the module of `loop_build`. Open premises: adm-objects, obs-closed.
- instance, `Continuity/UnpackEmit.lean`: `unpackLoops_sipRound`. The stage leaves the module of `SipRound` as it is, so the theorems about its optimized module are about what a build runs. No open premise.
- support, `Passes/CopyForwardProofs.lean`: `copyForward_passSound`. Open premises: obs-closed.
- support, `Passes/FoldScalarInitProofs.lean`: `foldScalarInit_passSound`. Open premises: setter, obs-closed.
- support, `Passes/ScalarJoinArgsProofs.lean`: `factor_passSound`. Open premises: setter, obs-closed.
- support, `Passes/UnboxPass.lean`: `unbox_passSoundFrom`. Open premises: ext-rename-from, ext-norm, adm-pass, obs-closed.
- support, `Passes/UnboxScalarArrayProofs.lean`: `unboxScalarArray_contractFrom`. Open premises: ext-rename-from, array-shim, adm-pass, obs-closed.
- support, `Passes/BitpackArrayProofs.lean`: `bitpackArray_contractFrom`. Open premises: those of `unboxScalarArray_contractFrom`.
- support, `Passes/PassContract.lean`: `perceus_upFrom_contract`. Open premises: ext-rename-from, ext-dead-from, adm-pass, obs-up.
- support, `Passes/RangeSpecProofs.lean`: `runModule_passSound`. Open premises: range-shim, obj-ext, adm-pass, obs-closed.
- support, `Passes/KWayLoopReassocProofs.lean`: `kwayLoopReassoc_passSound`. Open premises: obs-closed.
- support, `Passes/SimdLoopSpecializeProofs.lean`: `simdLoopSpecialize_passSound`. Open premises: obs-closed.
- support, `Passes/SelectConvertProofs.lean`: `selectConvert_passSound`. Open premises: ext-norm, adm-pass, obs-closed.
- support, `Passes/WordPeepholePass.lean`: `wordPeephole_passSound`. Open premises: ext-norm, adm-pass, obs-closed.
- support, `Passes/SignedDivBranchProofs.lean`: `signedDivBranch_passSound`. Open premises: obs-closed.

Not covered:
- No build evaluates `callsLawful` (which outside functions the module calls) or the ownership checks `pipeOwnOK` and `pipeOwnFrontOK`; `Measure.lean` does ([Functions](#functions)). For both theorems the laws on addresses stay a premise, and no list of functions meets it for the 24 programs, because each calls `get_stdout`.
- There is no form of the two ownership theorems with the weaker laws. `OwnHeldReject.perceus_own_needs_more` shows that `ExtRenameFrom` and the ownership check are not enough for the stage `PerceusReuse`.
- When the check of the first stage refuses a module, nothing is inlined in the whole module, and the user is not told.
- The theorems whose name begins with `optimizeModule` start behind `unpackLoops`; those with `optimizeAll` start at the module that ingestion made. The theorems about the printed text that use the ownership check (`pipeline_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`) have no form that starts there.
- `unpackLoops` gives no record of what it did, so the file that `--opt-facts` writes does not name it. The command `lean-native optimize` runs it too.
- No theorem speaks of the stack that the code needs after `unpackLoops`. The lowering promises constant stack for self calls in tail position only (`LLVMLower.markFn`). `stackKept` refuses workers that lead to each other. Code that stays after a self call of a worker is seen only by `UnpackPlan.settle` (`losesStack`), so not in a plan from elsewhere. `UnpackLoopsTests` looks at the emitted calls.
- The emission theorems that start before `unpackLoops` (`build_emit_llvm_sim_fn_from`, `build_emit_llvm_rt_from`) speak of `selected`, the choice of `--backend=hybrid`. They do not cover `--backend=lnir`, nor a build where `Par.unmark` changes the optimized module.
- The ownership table has no row for three of the four functions that `unpackLoops` puts in: `lean_native_rt_ctor_set`, which fills an object that is built again, and `is_scalar` and `box`, which the operations on small `Nat`s call. Only `uint64_of_nat` has one. So a function that reaches a call that `unpackLoops` put in fails the ownership check, also if it passed before the stage.

Tests: `LeanNative/Tests/CountdownNoUnrollTests.lean`; `LeanNative/Tests/WordPeepholeExtTests.lean`; `LeanNative/Tests/WaveNext3PerceusSpecLock.lean`; `LeanNative/Tests/UnpackLoopsTests.lean`; `LeanNative/Tests/RuntimeLawTests.lean`.

### offer

a theorem `f = k.denote` in the program → accepted kernel term k. **validated**. Routes: `kernel`.

Done by:
- `attempt` in `LeanNative/Driver/KernelRoute.lean`, called from `runMain`
- `find` in `LeanNative/Driver/KernelOffer.lean`, called from `attempt`
- `kernelOf?` in `LeanNative/Driver/KernelOffer.lean`, called from `find`
- `accept` in `LeanNative/Driver/ReplaceGate.lean`, called from `install`
- `programRefusal` in `LeanNative/Driver/ReplaceGate.lean`, called from `install`

Checked by:
- `accept` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, in the process `kernel-install`. Checker proved: no. It lets the Lean kernel check the theorem again and looks at its axioms; the code around the kernel is trusted
- `programRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement. Checker proved: no
- `callsOnly` in `LeanNative/Transform/Replace/Install.lean`, for each replacement. Checker proved: no

Not covered:
- The gate proves that the kernel term `k` equals the Lean function. That the LCNF body of the function computes the same is the edge `lcnf`: a caller that inlined the body before keeps the old code.

Tests: `LeanNative/Tests/KernelRouteTests.lean`; `verification/first-kernel/check.py`; `verification/gate-equation/check.py`.

### handover

module, stock C and proof in `build-exe` → the same in the process `kernel-install`. **trusted**. Routes: `kernel`.

Done by:
- `attempt` in `LeanNative/Driver/KernelRoute.lean`, called from `runMain`: writes a table and two .olean files
- `runKernelInstall` in `LeanNative/Driver/Main.lean`, called from `main`
- `install` in `LeanNative/Driver/KernelRoute.lean`, called from `runKernelInstall`: reads them

Assumed: `kernel-install` reads the program that `build-exe` wrote. The receipt says so itself: `program_authenticated: false`.

Tests: `LeanNative/Tests/KernelRouteTests.lean`.

### install

optimized LNIR0 → LNIR0 with the body of f replaced by `lower f k`. **conditionally proved**. Routes: `kernel`.

Done by:
- `install` in `LeanNative/Transform/Replace/Install.lean`, called from `install`: the call is `Replace.install`; when it refuses, `getD` keeps the module and `closedRefusal` must see it

Checked by:
- `closedRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, on the closed module. Checker proved: the part `callsWithWords` is used by `every_call_words`; the rest no
- `textRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, on the LLVM text. Checker proved: no

Theorems:
- general, `Replace/InstallProof.lean`: `install_ok`. Open premises: [calls-with-words](#law-calls-with-words).
- general, `Replace/InstallProof.lean`: `install_source`. Open premises: [gate-accept](#law-gate-accept), [k-wf](#law-k-wf), calls-with-words.
- general, `Replace/CallersProof.lean`: `every_call_words`. Open premises: k-wf, gate-accept, calls-with-words, [outside-ok](#law-outside-ok), [args-words](#law-args-words).
- general, `Replace/CallersProof.lean`: `installed_program`. Open premises: those of `every_call_words`, and [kernel-there](#law-kernel-there).
- support, `Replace/LowerProof.lean`: `lower_ok`. Open premises: k-wf, kernel-there, calls-with-words.

Not covered:
- Between installation and lowering `closeNativeCone` runs again. The theorems about the program are for any module in which `f` is `lower f k`; `closedRefusal` tests that.

Tests: `LeanNative/Tests/KernelRouteTests.lean`.

### cone

optimized LNIR0 → the declarations that become native. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`.

Done by:
- `classifyFromIngested` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `closeNativeCone` in `LeanNative/Driver/BuildExe.lean`, called from `classifyFromIngested`

Theorems:
- general, `Continuity/SelectionAndLookup.lean`: `retained_lookup`. Open premises: [names-nodup](#law-names-nodup).
- general, `Continuity/SelectionAndLookup.lean`: `reachable_refused`. No open premise.
- general, `Continuity/EmitContinuity.lean`: `closeNativeCone_eq_fastCone`. Open premises: [roundtrip-ok](#law-roundtrip-ok).
- support, `Continuity/SelectionAndLookup.lean`: `guarded_lookup`. Open premises: [reachable-guard](#law-reachable-guard).

Not covered:
- The theorems are about `selected`, a copy of the hybrid branch of `classifyFromIngested` without `--enable-dataflow` and without a replaced kernel. That the copy agrees is by reading.
- That stock C and native code may be mixed at each call is the assumption of the edge `stock`.

Tests: `LeanNative/Tests/ContinuitySliceTests.lean`.

### whole

optimized LNIR0 → the same module without outside signatures. **tested**. Routes: `lnir`.

Done by:
- `classifyFromIngested` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`: the branch `.lnir`: all or nothing

Tests: `LeanNative/Tests/BackendPlanPolicyTests.lean` (not in CI); `.github/workflows/ci.yml` `backend-plan --backend=lnir` on the sample.

### par-plan

LNIR0 function and its Lean source → plan of a loop (sum or fold). **conditionally proved**. Routes: `threads`.

Done by:
- `pickRecognised` in `LeanNative/Driver/Par.lean`, called from `buildParallel`
- `markPar` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`
- `markSum` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`
- `markFold` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`

Theorems:
- general, `Par/Recognise.lean`: `markPar_sound`. No open premise.
- general, `Par/Sum.lean`: `markSum_sound`. No open premise.
- general, `Par/MarkFold.lean`: `markFold_sound`. Open premises: [array-size](#law-array-size).
- support, `Par/Sum.lean`: `sum_module_source`. Joins the plan with the LLVM module; its premises count at `par-lower`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- support, `Par/MarkFold.lean`: `fold_module_source`. Joins the plan with the LLVM module; its premises count at `par-lower`. Open premises: those of `sum_module_source`, and [par-given](#law-par-given).

Not covered:
- The marked body computes the plan, in the model. That the old body, made by Lean's compiler, computes the same is the assumption of the edge `lcnf`.

Tests: `LeanNative/Tests/ParCheckTests.lean`.

### par-install

closed LNIR0 with the marked loop → LNIR0 with a parallel start and its workers. **conditionally proved**. Routes: `threads`.

Done by:
- `installPar` in `LeanNative/Transform/ParCheck.lean`, called from `buildParallel`
- `madeNamesFree` in `LeanNative/Transform/ParCheck.lean`, called from `buildParallel`

Theorems:
- general, `Par/ParCheck.lean`: `installPar_ok`. Open premises: [mem-rel](#law-mem-rel), [par-given](#law-par-given).
- general, `Par/Refine.lean`: `installPar_refines`. Open premises: [ordinary](#law-ordinary), [extern-det](#law-extern-det), [extern-serial](#law-extern-serial), [ext-rename](#law-ext-rename), [code-computes](#law-code-computes), [state-rel](#law-state-rel).
- general, `Par/Refine.lean`: `installPar_observes`. Open premises: those of `installPar_refines`, and [calls-in](#law-calls-in), [obs-closed](#law-obs-closed), without code-computes.

Not covered:
- `installPar_refines` and `installPar_observes` are for sums (`Plan.sum`). For folds there is only `installPar_ok`, about the installed functions, not about the whole module.

Tests: `LeanNative/Tests/ParCheckTests.lean`.

### lower

selected LNIR0 → LLVM syntax tree. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`, called from `emitModuleLLVMExtAttr?`
- `assembleModule` in `LeanNative/Backend/LLVMLower.lean`, called from `lowerModuleChecked`
- `emitModuleLLVMExtAttr?` in `LeanNative/Backend/ExtAttrs.lean`, called from `buildExecutableFromClassified`

Theorems:
- general, `Lowering/LowerJPDag.lean`: `lower_sim_callJ_closed`. Open premises: [lower-frag](#law-lower-frag), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `Lowering/PipeLowerJP.lean`: `pipeline_lower_sim_fnJ`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), args-ll, args-norm.
- general, `Lowering/PipeLowerJP.lean`: `pipeline_lower_sim_fnJ_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. The lowered function itself still calls no runtime function. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), calls-in, ext-norm, [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), args-ll, args-norm.
- general, `Continuity/EmitContinuity.lean`: `superset_execFn_eq`. Open premises: [reachable-guard](#law-reachable-guard), lower-frag.
- support, `Lowering/PipeLower.lean`: `pipeline_lower_sim`. Smaller fragments. Open premises: those of `pipeline_lower_sim_fnJ`, and setter, without init-ok.
- support, `Lowering/PipeLower.lean`: `pipeline_lower_sim_from`. Smaller fragments, with the weaker laws. Open premises: those of `pipeline_lower_sim_fnJ_from`.
- support, `Lowering/PipeLowerDecl.lean`: `pipeline_lower_sim_fn`. Smaller fragments. Open premises: those of `pipeline_lower_sim`.
- support, `Lowering/PipeLowerDecl.lean`: `pipeline_lower_sim_fn_from`. Smaller fragments, with the weaker laws. Open premises: those of `pipeline_lower_sim_fnJ_from`.

Not covered:
- Scalar functions with calls and join points only. No recursion, no closures. Objects: see `heap`.
- A function that calls a runtime function, so also each function that itself prints: the theorems here admit such a function elsewhere in the module, not in what the lowered function reaches. `pipeline_emit_llvm_rt_from` at `heap` is about these functions, under assumed laws of the runtime.
- No build says which functions are in the fragment. `Measure.lean` does: see [Functions](#functions).
- The meaning of the LLVM tree is `LLVMAst.execFn`, a model of this project, not a semantics of LLVM made by others.
- With `--simd`, which is off by default, `SimdFnLower.emitModuleLLVMSimdExtAttr?` replaces some lowered functions by loops on vectors. That the vector loop computes the same is proved for five fixed examples and for how the range is split, not for every function that is replaced.
- In a build the stage `unpackLoops` runs before `optimizeModule`, and the theorems whose name begins with `pipeline_lower` are about the module that this stage returns. For a module that the stage changes, only the `build_emit_llvm_*` theorems at `print` and `heap` join it to the module that ingestion made.

Tests: `LeanNative/Tests/WaveT4ObjShimsSpecLock.lean`; `LeanNative/Tests/Wave1CoverageTests.lean`.

### heap

heap of LNIR0 (objects) → bytes in memory and calls of the runtime. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`, called from `emitModuleLLVMExtAttr?`
- `lookupRuntimeShim?` in `LeanNative/Backend/RuntimeAbi.lean`, called from `assembleModule`

Theorems:
- general, `Lowering/ObjPipe.lean`: `pipeline_lower_sim_fn_obj_mem`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [obj-shims](#law-obj-shims), [adm](#law-adm), [obs-closed](#law-obs-closed), [mem-rel](#law-mem-rel).
- general, `Lowering/ObjPipe.lean`: `pipeline_lower_sim_fn_obj_mem_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), calls-in, ext-norm, setter, [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), obj-shims, [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), mem-rel.
- general, `Continuity/ObjInterproc.lean`: `pipeline_lower_sim_fn_obj_calls_mem`. Open premises: those of `pipeline_lower_sim_fn_obj_mem`.
- general, `Continuity/ObjInterproc.lean`: `pipeline_lower_sim_fn_obj_calls_mem_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. Open premises: those of `pipeline_lower_sim_fn_obj_mem_from`.
- general, `Continuity/RtEmit.lean`: `pipeline_emit_llvm_rt_from`. From LNIR0 to the text, for functions that call the runtime, under the laws for each function that they call. For any relation `Rel` between heap and memory that meets the laws; none is defined for the C runtime. `Keeps` and `ReadsCtors` are conditions on the run of the optimized function. Open premises: those of `pipeline_lower_sim_fn_obj_mem_from`, and [rt-emit-ok](#law-rt-emit-ok), [rt-rel](#law-rt-rel), [rt-ext](#law-rt-ext), [rt-counts](#law-rt-counts), [rt-read](#law-rt-read), [rt-tag](#law-rt-tag), [rt-exclusive](#law-rt-exclusive), [rt-box](#law-rt-box), [rt-ctor](#law-rt-ctor), [args-rel](#law-args-rel), [rt-start](#law-rt-start), [rt-keeps](#law-rt-keeps), [rt-reads](#law-rt-reads), without opt-lower-ok, obj-shims, mem-rel.
- general, `Continuity/UnpackEmit.lean`: `build_emit_llvm_rt_from`. The same for what a build runs, with `unpackLoops` before `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: those of `pipeline_emit_llvm_rt_from`, and [unpack-lawful](#law-unpack-lawful), mem-rel.
- general, `Continuity/RtCount.lean`: `pipeline_emit_llvm_rt_counts`. The same with the decided checks `countsOK` and `readsOK` in place of these two conditions, and with the laws `ExtRaises` and `ExtTags`. A function may be given a persistent object if the cell in the model has the mark `pers`. Open premises: those of `pipeline_emit_llvm_rt_from`, and [counts-ok](#law-counts-ok), [reads-ok](#law-reads-ok), [counts-room](#law-counts-room), [rt-raises](#law-rt-raises), [rt-tags](#law-rt-tags), without rt-keeps, rt-reads.
- instance, `Continuity/ObjInterproc.lean`: `sipRoundV1Boxed_pipeline_bytemem_correct`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`. Open premises: obj-shims, mem-rel.
- instance, `Continuity/TwoWordAdmission.lean`: `twoBoxedWordAdmission`. No open premise.
- instance, `Continuity/TwoWordAdmission.lean`: `boxedTwoI64Body_omni_distinct`. Open premises: [callee-shape](#law-callee-shape).
- instance, `Continuity/RuntimeShimLLVMProofs.lean`: `coreRuntimeShimsLL_parses`, `rt_llvm_box_unbox_uint32_roundtrip`, `rt_llvm_is_exclusive_obj_tagged_scalar_safe`, `rt_llvm_ctor_set_get_uint64_roundtrip`. About a fixed text, not about the bitcode that a build makes. No open premise.
- instance, `Continuity/RuntimeShimLLVMProofs.lean`: `rt_llvm_box_unbox_uint64_roundtrip`. About a fixed text, not about the bitcode that a build makes. Open premises: [word-high](#law-word-high).
- instance, `Continuity/RuntimeShimLLVMProofs.lean`: `rt_llvm_is_exclusive_obj_heap_rc`. About a fixed text, not about the bitcode that a build makes. Open premises: [shim-cell](#law-shim-cell).
- instance, `Continuity/RuntimeShimLLVMProofs.lean`: `rt_llvm_ctor_set_get_uint64_offset_roundtrip`. About a fixed text, not about the bitcode that a build makes. Open premises: shim-cell.
- instance, `Continuity/RtWitness.lean`: `say_emitted`. `pipeline_emit_llvm_rt_from` applied to a function that calls `get_stdout` and `string_append`, with a model of the runtime for which all laws are proved. It says nothing about the C runtime. No open premise.
- instance, `Continuity/RtCountWitness.lean`: `pair_emitted`. `pipeline_emit_llvm_rt_counts` applied to a function that appends two strings, takes a second reference and allocates, with the same model. The run may stop where the memory of the model is full. No open premise.
- instance, `Continuity/RtCountWitness.lean`: `say_emitted_counts`. `pipeline_emit_llvm_rt_counts` applied to the function of `say_emitted`, with the same model. The stream that it returns is a persistent object with the mark `pers`, and no object is excluded. No open premise.
- instance, `Continuity/JointFinal.lean`: `program_emitted`. `build_emit_llvm_rt_from` applied to the module `program`, which each of the three stages `unpackLoops`, `UnboxScalarArray` and `RangeSpec` changes (`JointWitness.stages_change`), with the model `joint` of the outside functions. All premises are proved. The result is the number 19; `JointWitness.program_returns` says that the emitted code returns it from some number of steps on, not from which. It says nothing about the C runtime. No open premise.
- instance, `Continuity/JointCounts.lean`: `program_counts`. `pipeline_emit_llvm_rt_counts` applied to the same module after `unpackLoops`, with the same model. The run may stop where the memory of the model is full, and the bounds leave out the function `go`, so the theorem says nothing about calls of it. No open premise.
- refutation, `Continuity/RuntimeShimLLVMProofs.lean`: `unmaskedExclusiveMutantLL_parses`, `rt_llvm_is_exclusive_unmasked_mutant_refuted`. No open premise.
- refutation, `Continuity/TwoWordAdmission.lean`: `twoBoxedAliasedRc1_rejected`. No open premise.
- refutation, `Lowering/RtReads.lean`: `param_read`. A function that reads the first field of a parameter has a run that reads the first element of an array, so the condition `ReadsCtors` does not hold for each run. No open premise.
- refutation, `Lowering/RtReads.lean`: `array_reuse`. LNIR0 can reuse the cell of an array for a constructor object and keep the address. C frees the array and allocates. No open premise.

Not covered:
- The theorems that define the bytes (`HeapMem`) are about constructor objects with 8-byte fields. Arrays, strings, closures, big `Nat`s and tasks have no theorem about their bytes. The two theorems for calls of the runtime take the relation to the bytes as a parameter, and none is defined for the C runtime.
- The modelled runtime (`ParsedObjRuntime`) is a fixed text. It is not compared with the runtime bitcode of a build.
- For functions that call the runtime: one that reaches a persistent object whose cell does not have the mark `pers`, or that `countsOK` refuses, for example for a cycle with a positive cost, or for a call of a declared function without a bound. `pipeline_emit_llvm_rt_counts` does not apply to these, and `pipeline_emit_llvm_rt_from` then has the condition `Keeps` on the run.
- A write to a persistent reference (`st_ref_put`, `st_ref_swap`, `st_ref_take`), such as one that an `initialize` made. C changes the object, and marks what it stores as shared between threads. The theorem that a run leaves each marked cell as it was (`OmniEval.frame`) has the premise that declared functions do so, and it is false for these three. No theorem in this map has that premise.
- Objects that are shared between threads.
- In a build the stage `unpackLoops` runs before `optimizeModule`, and the theorems whose name begins with `pipeline_` are about the module that this stage returns. `build_emit_llvm_rt_from` starts at the module that ingestion made. `pipeline_emit_llvm_rt_counts` and the theorems with `HeapMem` have no such form.

Tests: `LeanNative/Tests/WaveT4ObjShimsSpecLock.lean`; `scripts/check_runtime_abi_sync.py` names and signatures of the shims.

### par-lower

LNIR0 with the threaded loop → LLVM syntax tree with calls of pthreads. **conditionally proved**. Routes: `threads`.

Done by:
- `assembleCachedModule?` in `LeanNative/Driver/ArtifactCache.lean`, called from `buildParallel`: the only place of `build-exe` where text from the cache is used; the result must equal a fresh `assembleModule`
- `lowerParFrom` in `LeanNative/Backend/ParLower.lean`, called from `buildParallel`
- `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`, called from `buildParallel`

Checked by:
- `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`, for each threaded build. Checker proved: yes: `threads_ok_checked` for sums, `threads_ok_fold` for folds, under the premises below

Theorems:
- general, `Par/Sum.lean`: `sum_module_source`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- general, `Par/MarkFold.lean`: `fold_module_source`. Open premises: those of `sum_module_source`, and [par-given](#law-par-given).
- general, `Par/LL/Check.lean`: `threads_ok_checked`. Open premises: those of `sum_module_source`.
- general, `Par/LL/Check.lean`: `threads_ok_fold`. Open premises: those of `fold_module_source`.
- support, `Par/LL/Main.lean`: `threads_ok`. Open premises: those of `fold_module_source`, and [par-names](#law-par-names).

Not covered:
- The rest of the module has the premises of `lower`.

Tests: `LeanNative/Tests/ParCheckTests.lean`.

### attrs

LLVM syntax tree → the same with extension attributes. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `annotateExtAttrs` in `LeanNative/Backend/ExtAttrs.lean`, called from `verifyAnnotatedExtAttrs?`
- `verifyAnnotatedExtAttrs?` in `LeanNative/Backend/ExtAttrs.lean`, called from `emitModuleLLVMExtAttr?`

Theorems:
- general, `Continuity/AttrContinuity.lean`: `emitExtAttr_continuity`. The attributes change nothing in `execFn`. No open premise.
- general, `Continuity/EmitContinuity.lean`: `annotateExtAttrs_eq_of_wide`. Open premises: [wide-sigs](#law-wide-sigs).
- support, `Continuity/AttrContinuity.lean`: `execution_eq`, `callSiteExtAttrSafe_annotateExtAttrs`. No open premise.

Not covered:
- `execFn` gives the attributes no meaning. That they say what the C convention of the target wants is trusted; tests look at x86-64.

Tests: `LeanNative/Tests/CallSiteExtAttrSpecLock.lean`.

### print

LLVM syntax tree → LLVM text. **proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:
- `ppModule` in `LeanNative/Backend/LLVMAst/PP.lean`, called from `emitModuleLLVMExtAttr?`
- `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean`, called from `verifyAnnotatedExtAttrs?`

Checked by:
- `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean`, for each module, on the final tree. Checker proved: yes: `verifyModuleRoundtrip_parse_pp`

Theorems:
- general, `IngestAndLoweringProofs.lean`: `verifyModuleRoundtrip_parse_pp`. The text of an accepted module parses back to it, with the parser of this project. No open premise.
- support, `LLVMAst/ModuleRoundtripProofs.lean`: `ppModule_roundtrip`. Without the check, for well-formed modules. Open premises: [well-formed](#law-well-formed).
- support, `Continuity/EmitContinuity.lean`: `pipeline_emit_llvm_sim_fn`. From LNIR0 to the text; its premises count at `opt` and `lower`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `Continuity/EmitContinuity.lean`: `pipeline_emit_llvm_sim_fn_from`. The same with the weaker laws, so also for a function in a module that prints. Not for a function that itself prints: `pipeline_emit_llvm_rt_from` at `heap` is for these. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), calls-in, ext-norm, [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-emit-ok](#law-opt-emit-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), args-ll, args-norm.
- support, `Continuity/UnpackEmit.lean`: `build_emit_llvm_sim_fn_from`. The same for what a build runs, with `unpackLoops` before `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: those of `pipeline_emit_llvm_sim_fn_from`, and [unpack-lawful](#law-unpack-lawful).
- instance, `Continuity/PrintContinuity.lean`: `mixed_emitted`. `pipeline_emit_llvm_sim_fn_from` applied to `l_twice`, in a module where another function calls `get_stdout`; the runtime is a model. It says nothing about the code of that other function. No open premise.
- refutation, `Continuity/PrintContinuity.lean`: `mixed_old_premises`. For this module no set `A` meets the premises of `pipeline_emit_llvm_sim_fn`. No open premise.

Not covered:
- That clang reads the text as the parser of this project does is the assumption of the edge `object`.

Tests: `LeanNative/Tests/PPFusionTests.lean`.

### stock

environment and list of native declarations → stock C without the native functions. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`.

Done by:
- `classifyAndEmitSource` in `LeanNative/Driver/BuildExe.lean`, called from `runMain`: calls `Lean.Compiler.LCNF.emitC`
- `stripOverriddenCDefs` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: edits C text line by line
- `constReadWrappers` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `extractModuleInitSym` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: Lean's `emitC` is right; removing the bodies of the native functions from its text removes nothing else; stock code and native code agree on the C signature, on who owns a reference and on the value of each constant; and stock code calls a native function with words of the declared types.

Tests: `LeanNative/Tests/StockCodegenTests.lean`; `LeanNative/Tests/ToolchainExportStockTests.lean`; `verification/continuity/validate_artifact.py` prototype and call in one program.

### lnir-main

nothing → driver_main.c. **trusted**. Routes: `lnir`.

Done by:
- `lnirDriverMainC` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: The fixed C text starts the runtime as Lean does, without the initializers of the program's module.

Tests: `LeanNative/Tests/BackendPlanPolicyTests.lean` (not in CI).

### shims

runtime/lean_native_rt.c and lean.h → runtime bitcode. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:
- `compileGenerated` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: compiles the C file with `runtimeBitcodeArgs`, without the assumption that accesses of different C types do not overlap
- `compileWithRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `compileGenerated`: links this bitcode with the generated module
- `resolveRuntimeCPath` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: takes the first file it finds; nothing compares it with the reviewed one

Assumed: Each shim does what the laws of the runtime below say, and clang compiles it so.

Tests: `scripts/check_runtime_abi_sync.py` names and signatures; `LeanNative/Tests/RuntimeBytesTests.lean` a load of 32 bits sees a store of 64 bits over it.

### object

LLVM text and runtime bitcode → lnir.o. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:
- `compileGenerated` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `compileWithRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `compileGenerated`

Assumed: clang reads the text as this project's parser does, gives it the meaning of `execFn` (undefined behaviour included), and keeps that meaning in the machine code.

Theorems:
- instance, `Continuity/SipRoundSlice.lean`: `x86Rotl64SipBytes_decoded_correct`, `x86SipRoundV1Bytes_decoded_correct`. No open premise.
- instance, `Continuity/X86TranslationValidation.lean`: `x86_rotl64Sip_tv_correct`, `x86_sipRoundV0_tv_correct`, `x86_sipRoundV1_tv_correct`, `x86_rotl32Chacha_tv_correct`, `x86_sipRoundV1_llvm_to_elf_bytes_correct`, `x86_linked_call_and_branch_tv_correct`. No open premise.
- refutation, `Continuity/SipRoundSlice.lean`: `x86SipRoundV1ByteMutant18_refuted`. No open premise.
- refutation, `Continuity/X86TranslationValidation.lean`: `x86_bad_reloc_mutant_refuted`, `x86_flip_cmov_mutant_refuted`. No open premise.

Tests: `verification/continuity/validate_artifact.py` one program, `--lto=off`: the bytes in the object are the ones of the theorems; `LeanNative/Tests/WaveT5aX86TVSpecLock.lean`; `LeanNative/Tests/CpuLevelTests.lean`; `LeanNative/Tests/TailCallTests.lean` a self call in tail position takes constant stack, at `-O0` and `-O3`.

### stock-object

stock C → stock.o. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`.

Done by:
- `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean`, called from `finishBuild`

Assumed: clang compiles the stock C and `lean.h` rightly. Every Lean program trusts this.

Tests: `LeanNative/Tests/StockCodegenTests.lean`.

### lto

lnir.o and stock.o, each with machine code and bitcode → one optimized program. **trusted**. Routes: `hybrid`.

Done by:
- `canFatLto` in `LeanNative/Driver/BuildExe.lean`, called from `defaultLtoMode`
- `defaultLtoMode` in `LeanNative/Driver/BuildExe.lean`, called from `buildLtoMode`
- `linkWithLeanRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: with `-flto=thin -Wl,--fat-lto-objects`

Assumed: The bitcode half and the machine-code half of an object name the same symbols, and LLD's optimizer across the two objects keeps the meaning. The checks with `nm` read the machine-code half, after `clang -r`; the linker uses the other. With `--lto=thin` where `canFatLto` fails, only `lnir.o` is bitcode, and the same is assumed of it and of a second compile, `lnir.check.o`.

Tests: `LeanNative/Tests/ThinLtoTests.lean` (not in CI).

### link

objects and Lean's runtime → executable file. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:
- `machineSymbols` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `linkWithLeanRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: The linker joins each call to the function of that name and changes nothing else, and the runtime it adds is the one the laws speak about.

Checked by:
- `machineSymbols` in `LeanNative/Driver/BuildExe.lean`, for each build with native functions: the native object has a `T` symbol for each native function and, except with `--backend=lnir`, `stock.o` defines none of them and names no shim. With ThinLTO and `canFatLto` it reads `.nolto.o`, which `clang -r` makes of the object without the bitcode, and the link compiles the bitcode again. With `--lto=thin` where `canFatLto` fails, it reads `lnir.check.o`, a second compile of the same text, and not the bitcode that is linked. Checker proved: no

Not covered:
- No check looks at the finished file. Only `validate_artifact.py` does, in CI, for one program with `--lto=off`.

Tests: `verification/continuity/validate_artifact.py`; `LeanNative/Tests/RuntimeLinkTests.lean`.

### par-link

executable file with a threaded loop → the same file, accepted. **validated**. Routes: `threads`.

Done by:
- `parLinkOk` in `LeanNative/Driver/Par.lean`, called from `buildParallel`
- `stackOk` in `LeanNative/Driver/ParStack.lean`, called from `buildParallel`

Checked by:
- `parLinkOk` in `LeanNative/Driver/Par.lean`, for each threaded build: where the thread functions come from. Checker proved: no
- `tryBuild` in `LeanNative/Driver/Par.lean`, for each threaded build; a refusal builds the sequential program. Checker proved: no

Tests: `LeanNative/Tests/ParCheckTests.lean`.

### run

executable file → result, output, end. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:
- `runMain` in `LeanNative/Driver/Main.lean`: writes the file; the user starts it

Assumed: The loader, the dynamic libraries it finds, the operating system and the processor do what the file says. Memory does not run out and the stack is large enough.

Tests: `verification/continuity/validate_artifact.py` one program, fixed and random inputs.

### mc-gate

elaborated environment and a theorem `f = spec` → plan for `f`. **validated**. Routes: `machine-code`.

Done by:
- `offer` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`: searches the proof; not trusted
- `accept` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`
- `accept` in `verification/machine-code/x86-64/entry/Entry/Accept.lean`, called from `accept`

Checked by:
- `acceptEquation` in `LeanNative/Driver/ReplaceGate.lean`, for each function. Checker proved: no, the Lean kernel checks the theorem again
- `codeRefusalUnsafe` in `verification/machine-code/x86-64/entry/Entry/Code.lean`, for each function: which compiled code Lean would run for it. Checker proved: no

Not covered:
- Only for x86-64. For arm64 the search is in `verification/machine-code/rules` (`Entry.Gate.acceptAll`): it finds a term for a `filter`, `map`, sum or fold and lets the Lean kernel check the equation. Only a test calls it.

Tests: `verification/machine-code/x86-64/entry/test/run.sh` (not in CI).

### mc-compile

kernel term `K` of the plan → machine code of the kernel. **conditionally proved**. Routes: `machine-code`.

Done by:
- `compile` in `verification/machine-code/x86-64/lower/X86Lower/Search.lean`, called from `compile`: x86-64
- `compile` in `verification/machine-code/arm64/lower/ArmLower/Search.lean`: arm64; no command calls it. The entry has its own compiler (`mc-entry`), which takes only the search for registers from here
- `search` in `verification/machine-code/arm64/lower/ArmLower/Search.lean`, called from `compile`: arm64, the search for registers; not trusted, the checker of the entry looks at the bytes

Theorems:
- general, `verification/machine-code/x86-64/lower/X86Lower/Search.lean`: `compile_correct`. Open premises: [mc-bounds](#law-mc-bounds), [mc-caller](#law-mc-caller).
- general, `verification/machine-code/arm64/lower/ArmLower/Search.lean`: `compile_correct`. Open premises: mc-bounds, mc-caller.
- general, `verification/machine-code/x86-64/lower/X86Lower/Search.lean`: `compile_total`. With threads and the end of the run. Open premises: mc-bounds, [mc-total](#law-mc-total), mc-caller.
- instance, `verification/machine-code/arm64/lower/ArmLower/Instances.lean`: `sum_correct`. Open premises: mc-bounds, mc-caller.

Not covered:
- The kernel language `K` only: loops over words and byte arrays that a person has written as a `K` term. No Lean function is compiled to it.
- `compile` gives nothing for a term that it cannot do. That is not an error, and no theorem says for which terms it answers.

Tests: `verification/machine-code/x86-64/lower/test/run.sh` (not in CI); `verification/machine-code/arm64/lower/test/run.sh` (not in CI).

### mc-entry

kernels for several processors → one entry: guard, choice of the kernel, return. **conditionally proved**. Routes: `machine-code`.

Done by:
- `compile` in `verification/machine-code/x86-64/entry/Entry/Stub.lean`, called from `object`: x86-64
- `compile` in `verification/machine-code/arm64/entry/Entry/Rule.lean`, called from `compileMoved`: arm64
- `compileMoved` in `verification/machine-code/arm64/plans/Plans/Moved.lean`, called from `codeFor`: arm64, the additions for Lean objects in front of the entry

Checked by:
- `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`, for each linked program, on x86-64. Checker proved: yes: `x86:Entry.check_correct`

Theorems:
- general, `verification/machine-code/x86-64/entry/Entry/Correct.lean`: `check_correct`. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-caller](#law-mc-caller).
- general, `verification/machine-code/arm64/entry/Entry/Correct.lean`: `fits_correct`. Open premises: [mc-arm-fits](#law-mc-arm-fits), mc-caller.
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `check_fits`. Accepted bytes fit the task of the plan. Open premises: [mc-arm-entry-check](#law-mc-arm-entry-check).
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `compile_check`. What `compile` gives is accepted. No open premise.
- support, `verification/machine-code/x86-64/entry/Entry/Stub.lean`: `compile_check`. What `compile` gives is accepted. No open premise.
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `check_unique`. The checker accepts one string of bytes only. Open premises: mc-arm-entry-check.
- support, `verification/machine-code/x86-64/entry/Entry/Stub.lean`: `check_unique`. The checker accepts one string of bytes only. Open premises: mc-entry-check.
- support, `verification/machine-code/x86-64/entry/Entry/Forms.lean`: `entry_forms`. All instructions are in the list that was compared with a processor. Open premises: mc-entry-check.
- instance, `verification/machine-code/arm64/entry/Entry/Example.lean`: `entry_accepted`, `entry_fits`. No open premise.
- instance, `verification/machine-code/x86-64/entry/Entry/Example.lean`: `entry_accepted`. No open premise.

Not covered:
- x86-64: one plan, `filterPlan`, for one function, `multiplesOf3`. arm64: also the plans that `arm64/plans` makes from terms, up to a size limit.
- `arm64-code` makes the entry for arm64 from the name of a plan. A person must run it. It does not ask whether a function of the program is the one of the plan.

Tests: `verification/machine-code/x86-64/entry/test/run.sh` (not in CI); `verification/machine-code/arm64/entry/test/run.sh` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-link

bytes of the entry and the other objects → linked file with these bytes; each branch that the check reports from the given objects reaches them. **validated**. Routes: `machine-code`.

Done by:
- `object` in `verification/machine-code/image/Image/Object.lean`, called from `object`: makes the object file; not trusted
- `checked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`, called from `check`
- `object` in `verification/machine-code/image/Image/Object.lean`, called from `object`: the same for arm64
- `checked` in `verification/machine-code/arm64/plans/Plans/Files.lean`, called from `main`: arm64

Checked by:
- `check` in `verification/machine-code/image/Image/Check.lean`, for each linked program, on x86-64. Checker proved: yes: `image:Image.check_sound` and `image:Image.callers_sound`

Theorems:
- general, `verification/machine-code/image/Image/Proof.lean`: `check_sound`. Open premises: [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded).
- general, `verification/machine-code/image/Image/Proof.lean`: `callers_sound`. Open premises: mc-image-check.
- support, `verification/machine-code/x86-64/entry/Entry/Receipt.lean`: `receipt_checked`. An accepted receipt means that `Entry.check` and `Image.check` have accepted, and that the file is for x86-64. Open premises: [mc-program-check](#law-mc-program-check).
- support, `verification/machine-code/arm64/entry/Entry/Receipt.lean`: `receipt_checked`. An accepted receipt means that `Image.check` has accepted, that the file is for arm64, and that the function handed over as checker of the entry has accepted. It does not say which function that was. Open premises: [mc-arm-program-check](#law-mc-arm-program-check).
- support, `verification/machine-code/arm64/entry/Entry/Receipt.lean`: `receipt_fits`. The same with `Entry.check` as the checker of the entry. So the bytes fit the task. Open premises: mc-arm-program-check.
- support, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_checked`. An answer of `arm64-code check` means that both checkers have accepted, the one of the entry for the plan of the name, and that the file is for arm64. Open premises: [mc-arm-answer](#law-mc-arm-answer).
- instance, `verification/machine-code/x86-64/entry/Entry/Example.lean`: `program_accepted`. No open premise.
- instance, `verification/machine-code/arm64/entry/Entry/Example.lean`: `program_accepted`. No open premise.

Not covered:
- The check is about the entry and the calls from the objects that it is given. Nothing says that no other code in the program goes to the entry, or into it.
- No build runs the check on arm64: a person must run `arm64-code check`. So the linked file is a premise there, except for one example (`arm64:Entry.program_accepted`).
- image/BUILD-EXE.md: ThinLTO must be off, and the linker needs `-z separate-loadable-segments`.

Tests: `verification/machine-code/image/test/link.sh` (not in CI); `verification/machine-code/image/test/tamper.py` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-load

linked file → memory of the process. **trusted**. Routes: `machine-code`.

Done by:
- `Loaded` in `verification/machine-code/image/Image/Loader.lean`: a definition: the loader is outside

Assumed: The loader of the system puts the file in memory as `Image.Loaded` says, and nothing changes the code afterwards.

Theorems:
- support, `verification/machine-code/image/Image/Proof.lean`: `loaded_exists`. For each file that `Image.view` accepts, and each base address and page size that fit it, there is such a memory. So the assumption is not empty. Open premises: [mc-image-check](#law-mc-image-check), [mc-load-layout](#law-mc-load-layout).

Tests: `verification/machine-code/image/test/link.sh` (not in CI).

### mc-word

instructions `cpuid` and `xgetbv` → the word that says which features the processor has. **conditionally proved**. Routes: `machine-code`.

Done by:
- `cpuWordBytes` in `verification/machine-code/x86-64/entry/Entry/CpuWord.lean`, called from `object`

Theorems:
- general, `verification/machine-code/x86-64/entry/Entry/CpuWordProof.lean`: `cpuWord_true`. Open premises: [mc-cpu-valid](#law-mc-cpu-valid), [mc-caller](#law-mc-caller).
- general, `verification/machine-code/x86-64/entry/Entry/Feature.lean`: `feature_word_true`. Open premises: mc-cpu-valid.

Not covered:
- The program computes the word once and keeps it. That it keeps it, and that two threads read it whole, is not proved (x86-64/entry/RESULT.md).
- On arm64 the caller gives the word. Nothing is proved about how it is made.

Tests: `verification/machine-code/x86-64/entry/test/word.py` (not in CI).

### mc-call

a call of the entry in the linked file → the result of the Lean function in registers and memory. **conditionally proved**. Routes: `machine-code`.

Done by:
- `check` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`: gives the two checks that the theorems ask for

Theorems:
- general, `verification/machine-code/x86-64/entry/Entry/Call.lean`: `call_correct`. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded), [mc-agree](#law-mc-agree), [mc-caller](#law-mc-caller).
- general, `verification/machine-code/arm64/entry/Entry/Call.lean`: `call_correct`. Open premises: [mc-arm-fits](#law-mc-arm-fits), [mc-arm-image-check](#law-mc-arm-image-check), mc-loaded, mc-caller, mc-agree.
- general, `verification/machine-code/arm64/entry/Entry/Call.lean`: `object_call_correct`. Open premises: those of `call_correct`.
- general, `verification/machine-code/arm64/plans/Plans/EmitUser.lean`: `emit_correct`. For each filter with a body and each map that is made from terms. Open premises: [mc-term](#law-mc-term), [mc-entry-check-arm](#law-mc-entry-check-arm), mc-arm-image-check, mc-loaded, mc-caller, mc-agree.
- general, `verification/machine-code/arm64/plans/Plans/GatherUser.lean`: `mixed_correct`. For each sum, minimum, maximum and fold of bits that is made from terms. Open premises: those of `emit_correct`.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_emit_correct`. `emit_correct`, from an answer of `arm64-code check`. The array is the result below 2^57 elements; from there on the call gives status 0 and no array. Open premises: those of `emit_correct`, and [mc-arm-answer](#law-mc-arm-answer), without mc-entry-check-arm.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_total_correct`. `mixed_correct` for a sum, from an answer of `arm64-code check`. Open premises: those of `answer_emit_correct`.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_joined_correct`. `mixed_correct` for a minimum, a maximum or a fold of bits, from an answer of `arm64-code check`. Open premises: those of `answer_emit_correct`.
- general, `verification/machine-code/x86-64/entry/Entry/Call.lean`: `call_total`. With threads and the end of the run. RESULT.md: no state is shown that satisfies all premises. Open premises: mc-entry-check, mc-image-check, mc-loaded, [mc-total](#law-mc-total), mc-agree, mc-caller.
- general, `verification/machine-code/arm64/installed/Installed/Call.lean`: `call_correct`. The same for a bare kernel without entry. Open premises: mc-arm-image-check, mc-loaded, [mc-bounds](#law-mc-bounds), mc-caller, mc-agree.
- general, `verification/machine-code/arm64/installed/Installed/Call.lean`: `object_call_correct`. The same for a bare kernel without entry. Open premises: those of `call_correct`.
- instance, `verification/machine-code/x86-64/entry/Entry/User.lean`: `multiplesOf3_correct`. Open premises: those of `call_total`, without mc-total.
- instance, `verification/machine-code/x86-64/entry/Entry/User.lean`: `program_correct`. Open premises: those of `multiplesOf3_correct`, and [mc-gate-accept](#law-mc-gate-accept).
- instance, `verification/machine-code/arm64/entry/Entry/User.lean`: `multiplesOf3_correct`. Open premises: mc-arm-fits, mc-arm-image-check, mc-loaded, mc-caller, mc-agree.

Not covered:
- The premise on the caller is about compiled code of this project or of clang. No theorem gives it.

Tests: `verification/machine-code/x86-64/entry/test/example.sh` (not in CI); `verification/machine-code/arm64/entry/test/example.sh` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-wrapper

LNIR0 wrapper around the entry → the array that the Lean function gives. **conditionally proved**. Routes: `machine-code`.

Done by:
- `arrayWrapper` in `LeanNative/Transform/Replace/ArrayWrapper.lean`: nothing in the driver or in `x86-entry` calls it

Theorems:
- general, `Replace/ArrayWrapperProof.lean`: `arrayWrapper_ok`. For any function on arrays whose entry obeys `Contracts`. Open premises: [kernel-there](#law-kernel-there), [array-contracts](#law-array-contracts), [ordinary-code](#law-ordinary-code), [mc-heap](#law-mc-heap), [array-fits](#law-array-fits).
- instance, `verification/machine-code/x86-64/entry/Entry/Joined.lean`: `wrapper_on_machine`. Open premises: those of `arrayWrapper_ok`, and [mc-program-check](#law-mc-program-check), [mc-wrapper-call](#law-mc-wrapper-call).
- instance, `verification/machine-code/x86-64/entry/Entry/Joined.lean`: `machine_entry`. Open premises: mc-heap, mc-program-check, array-fits, [mc-word-true](#law-mc-word-true).
- support, `Replace/ArrayWrapperProof.lean`: `contracts_met`. `Contracts` can be met. Open premises: [names-free](#law-names-free).

Not covered:
- `Entry` calls the entry in the CPU model, the wrapper is LNIR0. Between them stands clang; that is the premise `mc-wrapper-call`.

Tests: `verification/machine-code/x86-64/entry/test/example.sh` (not in CI).

### mc-cpu

step of the CPU model → step of the processor. **trusted**. Routes: `machine-code`.

Done by:
- `main` in `verification/machine-code/x86-64/entry/Main.lean`: the user starts the program

Assumed: The processor does for each instruction what the model says (for x86-64 a fetched model with own changes, `port.patch`; for arm64 the package `vendor`).

Tests: `verification/machine-code/x86-64/coverage/compare.py` (not in CI) each listed form against a processor; `verification/machine-code/arm64/difftest/compare.py` (not in CI) random cases against a processor.

## Premises

Every hypothesis of every theorem above belongs to one of these. The exact Lean text of each is in `map.json`; `--check-premises` compares it with the compiled theorem.

### Given by: runtime law

| Name | Statement | Edges |
|---|---|---|
| <a id="law-ext-rename"></a>ext-rename | [`ExtRename`](runtime-laws.md#ExtRename), [`ExtRenameOn`](runtime-laws.md#ExtRenameOn): an outside function does the same when the addresses of the heap from `n₀` on are renamed. The theorems about the pipeline take it for every `n₀`, those about threads (`installPar_refines`, `installPar_observes`) for one. Assumed for the functions of the set `A` in `calls-in`, or for all functions of the program. **False for `lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`**, and for functions that look at addresses. | ingest, opt, par-install, lower, heap, print |
| <a id="law-ext-dead"></a>ext-dead | [`ExtDeadOn`](runtime-laws.md#ExtDeadOn): an outside function does not depend on cells that nobody can reach, under any renaming of the live ones. Assumed only for the functions of the set `A` in `calls-in`. **False for `lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`**, and for functions that look at addresses. | opt |
| <a id="law-ext-rename-from"></a>ext-rename-from | [`ExtRenameFrom`](runtime-laws.md#ExtRenameFrom): the law `ext-rename`, but only for renamings that keep every address below `N`. `N` is above the address of each object that the runtime holds before the start. **For `lean_native_rt_apply_*` and for compiled functions outside the module it is only assumed**: they run other code, and nothing checks it. The theorems about one pass ask it, as [`ExtRename`](runtime-laws.md#ExtRename) for each `n₀` from `N` on or for one `n₀`, of all functions outside the module. | ingest, opt, lower, heap, print |
| <a id="law-ext-dead-from"></a>ext-dead-from | [`ExtDeadOnFrom`](runtime-laws.md#ExtDeadOnFrom): the law `ext-dead`, but only for renamings that keep every address below `N`. False for functions that compare addresses, when one pointer dangles. **For `lean_native_rt_apply_*` and for compiled functions outside the module it is only assumed.** The theorem about `perceus-reuse` alone asks it of all functions outside the module, as [`ExtDeadFrom`](runtime-laws.md#ExtDeadFrom). | ingest, opt, lower, heap, print |
| <a id="law-ext-norm"></a>ext-norm | [`ExtNorm`](runtime-laws.md#ExtNorm): if the words among the arguments **and in the object fields of the incoming heap** are within the width of their types, an outside function returns and stores such words. | ingest, opt, lower, heap, print |
| <a id="law-setter"></a>setter | [`SetterSpec`](runtime-laws.md#SetterSpec): each setter of a scalar field changes that field of a fresh object and nothing else. The register of runtime laws, to which the link leads, has the exact domain, the cases outside it and the tests. | ingest, opt, lower, heap, print |
| <a id="law-array-shim"></a>array-shim | [`ArrayShimSpec`](runtime-laws.md#ArrayShimSpec): eleven laws for the runtime shims that allocate, read, write and measure arrays of immediate scalars. Each has a row in the register of runtime laws. | ingest, opt, lower, heap, print |
| <a id="law-obj-setter"></a>obj-setter | [`ObjSetterSpec`](runtime-laws.md#ObjSetterSpec): the contract of `lean_native_rt_ctor_set` on a live constructor object with one reference. For a stored pointer to a live object that is not the object itself, it follows from `shim-agree`, `extern-det` and `extern-serial` (`SetterContract.setter_of_oset`); for the other pointers it does not (`SetterContract.setter_adds`). | opt |
| <a id="law-obj-delete"></a>obj-delete | [`ObjDeleteSpec`](runtime-laws.md#ObjDeleteSpec): after `lean_native_rt_del_object` on a live object without the mark `pers` its cell is gone and nothing else has changed. C's `lean_del_object` frees every object that is no tagged scalar, a persistent one too; the law is silent there. It follows from `shim-agree`, `extern-det` and `extern-serial` (`SetterContract.delete_of_shims`), but no theorem that takes `unpack-lawful` takes `extern-serial`, and the other premises do not give it (`DeleteContract.delete_adds`). | opt |
| <a id="law-nat-word"></a>nat-word | [`NatWordSpec`](runtime-laws.md#NatWordSpec): `lean_native_rt_uint64_of_nat` gives the word of a `Nat` below 2^63. It is one direction of the registered law `NatShimSpec.cast` (`UnpackExt.natWord_of_cast`). | opt |
| <a id="law-init-ok"></a>init-ok | [`SetterSpec`](runtime-laws.md#SetterSpec) holds, or the two stages that move scalar initializers leave this module unchanged. Nobody evaluates the second half for a program. | ingest, opt, lower, print |
| <a id="law-range-shim"></a>range-shim | [`RangeShimSpec`](runtime-laws.md#RangeShimSpec): eight laws for the runtime shims for box, unbox, `Nat` arithmetic, comparison, conversion and size, on numbers below 2^63. Each has a row in the register of runtime laws. | ingest, opt, lower, heap, print |
| <a id="law-obj-ext"></a>obj-ext | [`ObjExt`](runtime-laws.md#ObjExt): an outside function returns an object where its signature says object, and leaves objects in the object fields of the heap. | ingest, opt, lower, heap, print |
| <a id="law-ext-own-sig"></a>ext-own-sig | [`ExtOwnSig`](runtime-laws.md#ExtOwnSig): an outside function takes and leaves references as a table `extSig` says. The theorem leaves the table open. `ownership.json` has 101 rows for it, each an assumption (`row-law`). | ingest, opt, lower, heap, print |
| <a id="law-row-law"></a>row-law | [`RowLaw`](runtime-laws.md#RowLaw): what one row of the table says about its function: it takes the owned arguments, leaves the borrowed ones, returns an owned object or no pointer, and changes no cell that the caller can still reach. | opt |
| <a id="law-extern-det"></a>extern-det | [`ExternDet`](runtime-laws.md#ExternDet): if the outside semantics admits each of two postconditions for a call, it admits both together. This does not say that the call has one result. | ingest, opt, par-install, lower, heap, print |
| <a id="law-extern-serial"></a>extern-serial | [`ExternSerial`](runtime-laws.md#ExternSerial): a call for which the outside semantics admits a postcondition has at least one outcome. | par-install |
| <a id="law-ordinary"></a>ordinary | [`Ordinary`](runtime-laws.md#Ordinary): no outside function has one of the names that the threaded loop reserves. | par-install |
| <a id="law-shim-agree"></a>shim-agree | [`ShimAgreeOn CtorObj`](runtime-laws.md#ShimAgreeOn): the runtime shims do what the LCNF semantics says for the primitive they stand for, and a store is asked of them for constructors only. Each law has a row in the register of runtime laws. | ingest |
| <a id="law-oracle-agree"></a>oracle-agree | [`OracleAgree`](runtime-laws.md#OracleAgree): outside functions behave the same in the LCNF semantics and in the LNIR0 semantics. | ingest |
| <a id="law-apply-agree"></a>apply-agree | [`ApplyAgree`](runtime-laws.md#ApplyAgree): what the source semantics says about the call of a closure with 1 to 16 arguments (`LProg.applyCall`), `lean_native_rt_apply_<n>` does in LNIR0. Assumed for every closure, also when its code is a function of the same program. With the default `LProg.applyCall`, which allows no call, the theorem says nothing about runs that call a closure. | ingest |
| <a id="law-constant-body"></a>constant-body | A constant that is replaced has, in the run of the source, the value of its LCNF body (`srcExt`). The program reads the value that stock C computes when the module starts; that both are equal is assumed. Where the run is `LCNFEvalOn CtorObj`, it stores into constructors only; `fold_sound` is for any such condition. | fold, ingest |
| <a id="law-ext-results"></a>ext-results | [`ExtResultsConform`](runtime-laws.md#ExtResultsConform): an outside function returns values, and leaves a heap, of the declared types. LCNFConform.lean says that this is not proved and not in TRUSTED.md. | ingest |
| <a id="law-apply-results"></a>apply-results | [`ApplyResultsConform`](runtime-laws.md#ApplyResultsConform): when the source semantics allows the call of a closure with 1 to 16 objects, the result is an object, and the object fields of the heap it leaves are objects. It does not say that the call returns. | ingest |
| <a id="law-obj-shims"></a>obj-shims | [`ShimOwn`](runtime-laws.md#ShimOwn), [`ShimBox64`](runtime-laws.md#ShimBox64), [`ShimProj`](runtime-laws.md#ShimProj), [`ShimSGet`](runtime-laws.md#ShimSGet), [`ShimBox32`](runtime-laws.md#ShimBox32), [`ShimAllocS`](runtime-laws.md#ShimAllocS), [`ShimCSet`](runtime-laws.md#ShimCSet), [`ShimSSet`](runtime-laws.md#ShimSSet): the runtime shims, as calls on bytes, do to memory what the heap model does to objects; the memory has room for the allocations. | heap |
| <a id="law-outside-ok"></a>outside-ok | [`OutsideOK`](runtime-laws.md#OutsideOK): a function outside the module, called with words of the types of its signature, returns a word of the type there. CallersProof.lean says: not checked. | install |
| <a id="law-par-runtime"></a>par-runtime | [`Runtime`](runtime-laws.md#Runtime): the runtime functions that the threaded loop calls (allocate an object without pointer fields, write and read a word in it, free it) act on memory as the model says. | par-plan, par-lower |
| <a id="law-par-threads"></a>par-threads | [`Threads`](runtime-laws.md#Threads): `pthread_create` starts the worker or refuses, and `pthread_join` gives what the worker returned, in the model where each worker is evaluated on its own. | par-plan, par-lower |
| <a id="law-par-room"></a>par-room | The allocator has room for the cells of all workers. | par-plan, par-lower |
| <a id="law-unpack-lawful"></a>unpack-lawful | [`UnpackLawful`](runtime-laws.md#UnpackLawful): the stage `unpackLoops` leaves the module as it is, or else `obj-setter`, `obj-delete`, `nat-word` and `range-shim` hold (`UnpackShims`), the four functions of the runtime that the new code calls (`UnpackLoops.reserved`: `lean_native_rt_ctor_set`, `is_scalar`, `uint64_of_nat` and `box`) are in `A`, and the module calls outside only functions of `A` at entry. So where the stage changes a module, the laws on addresses are assumed for these four too. | ingest, opt, heap, print |
| <a id="law-array-size"></a>array-size | The byte array is smaller than 2^64 bytes. True for every array that fits in memory. | par-plan |
| <a id="law-array-contracts"></a>array-contracts | [`Contracts`](runtime-laws.md#Contracts): the runtime functions that a wrapper on arrays calls (size, conversion, empty array), the function for the feature word and the entry act as the model says, and the module itself defines none of these names. | mc-wrapper |
| <a id="law-mc-loaded"></a>mc-loaded | The memory is what a loader makes from the file, as `Image.Loaded` says. Page size and base address fit the file as in `mc-load-layout`. Bytes and rights are those of the file for each byte that the file has for a read-only segment, if its page holds no part of another segment and nothing that the dynamic linker protects later (RELRO), and if no relocation writes the byte. Nothing is said of other bytes. If a second address shows the same physical byte as one of these, a segment maps that byte of the file there. | mc-link, mc-call |
| <a id="law-mc-agree"></a>mc-agree | The memory of the CPU model agrees with the memory that the loader made. arm64: every byte, and the right to read and to run it. x86-64: the bytes of the code and of the branch are there, can be run, and lie below 2^47 - 4096; nobody writes or remaps them during the call; what the CPU model can write is writable in the loaded memory too, and shows a byte of code only where the loaded memory does. | mc-call |
| <a id="law-mc-load-layout"></a>mc-load-layout | The page size is a power of two and at least 4096, and divides the alignment of each segment and the base address. The base address is 0 for a file with fixed addresses. No segment reaches beyond 2^64. | mc-load |
| <a id="law-mc-cpu-valid"></a>mc-cpu-valid | The machine is one that Linux has set up, as the CPU model describes it: `cpuid` and `xgetbv` answer rightly, on each core. | mc-word |
| <a id="law-rt-ext"></a>rt-ext | [`RtLawsOn.ext`](runtime-laws.md#RtLawsOn.ext): each declared function in the table `sig` does to the bytes what its LNIR0 meaning `ext` does to the heap, or it does not return and `Stops` says so. Assumed for each such function. The register names the functions for which it is false. | heap |
| <a id="law-rt-counts"></a>rt-counts | [`inc`](runtime-laws.md#RtLawsOn.inc), [`dec`](runtime-laws.md#RtLawsOn.dec): the two functions change the count, and free cells, as LNIR0 does, if the heap after is in `Safe`. That `Rel` admits no heap in which the last release runs code that the heap does not describe is a part of the assumption, and nothing here proves it. | heap |
| <a id="law-rt-read"></a>rt-read | [`get`](runtime-laws.md#RtLawsOn.get), [`getScalar`](runtime-laws.md#RtLawsOn.getScalar): the getters return the field that LNIR0 reads, if the argument is a live **constructor object** (tag below 244) that has this field. | heap |
| <a id="law-rt-tag"></a>rt-tag | [`RtLawsOn.tag`](runtime-laws.md#RtLawsOn.tag): `lean_native_rt_obj_tag` returns the tag that LNIR0 reads. | heap |
| <a id="law-rt-exclusive"></a>rt-exclusive | [`RtLawsOn.exclusive`](runtime-laws.md#RtLawsOn.exclusive): `lean_native_rt_is_exclusive_obj` returns 1 exactly for a live object with count 1 in the heap, and 0 for an immediate. The register names two kinds of objects that `Rel` must not admit. | heap |
| <a id="law-rt-box"></a>rt-box | [`isScalar`](runtime-laws.md#RtLawsOn.isScalar), [`box`](runtime-laws.md#RtLawsOn.box), [`unbox`](runtime-laws.md#RtLawsOn.unbox), [`box32`](runtime-laws.md#RtLawsOn.box32), [`unbox32`](runtime-laws.md#RtLawsOn.unbox32): the test for a scalar, and boxing and unboxing, do what LNIR0 does. | heap |
| <a id="law-rt-ctor"></a>rt-ctor | [`RtLawsOn.ctor`](runtime-laws.md#RtLawsOn.ctor): the calls that make one constructor object, taken together, do what the LNIR0 allocation does, or one of them does not return. An array as the slot to reuse is outside the law (`array_reuse`). | heap |
| <a id="law-rt-raises"></a>rt-raises | [`ExtRaises`](runtime-laws.md#ExtRaises): a declared function with the bound `w` raises no count of a cell without the mark `pers` by more than `w`, or leaves it at most `w + 1`. It leaves the cells in `P` alone, and neither its result nor a cell outside `P` points into `P`. Only if before the call every address in `P` is below the next free one, and no argument and no cell outside `P` points into `P`. Assumed. False for each `w` for a function that can return an object in `P`. | heap |
| <a id="law-rt-tags"></a>rt-tags | [`ExtTags`](runtime-laws.md#ExtTags): a declared function makes no constructor object into something else, and gives new objects new addresses. Assumed. | heap |

### Given by: checked at run time

| Name | Statement | Edges |
|---|---|---|

### Given by: checked per program

| Name | Statement | Edges |
|---|---|---|
| <a id="law-validated"></a>validated | The production validator accepts the declaration that ingestion made from this LCNF body. Checker: `validatedByAny` in `LeanNative/IR/IngestValidate.lean`; proved: for uniqueness | ingest |
| <a id="law-roundtrip-ok"></a>roundtrip-ok | `lowerModuleChecked` accepts the module: it lowers, and its text parses back to it. Checker: `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`; proved: yes, for the round trip | cone |
| <a id="law-gate-accept"></a>gate-accept | The function equals the kernel term `k`. The gate lets the Lean kernel check a proof of `f = K.denote k` again. `kernel-install` runs it. Checker: `accept` in `LeanNative/Driver/ReplaceGate.lean`; proved: no, the Lean kernel checks the theorem again | install |
| <a id="law-k-wf"></a>k-wf | The kernel term is well formed and all its parameters are 64-bit words. Checker: `install` in `LeanNative/Transform/Replace/Install.lean`; proved: yes, `install_ok` | install |
| <a id="law-calls-with-words"></a>calls-with-words | Each call of the replaced function passes one 64-bit word for each parameter. Checker: `closedRefusal` in `LeanNative/Driver/ReplaceGate.lean`; proved: yes, `every_call_words` | install |
| <a id="law-threads-ok"></a>threads-ok | The checker accepts the LLVM module with the threaded loop. Checker: `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`; proved: yes, `threads_ok_checked` and `threads_ok_fold` | par-plan, par-lower |
| <a id="law-mc-entry-check"></a>mc-entry-check | The checker accepts the bytes of the entry for the plan. `x86-entry check` runs it for the plans of its list; that is `filterPlan` alone. Checker: `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`; proved: yes, `x86:Entry.check_correct` | mc-entry, mc-call |
| <a id="law-mc-image-check"></a>mc-image-check | The checker accepts the linked file: it holds the bytes at the symbol, and each branch that it reports from the given objects goes there. It does not look for branches from other code. Its first step, `Image.view`, reads the file and refuses one that is no program of the known form; `image:Image.loaded_exists` asks this step only. `x86-entry check` runs it for `filterPlan` and for the code that makes the feature word. In the theorems for x86-64 also that the file is for x86-64; the command asks this too. Checker: `check` in `verification/machine-code/image/Image/Check.lean`; proved: yes, `image:Image.check_sound` and `image:Image.callers_sound` | mc-link, mc-load, mc-call |
| <a id="law-mc-gate-accept"></a>mc-gate-accept | The function equals the specification of the plan, here `multiplesOf3`. The gate lets the Lean kernel check a proof of `f = s` again, and `accept` asks that `s` is the specification of the plan. `x86-entry accept` runs it. Checker: `accept` in `verification/machine-code/x86-64/entry/Entry/Accept.lean`; proved: no, the Lean kernel checks the theorem again | mc-call |
| <a id="law-mc-program-check"></a>mc-program-check | Both checkers accept, the one of the entry (`mc-entry-check`) and the one of the linked file (`mc-image-check`), and the file is for x86-64. `x86-entry check` runs them for `filterPlan`. Checker: `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`; proved: yes, `x86:Entry.receipt_checked` | mc-link, mc-wrapper |

### Given by: nobody

| Name | Statement | Edges |
|---|---|---|
| <a id="law-table-unique"></a>table-unique | The table has no two rows for one name and number of arguments. `ownership.py --check` tests it for `ownership.json`; no build does. | opt |
| <a id="law-prog-in-fragment"></a>prog-in-fragment | All declarations use only the LCNF forms that the ingestion theorem covers, and none is code that ingestion refuses because of `unsafe`. | ingest |
| <a id="law-prog-sim-frag"></a>prog-sim-frag | All declarations are in the part of LCNF for which the simulation is proved. | ingest |
| <a id="law-part-closed"></a>part-closed | The function and all functions of the program that it reaches are in the fragment of the ingestion theorem, each is in the module as ingestion makes it, their C names differ, and the module declares no function named like the runtime's `lean_native_rt_apply_<n>` (`noApplyDecl`). `Measure.lean` evaluates this on request; no build does. | ingest |
| <a id="law-part-checked"></a>part-checked | The chosen functions are in the fragment of the ingestion theorem, each is in the module as ingestion makes it, their C names differ, and they call only each other and what `out` allows. No tool evaluates it for a program. | ingest |
| <a id="law-part-outside"></a>part-outside | [`OracleAgree`](runtime-laws.md#OracleAgree), [`ExtResultsConform`](runtime-laws.md#ExtResultsConform): what the chosen functions call outside themselves behaves the same in the source and in the module, and as its type says. This can be the runtime, or another function of the program. | ingest |
| <a id="law-kernel-there"></a>kernel-there | The module has the lowered kernel, or the wrapper, under the name of the function. `install_ok` gives this for the module that `install` returns. For a kernel, `closedRefusal` compares it once more in the closed module; `Decl.exactEq_sound` says that the comparison is exact, but no theorem joins it with this premise. For a wrapper nothing compares it. | install, mc-wrapper |
| <a id="law-names-free"></a>names-free | No declaration of the program has the name of a runtime function that the wrapper calls, of the processor test or of the entry. | mc-wrapper |
| <a id="law-driver-list"></a>driver-list | Names the list of declarations or the lowered module that the statement is about. That it is the list the driver keeps is by reading the code. | ingest |
| <a id="law-callee-shape"></a>callee-shape | The callee takes exactly two 64-bit words, numbered 0 and 1. The theorem is about this one shape. | heap |
| <a id="law-mangle-inj"></a>mangle-inj | No two names of the program or of what it calls have the same C name. The collision checks of the driver look at some of these pairs, not at this statement. | ingest |
| <a id="law-inputs-conform"></a>inputs-conform | The function is entered with values and a heap of the declared types. | ingest |
| <a id="law-names-nodup"></a>names-nodup | No two declarations of the module have the same name. | cone |
| <a id="law-calls-in"></a>calls-in | [`callsLawful`](runtime-laws.md#callsLawful): the program calls outside only functions of a set `A`, for which the laws on addresses are assumed. `optimizeModule_refinesUp` and the theorems with `_from` accept this for the module at entry or after the first two stages, the other theorems at entry only. This is a real condition: with all functions in `A` the laws are false. | ingest, opt, par-install, lower, heap, print |
| <a id="law-pipe-own-ok"></a>pipe-own-ok | The ownership check accepts the module before and in the middle of the pipeline, and `range-spec` changes nothing. | opt |
| <a id="law-pipe-own-front-ok"></a>pipe-own-front-ok | The ownership check accepts the module before and in the middle of the pipeline. `range-spec` may change it. | opt |
| <a id="law-pipe-lower-ok"></a>pipe-lower-ok | The module passes the ownership check, and the part that the function reaches is in the fragment of the lowering theorem. | lower, heap |
| <a id="law-pipe-emit-ok"></a>pipe-emit-ok | All conditions of the emission theorem at once: ownership check, closed part, lowering fragment, wide signatures. | ingest, print |
| <a id="law-opt-lower-ok"></a>opt-lower-ok | The part of `pipe-lower-ok` that is about lowering: the part of the optimized module that the function reaches is in the fragment of the lowering theorem. No ownership check. | lower, heap |
| <a id="law-opt-emit-ok"></a>opt-emit-ok | `optEmitFnOK`: all decided conditions of `pipeline_emit_llvm_sim_fn_from` about the function. The optimized functions that it reaches are closed under calls, are all in the selected module under distinct names, and are in the lowering fragment (words only); and the module is emitted. No ownership check. `Measure.lean` evaluates it on request; no build does. | ingest, print |
| <a id="law-lower-frag"></a>lower-frag | The module is in the fragment of the lowering theorem. | lower |
| <a id="law-reachable-guard"></a>reachable-guard | The functions that the root reaches are all in the selected module, under distinct names. | cone, lower |
| <a id="law-wide-sigs"></a>wide-sigs | No signature or call has an integer narrower than 32 bits. | attrs |
| <a id="law-inline-premise"></a>inline-premise | The first stage (`InlineGuard.runModule`) refines the module. Only the older `optimizeModule_refines` asks for it; `optimizeModule_refinesUp` does not, because the stage checks its own result. | opt |
| <a id="law-local-unique"></a>local-unique | After the unbox stages every reused cell has one owner. | opt |
| <a id="law-adm"></a>adm | The function is entered with a state that the ownership rules allow: owned cells are live with a positive count, borrowed ones have an owner. | ingest, opt, lower, heap, print |
| <a id="law-adm-pass"></a>adm-pass | The function is entered with a state that a theorem about one pass asks. `wpAdm`: the words in the variables and in the object fields of the heap are normalized (`EnvNorm`, `HeapNorm`). `inlineAdm`: that, and only the parameters have a value. `perceusAdm`: the heap is well formed (`HeapWF`), and no variable and no root points to an address that is not allocated yet. `unboxAdm`: `perceusAdm` and `wpAdm`. `entryAdm`: each parameter has a value, and the parameters declared as objects and the object fields of the heap hold objects. `startsFrom N`: also, the next free address of the heap is `N` or more. | opt |
| <a id="law-adm-objects"></a>adm-objects | The entry state of `adm`, and in addition the parameters declared `.obj` and the object fields of the heap hold objects. | opt |
| <a id="law-adm-ranges"></a>adm-ranges | The entry state of `adm`, and in addition each parameter has a value, and the parameters declared `.obj` and the object fields of the heap hold objects. | opt |
| <a id="law-adm-start"></a>adm-start | The function is entered with its parameters bound and nothing else. Those declared `.obj`, and the object fields of the heap, hold objects; words are normalized; the heap has no pointer to an address that was never allocated. | opt |
| <a id="law-adm-start-from"></a>adm-start-from | The entry state of `adm-start`, and in addition the entry allocation frontier is at least `N` (`N ≤ h.nextAddr`). So the objects that the runtime holds are older than the run. | ingest, opt, lower, heap, print |
| <a id="law-obs-closed"></a>obs-closed | What the caller observes does not depend on addresses or on garbage. | ingest, opt, par-install, lower, heap, print |
| <a id="law-obs-up"></a>obs-up | `ObsUp roots Q`: what the caller looks at in the result is kept when more becomes defined. If it accepts one result, it accepts each other one that shows at least the same values for the result and for the objects in `roots`. So it cannot ask for an address, for a cell that is not reachable, or that something is undefined. | ingest, opt, lower, heap, print |
| <a id="law-args-ll"></a>args-ll | The caller passes each scalar argument as the LLVM value of that word. | ingest, lower, print |
| <a id="law-args-norm"></a>args-norm | The caller passes words whose unused high bits are zero. | ingest, lower, print |
| <a id="law-mem-rel"></a>mem-rel | The bytes of memory at entry represent the heap of the model. | par-plan, par-install, heap, par-lower |
| <a id="law-shim-cell"></a>shim-cell | The pointer given to the runtime function is not null, and it is the aligned address of memory that is allocated and that the access stays inside. | heap |
| <a id="law-args-words"></a>args-words | Code outside the module that enters a function passes words of the types of its parameters. TRUSTED.md, "The entry into the module": no check compares it. | install |
| <a id="law-state-rel"></a>state-rel | The two runs start in heaps and environments that agree up to renaming, below the next free address. | par-install |
| <a id="law-code-computes"></a>code-computes | The marked declaration computes the plan. `markSum_sound` gives it for the declaration that `markSum` returns; no theorem joins the two for the module after the optimizer. | par-install |
| <a id="law-par-names"></a>par-names | The LLVM module has the made functions under their names. `threads_ok_checked` and `threads_ok_fold` get this from the check. | par-lower |
| <a id="law-par-given"></a>par-given | The threaded function is entered with its arguments and memory as the plan needs them. | par-plan, par-install, par-lower |
| <a id="law-start-address"></a>start-address | The table of addresses has the address at which the worker function starts. | par-plan, par-lower |
| <a id="law-word-high"></a>word-high | The word is below 2^63. | heap |
| <a id="law-array-fits"></a>array-fits | The array fits in memory. | mc-wrapper |
| <a id="law-well-formed"></a>well-formed | The LLVM module has only names and constants that the printer can write. Production does not test this. It tests that the text parses back, which is what is needed. | print |
| <a id="law-mc-bounds"></a>mc-bounds | The kernel is in bounds for these arguments. The entry around the kernel has a guard that gives this; a call of the bare kernel has none. | mc-compile, mc-call |
| <a id="law-mc-arm-fits"></a>mc-arm-fits | The bytes are an entry for the task. `check_fits` gives this from the checker, but no build runs the checker on arm64, only `arm64-code object` and `arm64-code check`, by hand. For one example the Lean kernel has run it (`entry_accepted`). | mc-entry, mc-call |
| <a id="law-mc-term"></a>mc-term | The function of the program equals the filter, map, sum or fold that the terms say. `Entry.Gate.acceptAll` lets the Lean kernel check this; no command calls it. | mc-call |
| <a id="law-mc-arm-entry-check"></a>mc-arm-entry-check | The checker accepts the bytes of the arm64 entry for the plan. No build runs it on arm64; `arm64-code object` and `arm64-code check` do, by hand. | mc-entry |
| <a id="law-mc-arm-image-check"></a>mc-arm-image-check | The checker accepts the linked file, as in `mc-image-check`, and the file is for arm64. No build runs it on arm64; `arm64-code check` does, by hand. | mc-call |
| <a id="law-mc-entry-check-arm"></a>mc-entry-check-arm | The checker accepts the bytes: first one addition for each move of the plan, then the entry. A plan that writes an array (`objectMoves`) has two: to the elements of the first array object and to the size field of the second. A plan that gives a word (`wordMoves`) has one. No build runs it on arm64; `arm64-code object` and `arm64-code check` do, by hand. | mc-call |
| <a id="law-mc-caller"></a>mc-caller | The caller does what the C convention asks, and what the entry asks beyond it. Both processors: the program counter is at the code or at the branch; arguments and return address are in their places. The inputs are readable and hold their bytes; the buffer, if there is one, is readable and writable and apart from the inputs, and on arm64 it holds no code. These conditions on inputs and buffer are always required where the premise states them unconditionally (including bare kernels and `WordCall`); otherwise at an arm64 entry when the guard holds for the arguments, independently of the feature word, and at an x86-64 entry when the guard holds and the feature word allows the kernel to run. At an entry: the feature word that the caller passes is true of the processor. arm64 also: the machine is running. x86-64 also: code and return address lie below 2^47; the stack pointer at the entry is below 2^47 and a multiple of 8; a `call` can write the return address. Whenever the conditions on inputs and buffer are required on x86-64: both lie below 2^47, and no other writer changes them during the call; the buffer has no byte twice and reaches neither the code nor the return address; the push of a `call` changes no input. The code that computes the feature word (`cpuWord_true`) has no guard, feature word, input or buffer; what is said above about addresses and stack is required for it too. For a bare kernel on x86-64 also: each core has the features that the code needs, and for code with vectors the operating system has switched on the AVX-512 state. In a theorem without a linked file also: the bytes of the code are in memory and can be run, on arm64 at a multiple of 4. | mc-compile, mc-entry, mc-word, mc-call |
| <a id="law-mc-heap"></a>mc-heap | The array and the empty array are in the heap of the model, and the second has room. What stands for an object in memory depends on the bytes of that object only (`Entry.World`). | mc-wrapper |
| <a id="law-mc-wrapper-call"></a>mc-wrapper-call | A call of the entry in LNIR0 is the call in the CPU model (`machineCall`): the compiled wrapper puts the arguments in the registers, and memory holds the heap of the model. | mc-wrapper |
| <a id="law-ordinary-code"></a>ordinary-code | The ordinary compiled code of the function computes the function. The wrapper calls it when the machine code does not run. | mc-wrapper |
| <a id="law-mc-total"></a>mc-total | Only one thread runs, no signal comes, and the code after the return ends. The start state is one of the model for ordinary user code (`Valid`, `Plain`). The numbers in the logic of the CPU model fit: the text that it speaks of is short (`X86.Demo.Setting.small`). | mc-compile, mc-call |
| <a id="law-mc-arm-program-check"></a>mc-arm-program-check | The checker of the linked file accepts, the file is for arm64, and a checker of the entry accepts. In `arm64:Entry.receipt_checked` the second one is any function that is handed over, and may accept everything; only `arm64:Entry.receipt_fits` takes `Entry.check` for it. No build runs them on arm64; `arm64-code check` does, by hand. | mc-link |
| <a id="law-mc-arm-answer"></a>mc-arm-answer | `arm64-code check` has an answer for this name, this linked file and these objects: the checkers of `mc-entry-check-arm` and `mc-arm-image-check` have accepted the bytes made for the plan of the name. No build runs the command. | mc-link, mc-call |
| <a id="law-mc-word-true"></a>mc-word-true | The feature word that the caller passes is true of the processor. For the word that the bytes of `cpu_feature_word` return, `x86:Entry.cpuWord_true` gives this; it needs `mc-cpu-valid` and `mc-caller` itself. `x86:Entry.feature_word_true` is only about the rule `wordOf` that makes the word. That the caller passes the word that was returned is not proved. | mc-wrapper |
| <a id="law-rt-emit-ok"></a>rt-emit-ok | `rtEmitOK`: selection keeps each function of the set `T`; the optimized body of each is in the fragment `rtCode` (words, objects, reference counts, allocation, join points, `cases`, calls of functions in `T` and of declared functions with exactly the types in the table `sig`); no function of the optimized module has a name of the table or one that begins with `lean_native_rt_`, and no two have the same name; and the module is emitted. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-counts-ok"></a>counts-ok | `countsOK`: for each function in the table `W`, the amounts of its `rcInc` and the bounds of the functions that it calls add up to at most its number in `W`, on every path and for all objects together. The check conservatively rejects positive-cost cycles, and it refuses a call of a declared function without a bound in `grow`. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-reads-ok"></a>reads-ok | `readsOK`: the functions in `W` read fields only of a variable that a `cases` or an allocation before shows to be a constructor object, and reuse no other. A function that reads a field of a parameter without a `cases` is refused. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-rt-rel"></a>rt-rel | What the relation `Rel` between heap and memory must give: [`wf`](runtime-laws.md#RtLawsOn.wf), [`inj`](runtime-laws.md#RtLawsOn.inj) in the register of runtime laws. `Rel` is a parameter of the theorem, and it is not defined for the objects of the C runtime. | heap |
| <a id="law-rt-start"></a>rt-start | The memory at entry represents the heap at entry, in the sense of `Rel`. | heap |
| <a id="law-args-rel"></a>args-rel | The caller passes each argument as the LLVM value of its type: a normalized word, or the pointer that the address map gives to the object. Each address among the arguments is below the next free one. | heap |
| <a id="law-rt-keeps"></a>rt-keeps | `Keeps`: the run of the **optimized** function has an invariant whose heaps are all in `Safe`, the set where the counts of LNIR0 and of C should say the same. Where a declared function has several results, the invariant may choose among them. `keeps_of_countsOK` proves it for `CountsAgree` from the premises of `pipeline_emit_llvm_rt_counts`; in `pipeline_emit_llvm_rt_from` it is a premise. | heap |
| <a id="law-rt-reads"></a>rt-reads | `ReadsCtors`: the run of the **optimized** function has an invariant under which it reads fields of constructor objects only, and reuses no other object. `reads_of_readsOK` proves it from the check `readsOK` and the law `rt-tags`; in `pipeline_emit_llvm_rt_from` it is a premise. | heap |
| <a id="law-counts-room"></a>counts-room | The heap at entry has room for the counts. `P` is a set of addresses below the next free one that contains `Pers`, the persistent objects whose cells do not have the mark `pers`. No argument and no object outside `P` points into `P`. `w + 1` is below 2^31. For the cells without the mark: each count is below 2^31, also with the bound `w` added if the cell is outside `P`, and it is at least 2 in `Pers`. The count of a marked cell is not limited. So with `Pers` and `P` empty a function may be given persistent objects, if their cells have the mark (`RtWitness.say_emitted_counts`). | heap |

### Given by: step

| Name | Statement | Edges |
|---|---|---|
| <a id="law-step"></a>step | The step itself gave this result. If it gives another, there is nothing to prove. For `arm64` and `arm64-plans` no build runs these steps: there the premise only says what a run has to give. | ingest, dataflow, install, par-plan, par-install, lower, heap, par-lower, attrs, print, mc-compile, mc-entry, mc-word, mc-call |
| <a id="law-mc-rule"></a>mc-rule | The plan comes as a `Rule`: together with a proof that its guard is enough and what its result is. Lean makes no rule without these proofs. `filterPlan` is the one for both processors; the package `arm64/plans` makes plans from terms and proves the same for them. | mc-entry, mc-link, mc-call |

### Given by: run

| Name | Statement | Edges |
|---|---|---|
| <a id="law-run"></a>run | Says which function, arguments and evaluation the statement is about. The evaluation ends: nothing is said about a run that does not. A run of LCNF that stores into an object that is not a constructor is no `LCNFEvalOn CtorObj`: nothing is said about it either. | ingest, dataflow, opt, install, cone, par-install, lower, heap, print, mc-entry, mc-link, mc-call, mc-wrapper |
| <a id="law-chosen"></a>chosen | A condition that the theorem leaves free: `Adm` at entry or `WF` on the module. The theorem holds for every one, also for the one that is always true, and who uses the theorem chooses. Or the condition `True`. | opt |
| <a id="law-fuel"></a>fuel | The evaluator gets enough steps. A fixed bound; it says nothing about the machine. | front, ingest, lower, heap, print, object |
| <a id="law-concrete"></a>concrete | Says which of the two cases the statement is about: a tagged word or a pointer. | heap |
| <a id="law-arrays-mem"></a>arrays-mem | Fixes where the bytes of each array lie in memory. The theorem holds for every such choice. | par-install |
| <a id="law-gives"></a>gives | Bound inside what the theorem gives: for all of these the result holds. | opt, par-plan, par-lower, mc-call |

## Definitions that describe a result

The premise check does not count what stands inside these definitions as an assumption, because they say what a theorem gives. The text of each definition is in `map.json` and is compared. A definition that this text uses is not followed.

- `LeanNative.Proofs.Lowering.ObjRel.HeapMem`: The bytes in memory represent the cells of the heap.
- `LeanNative.Proofs.Lowering.ObjRel.HeapMemS`: The same, with room around each cell and the 8-byte header.
- `LeanNative.Proofs.Passes.HeapRename.HeapWF`: Every cell lies below the next free address.
- `LeanNative.Proofs.Passes.HeapRename.CellsPos`: Every cell has a reference count of at least 1, and of at least 2 if it has the mark `pers`.
- `LeanNative.Proofs.Passes.Own.HeapShaped`: Every cell has the shape of its constructor.
- `LeanNative.Proofs.Passes.Own.ownAdm`: The state is one that the ownership rules allow.
- `LeanNative.Proofs.Passes.Own.callAdm`: A call state is one that the ownership rules allow.
- `LeanNative.Proofs.Passes.UnboxSim.unboxAdm`: The state is one that the unboxing stages allow.
- `LeanNative.Proofs.Passes.ValNorm.HeapNorm`: All words in the heap have zero high bits.
- `LeanNative.Proofs.Passes.ValNorm.EnvNorm`: All words in the environment have zero high bits.
- `LeanNative.Replace.Contracts`: The laws of the array functions; conclusion of `contracts_met`, which shows that they can be met.
- `LeanNative.Replace.Installed`: The function is the installed kernel.
- `ThreadRules.LL.Keeps`: What a run leaves unchanged in memory.
- `ThreadRules.Fold.Ok`: The plan of a fold is well formed.
- `image:Image.Loaded`: The memory is what the loader makes from the file.
- `image:Image.Installed`: The bytes of the code are in memory, nobody can write them, and each listed branch goes to them.
- `image:Image.Reaches`: The branch at this address goes to the code.
- `image:Image.Copied`: The function of the object file stands in memory, but for the places that the linker fills.
- `image:Image.From`: The branch comes from this function of this object file.
- `arm64:ArmLower.After`: State after the kernel: result, unchanged memory, saved registers.
- `arm64:Entry.Fits`: The bytes are an entry whose guard and kernels do the task.
- `arm64:Entry.Kernel`: The instructions do the task when the guard holds.
- `arm64:Entry.Ends`: The instructions end behind their last one, in a state with the result.
- `arm64:Entry.Returned`: State after the return to the caller.
- `arm64:Entry.Answer`: State after the call for `multiplesOf3`.
- `x86:X86Lower.After`: State after the kernel: result, unchanged memory, saved registers.
- `x86:Entry.Returned`: State after the return to the caller.
- `x86:Entry.Done`: State after the call at the branch.
- `x86:Entry.Answer`: State after the call for `multiplesOf3`.
- `x86:Entry.WordBack`: State after the feature word is made.
- `x86:Entry.FeatureWordTrue`: A set bit of the word means that the processor has the feature.
- `x86:Entry.machineCall`: The call of the entry in the CPU model, for a heap of LNIR0.
- `arm64-plans:Entry.ObjectAnswer`: State after the call on array objects: the second object is the result, or status 0 for 2^57 elements or more.
- `arm64-plans:Entry.WordAnswer`: State after the call: the result in the low bits of a register, memory unchanged.
- `LeanNative.Proofs.Continuity.RunsTo`: The emitted function runs from the given memory. For all large fuels it ends with a result that the last argument accepts, or it stops at a call from which the C function does not return. The calls for which it asks the oracle are recorded in order (`Makes`).
- `LeanNative.Proofs.Lowering.RtSim.Ends`: A block of the function runs to a result that is accepted, or stops as above. `runBlock` pairs the result of the evaluator with the calls for which it asks the oracle (`blockTrace`).
- `LeanNative.Proofs.Lowering.RtSim.Runs`: All calls have an answer and the result is accepted, or the run stops at its first call without an answer, and `Stops` holds of that call.
- `LeanNative.Proofs.Lowering.RtSim.Makes`: For all large fuels the run has this result and asks the oracle for exactly these calls, in this order, for every oracle that answers them in the same way. At the first of them without an answer it stops.
- `LeanNative.Proofs.Lowering.RtSim.Answered`: The oracle has an answer to each of the calls.
- `LeanNative.Proofs.Lowering.RtSim.StopsIn`: The last call is the first one without an answer, and `Stops` holds of it.
- `LeanNative.Proofs.Lowering.RtSim.Good`: The function returns a value that the LNIR0 result allows, and the memory after it represents the heap of that result.
- `LeanNative.Proofs.Lowering.RtSim.After`: The memory after represents the heap after, and each address that was given out before keeps its pointer.

## Assumptions, and what would remove them

If false: what can go wrong for a user. Effort: S is a change in one place with the theorem at hand, M needs a new theorem or checker over existing definitions, L needs a new semantics or a new proof of outside code. These are sizes, not times.

| Assumption | Where used | If false | Support today | Cheapest next step | Effort |
|---|---|---|---|---|---|
| <a id="trust-frontend"></a>**frontend**: The elaborator, with all macros and imported extensions, gives the declarations that the reader means. | Every route from a `.lean` file. | Wrong result, without a message. The kernel still checks the types, so a theorem about the declaration stays true of what was elaborated. | Lean itself. One program is compared with its kernel terms. | None that is cheap. State the property as a theorem about the declaration in the same file: then only the statement must be read. | L |
| <a id="trust-lcnf-means-source"></a>**lcnf-means-source**: The impure LCNF of a declaration computes what its kernel term says. | Every native function on every route. The replacement gate and the dataflow rewriting go around it for the body that they replace. | Wrong result, without a message. | Trust in Lean's compiler, as in every Lean program. One program has its LCNF fixed in a test. | For functions on machine words: decode the LCNF body to a kernel term, as `ParRecognise` and `KernelOffer` do for theirs, and let the kernel compare it with the source by `rfl`. Per program, no theorem about the LCNF compiler is needed. | M for straight-line words, L in general |
| <a id="trust-persistent-flag"></a>**persistent-flag**: Where Lean's compiler sets the flag `persistent` on an `inc` or `dec`, the value is a persistent object or a boxed scalar, and the heap of the model has the mark `pers` on that object. | `ingest` and `fold`: each function that has or reaches a flagged `inc` or `dec`. It is inside the premise that the source has a run: the rules for flagged operations ask for a persistent value. | The source has no run, so the theorem says nothing about the call. The C of `EmitC` leaves the operation out, which leaks the object or frees it too early; our code counts as if there were no flag (read, not proved). | Read in the toolchain, not proved and not tested: `ExplicitRC.withLetDecl` sets the flag for a variable that is bound to a constant, and a constant is persistent in C in one of three ways: the initializer of its module marks it (`EmitC.emitMarkPersistent`), it is static data with count 0 (`EmitC.emitGroundDecl`), or `lean_obj_once` marks it at the first read. | Let `ingest` check that each flagged variable is bound to a constant, and state as a law that the read of a constant returns a marked value. | S for the check, M for the law |
| <a id="trust-code-attributes"></a>**code-attributes**: `csimp` lemmas are used as they are stated (they are proved). An `implemented_by`, `extern` or `export` function equals the definition whose place it takes: no proof exists. | Inside `lcnf`. Most functions of `Nat`, `Array`, `String`, `ByteArray` in the core library. | Wrong result, without a message or crash: `implemented_by` can point to `unsafe` code. | No check compares the two functions. What can reach an `unsafe` definition, also through `implemented_by`, stays on stock C (`LCNFIngest.policyDecls`); that Lean's compiler brings in code only along the steps that this check follows is trusted. The replacement gate refuses such attributes in all that the replaced function reaches, and `BuildExe.whileCopies` a copy of a loop that one changes. | Let `build-exe` list in the receipt the `implemented_by` and `extern` names that the program reaches. This proves nothing, but makes the assumption finite and visible for each program. | S |
| <a id="trust-olean-source"></a>**olean-source**: The `.olean` file belongs to the source, and running the last LCNF passes again gives the compiler's result. | Route `olean`. | Wrong result, without a message, for an old or foreign file. | Time and header of the file. | Compare the LCNF from the `.olean` with the LCNF from the source in CI for the sample programs. | S |
| <a id="trust-program-conditions"></a>**program-conditions**: The program is in the part of the language for which the theorems hold. All these conditions are computable (`Bool`). `Measure.lean` computes most of them; `build-exe` does not. | `ingest`, `opt`, `cone`, `lower`, `heap`, `attrs`. | Nothing goes wrong by itself. The theorem does not apply, and the user is not told. | Evaluated in the kernel for `SipRound` and `inc64`, and by compiled code, on request, for the 24 programs: [Functions](#functions). | Widen the fragment of `ingest` ([Complete programs](#complete-programs) has what blocks). Report these conditions in `build-exe`; for this the definitions must move out of `Proofs/`. | M for the theorem, M for `build-exe` |
| <a id="trust-skipped-declarations"></a>**skipped-declarations**: A theorem about the list of all declarations also holds when the driver drops some of them and gives them to stock C. | `ingest`, `cone`. | Wrong result, without a message is possible only if a dropped function is treated as something else than an outside call. | `ingest`: proved for a function that reaches no dropped one (`ingest_sound_closed_world`). For one that does, `ingest_sound_part_world` has the statement as a premise. For the cone: `retained_lookup`, `reachable_refused`. | For the premise: nothing cheap. It says that stock C keeps the meaning of the dropped function, which is the edge `stock`. | L |
| <a id="trust-ingest-tables"></a>**ingest-tables**: The rows of the shared tables are right: type to machine type, primitive to operation, padding, names, signatures of callees and shims. | `ingest`. The validator reads the same tables, so it cannot find an error there. | Wrong result, without a message or crash (wrong layout). | `ingest_sound_closed_world` covers the rows that its fragment reaches, against `LCNFEvalOn CtorObj` and `ShimAgreeOn CtorObj`. The others: tests. | Derive the signature rows from the `@[extern]` declarations of the toolchain in a test, as `check_runtime_abi_sync.py` does for the C side. | S |
| <a id="trust-stage-one"></a>**stage-one**: The first optimizer stage keeps the meaning, and no reused cell is shared after the unbox stages. | One older theorem, `optimizeModule_refines`. | Nothing: `optimizeModule_refinesUp` needs neither, for any module. | The first stage checks its own result in each build and keeps the module when the check fails. This is proved to be enough. | Nothing to do; use `optimizeModule_refinesUp`. | S |
| <a id="trust-entry-values"></a>**entry-values**: Who calls a native function from outside gives values of the declared types, normalized words, live objects with positive counts, and memory that represents them. | The entry of every native function: from stock C, from a closure (`_boxed`), from the runtime. | Wrong result, without a message or crash. | C prototypes and the same calling convention on both sides. TRUSTED.md, "The entry into the module". | Compare for each function the C prototype in the stock text with the LLVM signature (word sizes) in `build-exe`; `validate_artifact.py` does it for one program. Ownership stays. | S for the types, L for ownership |
| <a id="trust-observation"></a>**observation**: What the caller looks at depends neither on addresses nor on dead cells. For `ObsUp` also: it does not ask that something is undefined. | `opt`, `lower`, `heap`, `print`, `ingest`, `par-install`. | A program that prints or compares addresses (`ptrAddrUnsafe`, `ptrEq`) can give another result. | Nothing for each program. | The lists of the rows `runtime-heap-blind` and `runtime-keeps-held`. | S |
| <a id="trust-runtime-heap-blind"></a>**runtime-heap-blind**: Outside functions that the program calls do not depend on addresses (`ExtRenameOn`) or on unreachable cells (`ExtDeadOn`), under every renaming. In other theorems: two postconditions of one call can be joined (`ExternDet`), and a call that is admitted has an outcome (`ExternSerial`). | `opt`, `par-install`. | For `get_stdout` and `get_stderr` the two laws are false, and for functions that look at addresses. Then the theorems with these laws say nothing about a program that calls one, so about any that prints. A wrong result needs code that uses the address; none is known. | [Known violations](#known-violations) lists the functions for which they are false. `Measure.lean` refuses these by name; the compiler has no such list. `RuntimeLawTests.lean` tests the laws on 493 compiled functions, without the results of the two stream functions. The model never uses an address twice; C does. | Use the theorems with `_from` (row `runtime-keeps-held`); the ownership theorem has no such form. Put the list in the compiler and write in the receipt whether the module calls one of the functions. | S for the list, L for a proof |
| <a id="trust-runtime-keeps-held"></a>**runtime-keeps-held**: The same two laws, only for renamings that keep all addresses below a number `N` (`ExtRenameFrom`, `ExtDeadOnFrom`). `N` is above each object that the runtime holds before the start. The module calls only functions of a set `A` for which this is assumed. | `opt`, `lower`, `heap`, `print`, `ingest`: the theorems with `_from` (`optimizeModule_refinesUpFrom` in `opt`). | These theorems say nothing about the module. No wrong output from this is known. | **Assumed for the C code of every function in `A`**, also for `get_stdout` and for `lean_native_rt_apply_*`, whose closure can run any function. Proved only for models (`withHeld_laws`). It is false for every `N` for a function that makes a number of an address (`addrWord_not_laws`) or compares a pointer that dangles (`addrEq_not_laws`): see [address-as-word](#violation-address-as-word), [dangling-compare](#violation-dangling-compare) and [address-in-a-closure](#violation-address-in-a-closure). [stream-address](#violation-stream-address) is no such case: it breaks the laws without `N`, and a model of it meets these two. `allowedFrom` in `Measure.lean` admits the functions of the table `RuntimeAbi` except six that unbox or compare, constants that exist before the start, closure calls, and compiled functions outside the module (`l_*`). The compiler has no such list, and that the table holds no further counterexample is not proved. | For `apply_*`, show the laws for every closure that can be reached, with all that it calls and holds; the names of direct calls are not enough, since a closure of `ptrAddrUnsafe` returns an address. The same for `l_*`. Build constants of `lean_obj_once` before the start, or give the laws a state. Then report `callsLawful` in `build-exe`. | L |
| <a id="trust-runtime-types"></a>**runtime-types**: An outside function returns, and stores, values of the types in its signature, with the unused high bits zero. | `ingest`, `opt`, `install`. | Wrong result, without a message or crash. | The signatures come from the `@[extern]` declarations. LCNFConform.lean and CallersProof.lean say that this is not proved. `RuntimeLawTests.lean` tests `ObjExt` on the compiled functions, and that the C type of each result has the width in the table. | For the shims of integers and booleans: read the range from the parsed bitcode, as `RuntimeShimLLVMProofs` does for some of them. | M |
| <a id="trust-runtime-ownership"></a>**runtime-ownership**: An outside function takes and leaves references as a table says, which gives for each argument: borrowed or owned. | `opt` (reuse of cells), `lower`, `heap`. | Crash, use after free, or a leak. | `ownership.json` has a table with 101 rows ([page](runtime-ownership.md)). **Each row is an assumption.** `ownership.py --check-source` compares it with the `@&` marks of the toolchain, the C text of the shims and `lean.h`; `--test` looks at counts in runs, for 124 of 143 object arguments. 67 functions have no row, among them `ctor_set` and `apply_*`. `TRUSTED.md` does not name the table. | Prove rows, from the parsed bitcode of a shim, as for `box` and `unbox`. For functions with a borrowed result the law needs another form. | L for the C code |
| <a id="trust-runtime-setters"></a>**runtime-setters**: The setters of scalar fields write exactly the field, and return unit ([`SetterSpec`](runtime-laws.md#SetterSpec)). | `opt`: two stages move initializers. | Wrong result, without a message. | The 64-bit setter is proved over a fixed LLVM text (`rt_llvm_ctor_set_get_uint64_roundtrip`). `RuntimeLawTests.lean` tests all four on the compiled functions. | Do the same for 8, 16 and 32 bits. | S |
| <a id="trust-runtime-arrays"></a>**runtime-arrays**: The runtime shims on arrays of immediate scalars allocate, read, write and report sizes as [`ArrayShimSpec`](runtime-laws.md#ArrayShimSpec) states. | `opt`: `unbox-scalar-array` and `bitpack-array`. | Wrong result, without a message, where a local array of immediate scalars is forwarded, coalesced or packed into a 64-bit word. | Two models meet all eleven clauses (`ArrayShim.arrayModel_spec`, `UnboxScalarArrayProofs.cFsetMixedExt_spec`), so they do not contradict each other. `RuntimeLawTests.lean` tests the compiled C functions, and `Wave10RepIsoTests` compiled programs. | Parse the bitcode of these shims and prove `ArrayShimSpec` in `execFn`, as for `box` and `unbox`. | M |
| <a id="trust-runtime-object-setter"></a>**runtime-object-setter**: The setter of object fields `lean_native_rt_ctor_set` stores exactly the one field, changes no count and returns unit, also when the stored pointer is no longer live ([`ObjSetterSpec`](runtime-laws.md#ObjSetterSpec)). `lean_native_rt_del_object` on a live object that is not persistent frees its cell and does nothing else ([`ObjDeleteSpec`](runtime-laws.md#ObjDeleteSpec)). For a module that the stage changes, the two laws on addresses are assumed also for the four functions that the new code calls: `lean_native_rt_ctor_set`, `is_scalar`, `uint64_of_nat` and `box`. | `opt`: `unpackLoops` fills with the setter the objects that it builds again, and leaves out the call that frees an object it never built. The theorems of `ingest`, `heap` and `print` that start before this stage (`lcnf_build_emit_llvm_sim_fn_from`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`) assume both too, inside `unpack-lawful`. | Wrong result, without a message, in a module that the stage changes. No other module needs it. | `RuntimeLawTests.lean` tests the setter on the compiled function, with the limits of index, tag and number of fields, and finds planted faults. It tests `del_object` on exclusive constructor cells. | Prove them over the LLVM text of the two functions, as `rt_llvm_ctor_set_get_uint64_roundtrip` does for the 64-bit scalar setter. | S |
| <a id="trust-runtime-nat"></a>**runtime-nat**: The shims on small `Nat`s and on sizes compute the numbers, below 2^63 ([`RangeShimSpec`](runtime-laws.md#RangeShimSpec), [`NatWordSpec`](runtime-laws.md#NatWordSpec), [`ShimAgreeOn`](runtime-laws.md#ShimAgreeOn)). | `opt`: `range-spec`, and `unpackLoops` where it does an operation on small `Nat`s without the call. | Wrong result, without a message, where one of the two stages changed the code. | The code in `lean.h` is short. `RuntimeLawTests.lean` tests the law on the compiled functions. | Parse the bitcode of these shims and prove the statement in `execFn`, as for `box` and `unbox`. | M |
| <a id="trust-constant-value"></a>**constant-value**: Outside code means the same in the two semantics; in particular the constant that stock C computes at the start is the value of its LCNF body. | `fold`, `ingest`. | Wrong result, without a message. | TRUSTED.md, "Constant reads". | Evaluate nothing new: list in the receipt the constants that were folded, and compare them once with a program that prints them (a test). | S |
| <a id="trust-closure-calls"></a>**closure-calls**: The call of a closure does in LNIR0 what the source semantics says, and when it returns, the result is an object and the heap has the declared types. | `ingest`. | Wrong result, without a message. | Both semantics take the meaning of the call as a parameter. The theorem only checks that ingestion passes the closure and the arguments, in order, to `lean_native_rt_apply_<n>`. Nothing connects the parameter to the code of the closure, not even when that is a function of the same program, and nothing makes it reject a call that does not return. | Give closures a meaning in both semantics: the call runs the function when the last argument arrives. For functions of the same program the two laws then become theorems. | L |
| <a id="trust-runtime-bytes"></a>**runtime-bytes**: The runtime functions do to the bytes what the heap model does to the cells, and the allocator has room. | `heap`: the theorems with `HeapMem`. For the two theorems about calls of the runtime see `runtime-calls`. | Crash, or a wrong result. | `parsed_obj_shims`: proved for a fixed LLVM text with a simple allocator, 8-byte fields, one thread. | Compare the fixed text with the bitcode that the build makes, function by function, for the seven shims in its list. | S for the comparison, L for the allocator |
| <a id="trust-reference-counts-threads"></a>**reference-counts-threads**: No object that native code counts is shared between threads in a way that the model does not have (`m_rc < 0`). | `heap`: programs with tasks. | Crash or wrong result. | TRUSTED.md says: not tested. | A test that sends an object through `Task` and native code that reuses cells. | S for the test, L for the model |
| <a id="trust-threads"></a>**threads**: `pthread_create` and `pthread_join` run each worker once; workers that overlap in time act as if they ran alone; there is memory for their cells. | Route `threads`. | Wrong result, without a message, or the end of the process. | TRUSTED.md lists six conditions. `threadsOk` tests what the generated code must do. | A model with interleaving, and a proof that workers without shared writes commute. | L |
| <a id="trust-threads-same-function"></a>**threads-same-function**: The marked function that the threaded module holds is still the function that computes the plan, after the optimizer. | `par-install`. | Wrong result, without a message. | `markSum_sound` before the optimizer, `threadsOk` after it. No theorem joins them for the whole module. | Join `markSum_sound` with `optimizeModule_refinesUp`. That theorem has no premise about inlining now, so what is left is that the marked function calls nothing outside, and the premises about the runtime. | M |
| <a id="trust-small-sizes"></a>**small-sizes**: Arrays are smaller than 2^64 bytes, and the words in the proof about boxing are below 2^63. | `par-plan`, `heap`. | Nothing on 64-bit machines: no such array exists. Larger words take the path that allocates, which is not in this theorem. | The address space. | A theorem for the path that allocates. | M |
| <a id="trust-replacement-handover"></a>**replacement-handover**: `kernel-install` gets the module of the same program whose theorem it checks. | Route `kernel`. | Wrong result, without a message: a proof about one program allows a change in another. | The receipt says `program_authenticated: false`. TRUSTED.md describes it under "Outside this file", without an entry for `Driver/KernelRoute.lean` and `Driver/KernelOffer.lean`. `report.py` pins the whole tree, so a change of them is seen; no gate asks for a review of it. | In `kernel-install`, make the LNIR0 of the replaced function again from the hashed `.olean` and compare it with the one handed over. For the entry in TRUSTED.md: the owner must decide, it is text for reviewers. | M |
| <a id="trust-replacement-gate"></a>**replacement-gate**: The checks around the Lean kernel in `ReplaceGate.accept` are right: which constants are read, which axioms are allowed, which attributes are looked at. | Route `kernel`. | Wrong result, without a message. | The Lean kernel checks the proof again. Tests; the suite of attacks is not in CI. | Put the suite of attacks in CI; the owner must do it, since it changes `.github`. A second kernel for the constants that `accept` rebuilds would be a larger step. | M |
| <a id="trust-stock-c"></a>**stock-c**: `emitC` is right, the bodies of native functions are cut out of its text exactly, and both sides agree on signature, ownership and constants. | All routes but `lnir`. | Wrong result, without a message, crash, or an error of clang. | `nm`: `stock.o` defines no native symbol, and the native object has each one (with ThinLTO that is seen in the machine code beside the bitcode, not in the code that the link makes from the bitcode). One program has more checks in CI. | Compare prototypes, see `entry-values`. | S |
| <a id="trust-lnir-start"></a>**lnir-start**: A program that lowers whole needs no initializer of its module. | Route `lnir`. | Constant not set: crash or wrong result. | The route refuses programs with outside signatures or constants that it must read. | A theorem that a module accepted by the branch `.lnir` reads no `__lnir_const_` symbol. | S |
| <a id="trust-clang"></a>**clang**: clang gives the LLVM text the meaning of `execFn`, and keeps it in machine code. | All routes that make a file. | Wrong result, without a message. | clang is used by many. Two functions of one program: the bytes are decoded and proved, with `--lto=off`. | For functions of one block on machine words: decode the bytes of `lnir.o` and compare, per build. `X86TranslationValidation` has a decoder for a few instructions. | L |
| <a id="trust-tail-stack"></a>**tail-stack**: A recursive cycle of calls marked `musttail` does not cause unbounded stack growth. | Every native function that calls itself in tail position. | A deep recursion overflows the stack where stock Lean runs in constant stack. The result is not wrong; the program ends. | LLVM guarantees it. Proved: which calls carry the word (`lowerDeclToFn_musttail`), that call and function have the same ABI attributes unless the name starts with `llvm.` (`selfTail_attrs`), and that the lowering makes no `alloca` (`lowerDeclToFn_no_alloca`). Our semantics (`LLVMAst.Eval`) has no stack, so no theorem speaks about stack use. Not proved: a stack slot of an inlined runtime C function is dead when that function returns. `TailCallTests.lean` runs recursions of ten million steps on x86-64 with an 8 MB stack, and looks for calls left at `-O0` on x86-64 and ARM64. LLVM 18's RISC-V backend can reject a surviving `musttail` call when arguments are passed on the stack: seen at `-O0` with nine `i64` arguments on `riscv64` and five on `riscv32`. | Lower such a call to a jump to the entry block. This changes the number of steps in the theorems about emitted code. | M |
| <a id="trust-lto"></a>**lto**: The bitcode half that LLD links is the same program as the machine-code half that the checks read. | Route `hybrid` where ThinLTO is on. | Wrong result, without a message, and the checks with `nm` would not see it. | Both halves come from one run of clang. A test looks at sizes and symbols of the result. | Read the bitcode symbols with `llvm-nm` too, and look for the native functions in the finished file. | S |
| <a id="trust-linker"></a>**linker**: In the finished file each call reaches the function of the emitted object. | All routes that make a file. | Wrong result, without a message. | No build looks at the finished file. In CI, `validate_artifact.py` does it for one program with `--lto=off`, and `first-kernel/check.py` for some replaced loops. | After the link, compare the bytes of each native function in the file with those in `lnir.o`, relocations masked. Possible without ThinLTO. | M |
| <a id="trust-machine"></a>**machine**: The loader, the dynamic libraries, the system and the processor work; memory and stack are enough. | Every run. | Any. | As for every program. `--cpu` makes some files that need a newer processor. | None. | L |
| <a id="trust-models"></a>**models**: The models themselves mean what they are read as: `LCNFEval` is how LCNF runs, `execFn` is how LLVM runs. | All theorems. | The theorems are true and say nothing about the program. | `execFn`: a bridge to a second LLVM semantics (`verification/lean-mlir-bridge`) for a part. `LCNFEval`: nothing outside this project. | Run `LCNFEval` and the compiled program on the same inputs, for generated programs. | M |
| <a id="trust-mc-unused"></a>**mc-unused**: The machine-code route is part of a program that `lean-native` builds. | Route `machine-code`. | Nothing goes wrong. The theorems are true and are about no program that `build-exe` makes. | False today: no command of `lean-native` calls `x86-entry`, `arm64-code` or `image`, and CI does not build the packages. | image/BUILD-EXE.md lists what is missing. The first step is a CI job that builds the packages and runs `--check-premises` on them; the owner must add it. | S for the job, L for the route |
| <a id="trust-mc-loader"></a>**mc-loader**: The loader makes the memory that `Image.Loaded` describes, and the CPU model sees these bytes. | `mc-load`, `mc-call`. | Wrong result, without a message or crash. | `image/test/link.sh` compares a few running programs with their file. | No cheap step: the loader is outside. A check at the start of the program could compare the bytes in memory with a digest. | M |
| <a id="trust-mc-callers"></a>**mc-callers**: Who calls the entry keeps the C convention and passes a feature word that is true of the processor, and the compiled wrapper makes the call that the CPU model describes. The runtime functions that the wrapper calls do what the model says. | `mc-call`, `mc-wrapper`. | Wrong result, without a message or crash. | The wrapper is LNIR0, so clang and the edges `lower` to `object` stand between. Tests with C callers. | Decode the bytes of the wrapper in the linked file and check them, as is done for the entry. | L |
| <a id="trust-mc-arm-check"></a>**mc-arm-check**: The entry for arm64 has passed its checker in the program at hand, and the function there is the one of the plan. | `mc-entry`, `mc-link`, `mc-call` on arm64. | Wrong result, without a message or crash, if other bytes were linked. | For the example, a theorem. For another program, `arm64-code check` runs both checkers if a person calls it; no build does. That the function is the one of the plan is a premise. | Let the build call `arm64-code check` after the link and refuse the program without an answer, and let the Lean kernel check the equation for the function (`Entry.Gate.acceptAll`). | M |
| <a id="trust-mc-processor"></a>**mc-processor**: The processor does what the CPU models say, and tells the truth about its features. | `mc-cpu`, `mc-word`. | Wrong result, without a message or crash. | Each form of instruction was compared with a processor (`coverage/`, `difftest/`), by hand. For x86-64: 276 forms, on processors of one maker and one generation (Zen 5), all with AVX-512, all under a hypervisor. For arm64: 188 forms on two cores of one machine. CI checks that the logs fit the present files, not that they are honest. | Run the same comparison on an Intel processor and on an older AMD one. | M |
| <a id="trust-runtime-calls"></a>**runtime-calls**: The functions of the runtime that emitted code calls do to the bytes what LNIR0 does to the heap ([`RtLaws`](runtime-laws.md#RtLawsOn)), for one relation `Rel` between heap and memory that also holds at entry. | `heap`: `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts`. | Crash, or a wrong result. | **Assumed.** The laws were compared with `lean.h` and `lean_native_rt.c` by reading. They are proved only for models made in Lean. One of these, `joint`, meets them together with the laws that the stages assume (`Joint.joint_together`), so the premises do not contradict each other; that says nothing about C. No relation `Rel` is defined for the objects of the C runtime, so nobody has shown that one exists. The register names the cases that `Rel` or a check has to exclude. | Define `Rel` for the objects of `lean.h`, and prove the laws of the small functions from the parsed bitcode, as `parsed_obj_shims` does for a fixed text. The law of the other declared functions (`rt-ext`) stays. | L |
| <a id="trust-counts-agree"></a>**counts-agree**: In the run of the optimized function no count of a cell without the mark `pers` reaches 2^31, and no persistent object without the mark loses its second reference in the model (`CountsAgree`). That LNIR0 and C count alike in such heaps is a part of `runtime-calls`. | `heap`: functions that call the runtime. | The theorems say nothing about the run. C never frees such objects. No wrong output from this is known. | `countsOK` decides a bound, and `keeps_of_countsOK` proves the condition from it, if the heap at entry has room, each persistent object that is reached has the mark, and the declared functions respect their bounds (`rt-raises`). **These bounds are read in the C code, not proved.** [Functions](#functions) says how many pass. The check refuses a cycle with a positive cost; `loop_leaves` shows a loop for which no room at entry is enough. | For loops that give back what they take: a check that also counts `rcDec`. For other loops: a semantics of LNIR0 in which a count can stop at a limit, or a bound from the size of the data. | L |
| <a id="trust-object-kinds"></a>**object-kinds**: Compiled code reads fields of constructor objects only, and reuses no other object. LNIR0 has one type for all objects, so its code does not say this. | `heap`: functions that call the runtime. | Wrong result or crash: the first word of an array would be read as an object. | `readsOK` decides it where a `cases` or an allocation comes before the read. [Functions](#functions) says how many pass. For the others we expect it from the types of the Lean source, but no theorem shows it. | Carry the types of the source, or the kind of each parameter, into LNIR0, or into a certificate that a checker reads. | M |

## Where a document says something else than the code

| Document | It says | The code or theorem gives |
|---|---|---|
| `docs/ARCHITECTURE.md, section 2.1` | The hybrid backend delegates "via `objcopy --weaken-symbols`". | No `objcopy` is called. `stripOverriddenCDefs` cuts the C text, and `machineSymbols` looks at the result with `nm`. |
| `docs/ARCHITECTURE.md, section 2.1` | "Verified `LCNF → LNIR0 → LLVMAst` native pipeline". | Conditional theorems. No build tests their conditions. |
| `LeanNative/Driver/Main.lean, usage text` | "Formally Verified Lean 4 Compiler". | See the classes above. |
| `receipt of `build-exe`, `proved_decls` and `fully_proved_closure`` | Functions are "proved". | In `hybrid`, each native function gets `proved := true`. It means that the module lowered and its text parses back. The README of this directory says so too. |
| `README.md, "What is proven"` | The ingestion and the default passes preserve "evaluation outputs on terminating runs". | `ingest_sound_closed_world` and the `optimizeModule` theorems have premises: laws of the runtime, conditions on the program, conditions at entry. The sentence names none, except "supported". |
| `README.md, "What is proven"` | "Splitting a recognized `UInt64` sum-of-squares loop" returns the sequential sum. | Older than the code, which also accepts other sums and folds. The theorems have the premises of `par-install` and `par-lower`. |
| `docs/rv32-refinement-graph.md, "Source to LLVM"` | "The semantic ingest theorem is on a separate PR"; PR 228 is "open, draft, unmerged". | `ingest_sound_final` is in the tree, in `Proofs/Ingest/IngestSoundFinal.lean`. |
| `verification/continuity/README.md, "Remaining discontinuities"` | "`ingest` is `L1` syntactic uniqueness only". | `report.py` cites the semantic theorems for it. For the program `SipRound` the statement is right. |
| `verification/continuity/README.md, L3` | "Compositionally verified production path with discharged preconditions". | True for `SipRound`. Of the theorems that `opt` cites, `optimizeModule_modRefinesOn_own` leaves out every module in which a loop pass changes something, and `optimizeModule_modRefinesOn_own_ranges` assumes the laws of the runtime functions that these passes put in. |
| `verification/continuity/README.md, L4` | "Validated final executable artifact". | For one program with `--lto=off`. Where ThinLTO is on, which is the default for `hybrid`, no such check exists. |
| `TRUSTED.md, "Replacement gate"` | "One assumption: the replacement is right." | The same entry then lists more: the handover, the entry into the module, `find`, outside functions, the list `quiet`. |
| `LeanNative/Driver/ArtifactCache.lean, comments` | "Zero-TCB" cache. | The threaded route compares cached text with a fresh result, which needs no trust in the cache; but it trusts the comparison and the file system in between. No theorem is about it. |
| ``emit-llvm --arch=<name>`` | Emits for the named processor. | An unknown name is taken as the processor of this machine, without a message. |
| `verification/machine-code/x86-64/entry/lakefile.toml` | "The program that `lean-native build-exe` calls: `offer` before the link, `check` after it". | No command of `lean-native` calls it. |
| `verification/machine-code/x86-64/entry/Main.lean` | "the part of `lean-native build-exe` that needs the CPU model". | The same. |


## Appendix: where the conditions stop

For the repair of the checks; no number here counts a theorem. "Own body" is the local check alone. For `ingest` it is `declInFragB`, `simFragW`, `CalleesCovered`, `declCallsOK` and the mark `unsafe`; `ingest_sound_closed_world` asks `closedPartOKW` of the function with all it reaches in the source graph, which also compares the lowered code. For `rtEmitOK` it is `rtCode` of the optimized body.

| Condition, native functions (size) | own body passes | it and all it reaches pass |
|---|---|---|
| `ingest_sound_closed_world` | 735 (8238) | 685 (8005) |
| `rtEmitOK` | 682 (7759) | 640 (7274) |

| What fails for `ingest` in the body or in a function that it reaches | Native functions (size) | of these, own body passes | Programs |
|---|---|---|---|
| a construct outside the fragment (`declInFragB`); code that `ingest` refuses because of `unsafe` | 1 (1) | 1 (1) | json_parse |
| code that `ingest` refuses because of `unsafe` | 21 (111) | 21 (111) | bst_insert, calculator, exceptions, graph_bfs, json_parse, knapsack, merge_sort, rle, utf8_decode |
| code that `ingest` refuses because of `unsafe`; a construct outside the fragment (`declInFragB`) | 4 (33) | 4 (33) | json_parse |
| a construct without a rule (`simFragW`); a construct outside the fragment (`declInFragB`); a callee without an entry (`CalleesCovered`); a call that does not fit its callee (`declCallsOK`) | 24 (88) | 24 (88) | kmeans |

The 12 native functions of words alone have 2 names: `l_next` in 11 programs, `l_isDigit` in 1 programs.

By construct, from `MeasureIngestBlockers.lean`. A construct counts if the checks of the fragment fail with it and all others taken out; where they fail for another reason too, it counts if it is in the body. "Nothing else is in the way" is an optimistic bound for what a rule for it alone would add: it supposes that the code is then lowered and validated and that the theorem can still be proved.

Measured at commit `d4d6ed4ce092` on 2027-01-02.

| What keeps a native function out of `ingest` | own body has it (size) | it or a function that it reaches has it | nothing else is in the way |
|---|---|---|---|
| call of a closure outside the rule for it | 0 (0) | 0 (0) | 0 (0) |
| closure made | 0 (0) | 0 (0) | 0 (0) |
| string literal | 0 (0) | 0 (0) | 0 (0) |
| Nat literal from 2^31 | 0 (0) | 0 (0) | 0 (0) |
| del | 0 (0) | 0 (0) | 0 (0) |
| reset or reuse | 0 (0) | 0 (0) | 0 (0) |
| dec by more than one, or checked with known fields | 0 (0) | 0 (0) | 0 (0) |
| code that ingest refuses because of `unsafe` | 0 (0) | 26 (145) | 26 (145) |
| in the fragment, but not lowered | 0 (0) | 0 (0) | 0 (0) |
| another reason |  | 24 (88) | 24 (88) |

- String literal: no native body can have one, because `ingest` itself refuses it and the body stays in stock C. The row can only count native functions that reach such a body. Constants without parameters, where a string can also stand, are left out by the script. How many bodies in stock C have a string literal is not measured.
- World parameter and `inc` of a persistent object: no row, because the fragment admits both (`worldParamsVoid`, `simFragW`, `inFragAux`; `inc` not on the result of a `reset`). How many functions have them is no longer measured.
- `del`: the fragment admits it except on the result of a `reset`; the row counts what is still refused.
- The older numbers for these four (string literal 111, world parameter 106, persistent `inc` 80, of 473 functions in the source graph of `main`; `del` 18) were made on 2026-12-27 by a script that is not in the repository. They count another set of functions and cannot be compared with this table.

The lists of refused names in the two scripts differ. Both refuse `unbox`, `unbox_uint32`, `ptr_eq`, `st_ref_ptr_eq`. `Measure.lean` also refuses `string_dec_eq`, `sarray_dec_eq`. There the pointers are compared before the objects are read; no counterexample is known, and the refusal is a precaution. `Measure.lean` also refuses a constant that `lean_obj_once` builds and a name that `RuntimeAbi` does not have. `MeasureRuntimeCalls.lean` does not, so its `callsLawful` lets through constants for which the laws are false. The rows named "later edges" use the condition of `Measure.lean`.
