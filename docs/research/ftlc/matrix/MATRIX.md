# Coverage matrix, FTLC against LLVM, GCC, Cranelift, Go and lean-native

Made by `check_matrix.py` from `rows.py`; do not edit by hand. Three kinds of cell. *Found*: the first line that matches
the pattern of the cell at the pinned revision; the patterns are written to hit the transformation itself, and every such
line was read once more by hand on 2026-12-27. *None found*: the search that was rerun. *Run*: one cell, I8 for FTLC, rests
on a test only; it has no line and no search. A found line shows that the code is there, not
that it fires on a given program. "None found" means this search in these folders, not a proof of absence. Upstream was
fetched in part: LLVM `llvm/lib/{Transforms,Analysis,CodeGen,Passes,Target/X86}`, GCC `gcc/*` and `config/i386`, Go
`src/cmd/compile/internal`, Wasmtime `cranelift/`. Paths are relative to: FTLC `src/ir`, LLVM `llvm/lib`, GCC `gcc`.

lean-native cells: **default** = runs in a normal `build-exe`; **behind a flag**; **not wired** = in the tree, no normal
build calls it; **branch only** = file of an open pull request, named by commit id; **part**; **none**. "LLVM after us" says whether LLVM does the work on
our lowered text, or what hides it. Marks [run Rn] refer to `RESULT.md`, [run F2] to `../loops/RESULT.md`; all other
statements are read from the code. Rows marked *F1 and F2* or *F2* contain the second review; "more places" are its
references and those of the lean-native cells, each checked: the file and the line exist and the expected word stands within 3 lines.

### V1 Constant folding and algebraic rules on one word

| | |
|---|---|
| FTLC | `simplify.cpp:1441` |
| LLVM | `Transforms/InstCombine/InstructionCombining.cpp:6303` |
| GCC | `match.pd:218` |
| Cranelift | `codegen/src/opts/arithmetic.isle:8` |
| Go | `ssa/_gen/generic.rules:84` |
| lean-native | **default** `LeanNative/Transform/WordPeephole.lean:90`. LLVM after us: yes, for words; it cannot simplify through box, unbox and `Nat` calls |

### V2 Common subexpressions, value numbering

| | |
|---|---|
| FTLC | `lvn.cpp:302` |
| LLVM | `Transforms/Scalar/GVN.cpp:1194` |
| GCC | `tree-ssa-sccvn.cc:9060` |
| Cranelift | `codegen/src/egraph/mod.rs:318` |
| Go | `ssacompile/cse.go:21` |
| lean-native | **not wired** `LeanNative/Transform/DagLand.lean:318` proposes the shorter graph, `CongruenceDag.lean` checks each step; only by `lean-native optimize`; more places: `LeanNative/Transform/DagLand.lean:260`, `LeanNative/Transform/CongruenceDag.lean:245`. LLVM after us: yes for words and loads; not across an opaque runtime call that may write (range bounds are reloaded every turn [run R25]) |

### V3 Partial redundancy elimination

| | |
|---|---|
| FTLC | none found (`partial.?redundan\|\bpre_insert\b`) |
| LLVM | `Transforms/Scalar/GVN.cpp:4132` |
| GCC | `tree-ssa-pre.cc:3596` |
| Cranelift | none found (`partial.?redundan`) |
| Go | none found (`partial.?redundan`) |
| lean-native | **none** (`partial.?redundan\|PartialRedund`). LLVM after us: yes for words |

### V4 Reassociation of sums and products

*F1 and F2: F2 kept for Cranelift, a clearer place.*

| | |
|---|---|
| FTLC | `reassoc.cpp:136`; more places: `reassoc.cpp:13,15,31` |
| LLVM | `Transforms/Scalar/Reassociate.cpp:2733`; more places: `Passes/PassBuilderPipelines.cpp:400,571` |
| GCC | `tree-ssa-reassoc.cc:7089`; more places: `passes.def:269,359` |
| Cranelift | part: `codegen/src/opts/cprop.isle:179` rules for constants; more places: `codegen/src/opts/cprop.isle:187,246` |
| Go | part: `ssa/_gen/generic.rules:1252` rules for constants; more places: `ssa/_gen/generic.rules:1255` |
| lean-native | **default** `LeanNative/Transform/WordPeephole.lean:98` `(x+c1)+c2` and masks only; more places: `LeanNative/Transform/WordPeephole.lean:280`. LLVM after us: yes for words |

### V5 Known bits and demanded bits

| | |
|---|---|
| FTLC | `simplify.cpp:803` |
| LLVM | `Transforms/InstCombine/InstCombineSimplifyDemanded.cpp:230` |
| GCC | `tree-ssa-ccp.cc:1496` |
| Cranelift | none found (`known_?bits\|demanded`: 3 files hit, use the word for wanted flags) |
| Go | `ssa/known_bits.go:16` |
| lean-native | **not wired** `LeanNative/Analysis/AiPcc.lean:118` analysis only (rules for and, or, xor, shifts, sum); no pass uses the result. LLVM after us: yes for words, not for `Nat` values behind a tag |

### V6 Interval ranges that remove tests

| | |
|---|---|
| FTLC | `ranges.cpp:100` |
| LLVM | `Transforms/Scalar/CorrelatedValuePropagation.cpp:361` |
| GCC | `tree-vrp.cc:1097` |
| Cranelift | none found (`value_range\|range_analysis\|interval`: 2 files hit, are sets of types, bit patterns of immediates and a comment in lowering, not a range analysis) |
| Go | `ssacompile/prove.go:1231` |
| lean-native | **not wired** `LeanNative/Analysis/AiPccJoin.lean:86` decides a guard from known bits, `ana` then drops the guard; not imported by the driver; more places: `LeanNative/Analysis/AiPccJoin.lean:110`. LLVM after us: yes for words; the test `i < a.size` stays when the bound was read before an opaque call [run R25] |

### V7 Order facts between two values (a<b, b<c)

| | |
|---|---|
| FTLC | `jumpthread.cpp:143` sets of less, equal, greater |
| LLVM | `Transforms/Scalar/ConstraintElimination.cpp:2765` |
| GCC | `value-relation.cc:133` |
| Cranelift | none found (`transitiv`: 4 files hit, are about unique uses and predecessors, no order facts) |
| Go | `ssa/poset.go:921` |
| lean-native | **none** (`poset\|orderSet\|ConstraintElim`). LLVM after us: in part: clang 23 kept `b < a` after `not a < b` and `a != b` [run R26] |

### V8 Division by a constant

| | |
|---|---|
| FTLC | `simplify.cpp:2675` |
| LLVM | `CodeGen/SelectionDAG/TargetLowering.cpp:7297` |
| GCC | `expmed.cc:3991` |
| Cranelift | `codegen/src/opts/div_const.rs:87` |
| Go | `ssa/magic.go:282` |
| lean-native | **default** `LeanNative/Transform/WordPeephole.lean:131` powers of two only. LLVM after us: yes |

### V9 Division by a loop constant through a reciprocal

| | |
|---|---|
| FTLC | `constants.cpp:492` 32 bits |
| LLVM | none found (`reciprocal.*(invariant\|loop)\|(invariant\|loop).*reciprocal`: 1 files hit, are for floating point) |
| GCC | part: `tree-ssa-math-opts.cc:756` floating point only |
| Cranelift | none found (`reciprocal`: 1 files hit, are floating point estimate instructions) |
| Go | none found (`reciprocal`: 7 files hit, are the constant-divisor rules) |
| lean-native | **none** (`reciprocal\|invariantDiv`). LLVM after us: no: the division stays in the loop [run R27] |

### V10 Remainder tests by multiplication (x % c == 0)

| | |
|---|---|
| FTLC | `simplify.cpp:1547` |
| LLVM | `CodeGen/SelectionDAG/TargetLowering.cpp:7610` |
| GCC | `match.pd:8736` |
| Cranelift | none found (`mod_inv\|modular inverse\|divisib`) |
| Go | `ssa/_gen/divisible.rules:30` |
| lean-native | **none** (`modInv\|divisib`). LLVM after us: yes |

### V11 Narrowing and widening of integer arithmetic

| | |
|---|---|
| FTLC | `extend.cpp:581` |
| LLVM | `Transforms/AggressiveInstCombine/TruncInstCombine.cpp:580` |
| GCC | `match.pd:11142` |
| Cranelift | part: `codegen/src/opts/extends.isle:2` rules |
| Go | part: `ssa/_gen/generic.rules:790` rules |
| lean-native | **none** (`narrowArith\|truncCombine`). LLVM after us: yes for words |

### V12 Byte swap and permutation, joined byte loads

| | |
|---|---|
| FTLC | `simplify.cpp:433` |
| LLVM | `Transforms/InstCombine/InstCombineAndOrXor.cpp:3009` |
| GCC | `gimple-ssa-store-merging.cc:1244` |
| Cranelift | part: `codegen/src/opts/bitops.isle:170` rules |
| Go | `ssacompile/memcombine.go:22` |
| lean-native | **none** (`bswap\|byteSwap`). LLVM after us: yes if the bytes are read as plain loads; the panic branch of `b[i]!` hides the group |

### V13 Magic tables and small functions as tables

| | |
|---|---|
| FTLC | `constants.cpp:1794` |
| LLVM | part: `Transforms/Utils/SimplifyCFG.cpp:6795` from a switch |
| GCC | `tree-switch-conversion.cc:1081` |
| Cranelift | none found (`lookup_table\|switch.*table.*constant`) |
| Go | `walk/switch.go:378` from a switch |
| lean-native | **none** (`lookupTable\|valueTable\|byteTable`). LLVM after us: no for 12 compares on a byte: the tests stay [run R28] |

### V14 Floating point rules under exactness

| | |
|---|---|
| FTLC | `narrow.cpp:275` |
| LLVM | `Transforms/InstCombine/InstCombineAddSub.cpp:2143` |
| GCC | `match.pd:229` |
| Cranelift | part: `codegen/src/opts/arithmetic.isle:197` few rules; constants in `opts/cprop.isle` |
| Go | part: `ssa/_gen/generic.rules:142` constants |
| lean-native | **none** (`floatFold\|f64\.add.*rewrite`). LLVM after us: yes, without fast-math |

### V15 Floating point arithmetic in the narrower type

*F2: taken from F2; V11 stays for integers, where F2 names `narrow_low_half_arith` only.*

| | |
|---|---|
| FTLC | `narrow.cpp:372`; more places: `narrow.cpp:299` |
| LLVM | `Transforms/InstCombine/InstCombineCasts.cpp:2305`; more places: `Passes/PassBuilderPipelines.cpp:1499` |
| GCC | `match.pd:11142`; more places: `match.pd:10863,11138` |
| Cranelift | none found (`fdemote\|fpromote`) |
| Go | part: `ssa/_gen/generic.rules:1388` square root only |
| lean-native | **none** (`fptrunc\|narrowFloat`); more places: `LeanNative/IR/LCNFIngest.lean:131`. LLVM after us: yes, but through `stock.c`: our ingestion refuses floats; small C loop vectorised by all three C compilers [run F2] |

### C1 Jump threading: a test decided on an edge

| | |
|---|---|
| FTLC | `jumpthread.cpp:508` |
| LLVM | `Transforms/Scalar/JumpThreading.cpp:265` |
| GCC | `tree-ssa-threadbackward.cc:584` |
| Cranelift | none found (`jump.?thread`: 1 files hit,  a comment at inline.rs:1206 says there is none) |
| Go | part: `ssacompile/shortcircuit.go:17` boolean phi only |
| lean-native | **default** `LeanNative/Transform/InlineCases.lean:121` case of a known constructor or literal. LLVM after us: yes for words; not for a tag of an object after a call |

### C2 Dominating test removes a later test

| | |
|---|---|
| FTLC | `branches.cpp:336` |
| LLVM | `Transforms/Utils/SimplifyCFG.cpp:8751` |
| GCC | `tree-ssa-dom.cc:2136` |
| Cranelift | none found (`implied.?cond\|redundant.?(test\|branch\|compar)\|dominating.?(cond\|branch\|test)`: equal values are shared along the dominator tree (row V2), tests are not removed) |
| Go | `ssacompile/prove.go:1854` |
| lean-native | **none** (`dominatedTest\|impliedCondition`). LLVM after us: yes for words |

### C3 If-conversion to select

*F1 and F2: same finding; F2 adds places.*

| | |
|---|---|
| FTLC | `ifconvert.cpp:299`; more places: `ifconvert.cpp:21,113,599,723` |
| LLVM | `Transforms/Utils/SimplifyCFG.cpp:3807`; more places: `Transforms/Vectorize/VPlanPredicator.cpp:1` |
| GCC | `ifcvt.cc:5038`; more places: `passes.def:101,321,487` |
| Cranelift | none found (`if.?conver`); more places: `codegen/src/opts/selects.isle:1` |
| Go | `ssacompile/branchelim.go:27`; more places: `ssacompile/phiopt.go:34` |
| lean-native | **none** (`ifConvert\|ifConversion`). LLVM after us: yes for words |

### C4 Chains of equality tests to mask or range

| | |
|---|---|
| FTLC | `condchain.cpp:68` |
| LLVM | `Transforms/Utils/SimplifyCFG.cpp:5372` |
| GCC | `tree-ssa-reassoc.cc:4065` |
| Cranelift | none found (`range_test\|equality.chain`) |
| Go | part: `ssacompile/fuse_comparisons.go:16` neighbouring tests |
| lean-native | **none** (`equalityChain\|rangeTest`). LLVM after us: yes; five vowels become one mask and three compares [run R26] |

### C5 Switch formation and lowering

| | |
|---|---|
| FTLC | `switch.cpp:324` |
| LLVM | `CodeGen/SwitchLoweringUtils.cpp:64` |
| GCC | `tree-switch-conversion.cc:1546` |
| Cranelift | `codegen/src/isa/x64/lower.isle:4223` |
| Go | `walk/switch.go:301` |
| lean-native | **none** (`switch i(8\|32\|64)\|\.switch`: 4 files hit, are the syntax, its printer, parser and checks; the lowering never writes it). LLVM after us: yes: it forms the switch from our `icmp` chain |

### C6 Joining equal arms and duplicate phis, tail merging

| | |
|---|---|
| FTLC | `lvn.cpp:1142` |
| LLVM | `Transforms/Utils/SimplifyCFG.cpp:2378` |
| GCC | `tree-ssa-tail-merge.cc:1819` |
| Cranelift | part: `codegen/src/remove_constant_phis.rs:222` constant phis |
| Go | `ssacompile/copyelim.go:105` |
| lean-native | **none** (`tailMerge\|mergeArms`). LLVM after us: yes for words |

### C7 Splitting hot from cold code, block order

| | |
|---|---|
| FTLC | `ifconvert.cpp:113` inside the function |
| LLVM | `Transforms/IPO/HotColdSplitting.cpp:754` off by default (`Passes/PassesOptions.td:87`) |
| GCC | `bb-reorder.cc:2345` |
| Cranelift | part: `codegen/src/machinst/blockorder.rs:271` cold blocks last |
| Go | `ssacompile/likelyadjust.go:38` |
| lean-native | **none** (`branch_weights\|unnamed_addr.*cold\|hotCold`). LLVM after us: in part: the shims carry `__builtin_expect`, our own branches carry nothing |

### C8 Never-returning calls

| | |
|---|---|
| FTLC | `jumpthread.cpp:36` |
| LLVM | `Transforms/IPO/FunctionAttrs.cpp:2105` |
| GCC | `ipa-pure-const.cc:2206` |
| Cranelift | none found (`noreturn\|no_return`) |
| Go | none found (`noreturn`) |
| lean-native | **none** (`noreturn`). LLVM after us: a Lean panic returns a value, so the rule applies to `unreachable` and process exit only |

### L1 Tail recursion to a loop

*F1 and F2: F1 kept for Cranelift, which has explicit tail calls; the accumulator is row L2.*

| | |
|---|---|
| FTLC | `tailrec.cpp:134`; more places: `tailrec.cpp:214,225` |
| LLVM | `Transforms/Scalar/TailRecursionElimination.cpp:855`; more places: `Transforms/Scalar/TailRecursionElimination.cpp:96`, `Passes/PassBuilderPipelines.cpp:563` |
| GCC | `tree-tailcall.cc:2010`; more places: `tree-tailcall.cc:63`, `passes.def:105,250` |
| Cranelift | part: `codegen/src/isa/x64/lower.isle:4122` explicit tail calls |
| Go | none found (`tail.?call\|tail.?recurs`: 39 files hit, are wrappers that jump to a method) |
| lean-native | **none** (`musttail\|tail call`). LLVM after us: yes for a self call in tail position (all loops of R25 became loops; 78 recursions in 24 programs [run F2]) |

### L2 Recursion made iterative with an accumulator (x + f rest)

| | |
|---|---|
| FTLC | `tailrec.cpp:164` `+` only [run R12, out/2] |
| LLVM | `Transforms/Scalar/TailRecursionElimination.cpp:776` |
| GCC | `tree-tailcall.cc:1711` |
| Cranelift | none found (`accumulator.*recurs\|recurs.*accumulator`) |
| Go | none found (`accumulator.*recurs\|recurs.*accumulator`) |
| lean-native | **none** (`accumulatorIntro\|monoidAccum`). LLVM after us: no: the element is loaded after the call, or a release follows it [run R29] |

### L3 Loop invariant code motion

*F1 and F2: same finding; F2 adds places and counts.*

| | |
|---|---|
| FTLC | `licm.cpp:338`; more places: `licm.cpp:98,200,205` |
| LLVM | `Transforms/Scalar/LICM.cpp:438`; more places: `Passes/PassBuilderPipelines.cpp:425,431,599,605,1318` |
| GCC | `tree-ssa-loop-im.cc:3792`; more places: `passes.def:137,279,314,340` |
| Cranelift | `codegen/src/egraph/elaborate.rs:695`; more places: `codegen/src/egraph/elaborate.rs:139,258` |
| Go | `ssacompile/licm.go:42` |
| lean-native | **none** (`loopInvariant\|hoistInv`). LLVM after us: yes for words; a load is not moved past an opaque runtime call: 391 hoists, 631 loads that stayed [run F2] |

### L4 Counting loops in closed form

| | |
|---|---|
| FTLC | `constants.cpp:1215` |
| LLVM | `Transforms/Scalar/IndVarSimplify.cpp:2069` |
| GCC | `tree-scalar-evolution.cc:4050` |
| Cranelift | none found (`scalar.?evolution\|trip.?count`) |
| Go | none found (`scalar.?evolution\|closed.?form`: 1 files hit, are one test that says "unclosed forms") |
| lean-native | **not wired** `LeanNative/Dataflow/Recurrence.lean:143` theory of linear recurrences, used by proofs and tests only; it changes no loop. LLVM after us: only if the counter is a word: `acc + k` 20 ns, `acc + 3` 5.9 ms for 20 million turns [run R30] |

### L5 Running constant loops at compile time

| | |
|---|---|
| FTLC | `constants.cpp:1121` |
| LLVM | `Analysis/ScalarEvolution.cpp:9935` |
| GCC | `tree-ssa-loop-ivcanon.cc:170` |
| Cranelift | none found (`unroll\|trip.?count`: 5 files hit, are stack probes and an elaboration stack) |
| Go | none found (`constant.?loop\|evaluat.*loop`) |
| lean-native | **none** (`evalLoop\|constantLoop`). LLVM after us: yes for words; stock Lean also lifts closed terms and runs them once at start |

### L6 Removing loops without a result

| | |
|---|---|
| FTLC | `constants.cpp:1091` |
| LLVM | `Transforms/Scalar/LoopDeletion.cpp:405` |
| GCC | `tree-ssa-dce.cc:1574` |
| Cranelift | none found (`dead.?loop\|loop.?delet`) |
| Go | none found (`dead.?loop\|loop.?delet\|empty loop`: 1 files hit, are a test of loops that cannot be reached) |
| lean-native | **none** (`deadLoop\|removeLoop`). LLVM after us: only when it can count the turns; our text rightly has no `mustprogress` |

### L7 Bit loops to one instruction (popcount, clz)

| | |
|---|---|
| FTLC | `bitloop.cpp:152` |
| LLVM | `Transforms/Scalar/LoopIdiomRecognize.cpp:2888` |
| GCC | `tree-ssa-loop-niter.cc:2092` |
| Cranelift | none found (`popcnt.*loop\|loop.*popcnt`) |
| Go | none found (`popcount.*loop\|loop.*popcount`) |
| lean-native | **none** (`popcountLoop\|bitLoop`). LLVM after us: only on word loops |

### L8 CRC loops to a table or instruction

| | |
|---|---|
| FTLC | none found (`crc`: 1 files hit, are target instructions in ir.h) |
| LLVM | `Transforms/Scalar/LoopIdiomRecognize.cpp:1605` |
| GCC | `gimple-crc-optimization.cc:1227` |
| Cranelift | none found (`crc`) |
| Go | none found (`crc`: 1 files hit, are intrinsic instructions and a checksum that seeds a compiler self-check) |
| lean-native | **branch only** `c8f75ec9:LeanNative/Rewrite/CrcFold.lean:1696` #386; `rule` in the same file puts it in place of the loop. LLVM after us: word loops only |

### L9 Unrolling

*F1 and F2: same finding; F2 adds that we switch LLVM off for one loop shape.*

| | |
|---|---|
| FTLC | `unroll.cpp:1949`; more places: `unroll.cpp:65,72,267,468,1207` |
| LLVM | `Transforms/Scalar/LoopUnrollPass.cpp:1112`; more places: `Passes/PassBuilderPipelines.cpp:451,1276,1377` |
| GCC | `tree-ssa-loop-ivcanon.cc:747`; more places: `passes.def:227,329,496` |
| Cranelift | none found (`unroll`: 5 files hit, are stack probes and an elaboration stack) |
| Go | none found (`unroll`: 4 files hit, are comments (loops already unrolled in the source)) |
| lean-native | **none** (`unrollLoop`); more places: `LeanNative/Backend/LLVMLower.lean:250`, `LeanNative/Tests/CountdownNoUnrollTests.lean:5`. LLVM after us: yes for word loops; we switch it off for the `Nat` countdown loop |

### L10 Interchange, fusion, distribution

| | |
|---|---|
| FTLC | none found (`interchange_?loop\|loop_?interchange\|fuse_?loops\|loop_?fusion\|loop_?distribut`: it only joins nests with constant counts, `vectorize.cpp:3058`) |
| LLVM | `Transforms/Scalar/LoopInterchange.cpp:2755` interchange and fusion run only if the tuning options ask (`Passes/PassBuilderPipelines.cpp:1535,1543`); the default value was not in the fetched files |
| GCC | `gimple-loop-interchange.cc:1653` |
| Cranelift | none found (`interchange\|loop.?fusion`) |
| Go | none found (`interchange\|loop fusion`: 1 files hit, are the word interchangeably) |
| lean-native | **behind a flag** `LeanNative/Dataflow/Extract.lean:44` `--enable-dataflow`: a fold over a map becomes one loop; `StreamFuse.lean` (map after map) is used by proofs and tests only. LLVM after us: no in most cases: array reads with panic branches and boxed counters |

### L11 Loop unswitching

*F1 and F2: same finding; F2 adds the levels.*

| | |
|---|---|
| FTLC | `unswitch.cpp:304`; more places: `unswitch.cpp:13` |
| LLVM | `Transforms/Scalar/SimpleLoopUnswitch.cpp:3394`; more places: `Passes/PassBuilderPipelines.cpp:433,608,617,1320` |
| GCC | `tree-ssa-loop-unswitch.cc:976`; more places: `passes.def:298`, `opts.cc:713` |
| Cranelift | none found (`unswitch`) |
| Go | none found (`unswitch`) |
| lean-native | **none** (`unswitch`). LLVM after us: yes: it split the loop on `d == 0` by itself [run R25]; for values that are not trivial only at -O3 |

### L12 Splitting a loop at an index, removing range checks inside

| | |
|---|---|
| FTLC | part: `ranges.cpp:281` folds only, no split |
| LLVM | `Transforms/Scalar/InductiveRangeCheckElimination.cpp:954` not in the default pipeline: `lib/Passes` names it only in the registry |
| GCC | `tree-ssa-loop-split.cc:566` from -O3 on, `opts.cc:710` |
| Cranelift | none found (`range.?check\|bounds.?check.*elim`: 5 files hit, are one compare rule and label distances) |
| Go | part: `ssacompile/loopbce.go:122` finds the range of the counter for `prove`, which removes the test; no split |
| lean-native | **branch only** `7db10c10:LeanNative/Transform/SafeLoops.lean:200` #414; replaces the library loop by one with a word counter that carries `i < n`; it splits no loop. LLVM after us: no while the counter is a tagged `Nat` [run R25] |

### L13 Strength reduction of index products

| | |
|---|---|
| FTLC | `unroll.cpp:1484` |
| LLVM | `Transforms/Scalar/LoopStrengthReduce.cpp:7218` |
| GCC | `tree-ssa-loop-ivopts.cc:8350` |
| Cranelift | none found (`strength.?reduc.*loop\|induction`) |
| Go | none found (`strength.?reduc.*loop`) |
| lean-native | **none** (`strengthReduc`). LLVM after us: yes for word loops |

### L14 Word counter in place of a wider or checked counter

*F1 and F2: F1 kept for lean-native: F2 has "none", but `NatCountdownSpec` does it for one shape.*

| | |
|---|---|
| FTLC | `widen.cpp:463` 32 to 64 bits; more places: `widen.cpp:269,461,631,639` |
| LLVM | `Transforms/Utils/SimplifyIndVar.cpp:2083`; more places: `Passes/PassBuilderPipelines.cpp:438,613` |
| GCC | `tree-ssa-loop-ivopts.cc:3348` adds candidates for the counter; `tree_ssa_iv_optimize_loop` chooses by cost; more places: `passes.def:339` |
| Cranelift | none found (`induction`) |
| Go | none found (`widen.*induction\|induction.*widen`) |
| lean-native | **default** `LeanNative/Transform/NatCountdownSpec.lean:43` one shape: `Nat` counting down, one `UInt64`, predecessor converted; more places: `LeanNative/Backend/ExtAttrs.lean:88`, `LeanNative/Transform/NatCountdownSpec.lean:39,57`. LLVM after us: no: the big-number path joins the counter again each turn [run R25, R30] |

### L15 Prefetching

| | |
|---|---|
| FTLC | `ifconvert.cpp:865` |
| LLVM | `Transforms/Scalar/LoopDataPrefetch.cpp:195` |
| GCC | `tree-ssa-loop-prefetch.cc:1898` |
| Cranelift | none found (`prefetch`) |
| Go | none found (`prefetch`: 14 files hit, are the intrinsic) |
| lean-native | **none** (`prefetch`). LLVM after us: no on x86-64 by default |

### L16 Loop vectorisation

*F1 and F2: lean-native cell corrected in both: F1 had named a helper, F2 had put `LowerSimd` behind `--enable-dataflow`, but no driver file calls it.*

| | |
|---|---|
| FTLC | `vectorize.cpp:5034`; more places: `vectorize.cpp:124,254,464,904` |
| LLVM | `Transforms/Vectorize/LoopVectorize.cpp:7385`; more places: `Passes/PassBuilderPipelines.cpp:1255` |
| GCC | `tree-vect-loop.cc:13128`; more places: `tree-vect-loop-manip.cc:4468,4508`, `passes.def:324`, `opts.cc:692` |
| Cranelift | none found (`vectori[sz]`: 2 files hit, are NaN handling and a comment) |
| Go | none found (`auto.?vectori[sz]`); more places: `ssacompile/simdenlarge.go:38` |
| lean-native | **not wired** `LeanNative/Dataflow/LowerSimd.lean:52` one square-and-add kernel, called by tests only. LLVM after us: only for word loops without calls: summing 20 MB takes 13.5 ms by `for i in [0:n]`, 2.0 ms by a word loop [run R31]; none of the loops of 24 programs [run F2] |

### L17 Straight-line (SLP) vectorisation

*F1 and F2: same finding; F2 adds cost test and pipeline.*

| | |
|---|---|
| FTLC | `slp.cpp:1108`; more places: `slp.cpp:769,886,915` |
| LLVM | `Transforms/Vectorize/SLPVectorizer.cpp:32678`; more places: `Passes/PassBuilderPipelines.cpp:1356` |
| GCC | `tree-vect-slp.cc:11146`; more places: `passes.def:335,347`, `opts.cc:693` |
| Cranelift | none found (`vectori[sz]`: 2 files hit, are NaN handling and a comment) |
| Go | none found (`\bslp\b`) |
| lean-native | **none** (`SLP\|superword`). LLVM after us: yes for unboxed words, bytes and floats without calls; 1 group in 24 programs [run F2] |

### L18 Loops split over threads

| | |
|---|---|
| FTLC | none found (`parallel(ize\|ise)\|openmp`) |
| LLVM | none found (`parallelize\|parloop`) |
| GCC | `tree-parloops.cc:3819` |
| Cranelift | none found (`paralleli[sz]e`) |
| Go | none found (`paralleli[sz]e`) |
| lean-native | **behind a flag** `LeanNative/Driver/Par.lean:238` `--dataflow-workers=W` with `--enable-dataflow`; more places: `LeanNative/Driver/Par.lean:308`. LLVM after us: no |

### L19 Unroll and jam

*F2: taken from F2; it was a part of L10.*

| | |
|---|---|
| FTLC | `unroll_jam.cpp:363` factor 2 |
| LLVM | `Transforms/Scalar/LoopUnrollAndJamPass.cpp:425` off by default; more places: `Passes/PassBuilderPipelines.cpp:1273,1373`, `Passes/PassesOptions.td:81` |
| GCC | `gimple-loop-jam.cc:504` from -O3 on; more places: `passes.def:302`, `opts.cc:707` |
| Cranelift | none found (`unroll`: 5 files hit, are stack probes and an elaboration stack) |
| Go | none found (`unroll.*jam\|\bjam\b`) |
| lean-native | **none** (`unroll.*jam\|\bjam\b`). LLVM after us: no, the pass is off |

### M1 Locals to registers (mem2reg), aggregates to scalars

| | |
|---|---|
| FTLC | `memory.cpp:1283` |
| LLVM | `Transforms/Scalar/SROA.cpp:6422` |
| GCC | `tree-sra.cc:5231` |
| Cranelift | part: `frontend/src/ssa.rs:378` in the front end only |
| Go | `ssacompile/decompose.go:241` |
| lean-native | **default** `LeanNative/Transform/ScalarJoinArgs.lean:91` a pair of scalars passed to a join point becomes two arguments (`edge` rewrites the jumps); `UnboxScalarTuple.lean` removes objects built and released in one function; more places: `LeanNative/Transform/ScalarJoinArgs.lean:57,64`, `LeanNative/Transform/UnboxScalarTuple.lean:139`. LLVM after us: no: the pair lives in an allocated object; three allocations stay although the pair is taken apart at once [run R26] |

### M2 Dead store elimination

| | |
|---|---|
| FTLC | `dse.cpp:503` |
| LLVM | `Transforms/Scalar/DeadStoreElimination.cpp:2776` |
| GCC | `tree-ssa-dse.cc:1487` |
| Cranelift | `codegen/src/egraph/mod.rs:615` |
| Go | `ssacompile/deadstore.go:23` |
| lean-native | **none** (`deadStore`: the first stores of an object go only when the whole object goes, row M7). LLVM after us: yes for plain stores into fresh objects |

### M3 Store to load forwarding

| | |
|---|---|
| FTLC | `dse.cpp:230` |
| LLVM | `Transforms/Scalar/EarlyCSE.cpp:1497` |
| GCC | `tree-ssa-sccvn.cc:4372` |
| Cranelift | `codegen/src/alias_analysis.rs:1306` |
| Go | `ssa/_gen/generic.rules:839` |
| lean-native | **default** `LeanNative/Transform/UnboxScalarTuple.lean:123` fields of an object built in the same function; copies of variables in `CopyForward.lean`; more places: `LeanNative/Transform/UnboxScalarTuple.lean:130`, `LeanNative/Transform/CopyForward.lean:44`. LLVM after us: yes until a call that may write |

### M4 Merging narrow stores and copies

| | |
|---|---|
| FTLC | `storemerge.cpp:50` |
| LLVM | `Transforms/Scalar/MemCpyOptimizer.cpp:368` |
| GCC | `gimple-ssa-store-merging.cc:4964` |
| Cranelift | none found (`store.?merg\|merge.*stores`) |
| Go | `ssacompile/memcombine.go:543` |
| lean-native | **none** (`storeMerge\|mergeStores`). LLVM after us: yes (object headers are still written in two parts [run R26]) |

### M5 Loops that fill or copy to memset, memcpy

| | |
|---|---|
| FTLC | `unroll.cpp:1832` |
| LLVM | `Transforms/Scalar/LoopIdiomRecognize.cpp:1090` |
| GCC | `tree-loop-distribution.cc:1189` |
| Cranelift | none found (`memset.*loop\|loop.*memset`) |
| Go | `walk/range.go:534` |
| lean-native | **branch only** `c8f75ec9:LeanNative/Roadmap/Loop/Lower.lean:351` #386; clears a buffer byte by byte and leaves `memset` to LLVM; it recognises no loop. LLVM after us: only for word loops over bytes |

### M6 Alias analysis

| | |
|---|---|
| FTLC | `alias.cpp:244` |
| LLVM | `Analysis/BasicAliasAnalysis.cpp:977` |
| GCC | `tree-ssa-structalias.cc:1292` |
| Cranelift | `codegen/src/alias_analysis.rs:499` |
| Go | `ssa/rewrite.go:353` |
| lean-native | **none** (`noalias\|aliasAnalysis`: 3 files hit, are the syntax, its printer and parser; the lowering never writes it). LLVM after us: from the shims only; no `noalias`, no fact on unique objects reaches LLVM |

### M7 Escape analysis, stack in place of heap

*F1 and F2: F2 kept for FTLC (F1 had the capture facts only).*

| | |
|---|---|
| FTLC | `vector_buffers.cpp:24` buffers of `std::vector` with constant size, 64 bytes together; more places: `vector_buffers.cpp:20,142`, `alias.cpp:379` |
| LLVM | `Transforms/InstCombine/InstructionCombining.cpp:3933` deletes unused allocations; heap to stack exists but is off by default; more places: `Transforms/IPO/AttributorAttributes.cpp:6154`, `Passes/PassesOptions.td:21`, `Passes/PassBuilderPipelines.cpp:899,1094` |
| GCC | `tree-ssa-dce.cc:869` deletes unused allocation pairs; more places: `tree-ssa-dce.cc:301,829` |
| Cranelift | none found (`escape`: 1 files hit, are text escapes) |
| Go | `escape/escape.go:144`; more places: `ir/cfg.go:8,19`, `base/debug.go:95` |
| lean-native | part: `LeanNative/Transform/UnboxScalarTuple.lean:69` an object that is built, read and released in straight-line code is removed; no escape analysis, nothing goes on the stack; default. LLVM after us: no: `lean_alloc_small_object_core` and `lean_dec_ref_cold` are opaque to it |

### M8 Reference count pairs, reuse

| | |
|---|---|
| FTLC | none found (`refcount\|retain\|release_pair`) |
| LLVM | `Transforms/ObjCARC/ObjCARCOpts.cpp:2112` Objective-C counts only |
| GCC | none found (`reference.?count.*(pair\|elim)`) |
| Cranelift | none found (`ref(erence)?.?count`: 1 files hit, count uses inside the compiler) |
| Go | none found (`ref(erence)?.?count`: 1 files hit, count uses inside the compiler) |
| lean-native | **default** `LeanNative/Transform/PerceusReuse.lean:67` count pairs through `cancelReadOnlyBorrow?`; more places: `LeanNative/Transform/PerceusReuse.lean:27,101`. LLVM after us: no: after inlining it sees loads, tests and stores of the count and keeps them |

### M9 Boxing of scalars

| | |
|---|---|
| FTLC | none found (`unbox`) |
| LLVM | none found (`\bunbox`) |
| GCC | none found (`\bunbox`) |
| Cranelift | none found (`unbox`) |
| Go | part: `walk/convert.go:129` small values without allocation |
| lean-native | **default** `LeanNative/Transform/UnboxScalarTuple.lean:113` unboxing of a value boxed in the same function; join points by `ScalarJoinArgs.lean`; whole functions only by `ClosureUnbox.lean`, not wired; more places: `LeanNative/Transform/UnboxScalarTuple.lean:106`, `LeanNative/Transform/ScalarJoinArgs.lean:91`. LLVM after us: no |

### I1 Inlining

| | |
|---|---|
| FTLC | `inline.cpp:1427` |
| LLVM | `Transforms/IPO/Inliner.cpp:111` |
| GCC | `ipa-inline.cc:2100` |
| Cranelift | `codegen/src/inline.rs:113` |
| Go | `inline/inl.go:895` |
| lean-native | **default** `LeanNative/Transform/InlineCases.lean:299` internal, not recursive. LLVM after us: yes for our own functions with internal linkage and for the shims |

### I2 Partial inlining, guard before the call

| | |
|---|---|
| FTLC | `inline.cpp:782` |
| LLVM | `Transforms/IPO/PartialInlining.cpp:1359` off by default (`Passes/PassesOptions.td:75`) |
| GCC | `ipa-split.cc:1207` |
| Cranelift | none found (`partial.*inlin`) |
| Go | none found (`partial.*inlin`) |
| lean-native | **none** (`partialInline\|guardInline`). LLVM after us: no, the pass is off by default |

### I3 Specialising a function for a constant argument

| | |
|---|---|
| FTLC | `constants.cpp:1646` |
| LLVM | `Transforms/IPO/FunctionSpecialization.cpp:611` |
| GCC | `ipa-cp.cc:6706` |
| Cranelift | none found (`speciali[sz]e.*function`: 1 files hit, are a calling convention for stack probes) |
| Go | none found (`function speciali[sz]ation`) |
| lean-native | **none** (`specializeConst\|constArgSpec`). LLVM after us: yes for words; stock Lean specialises on type classes and closures before us |

### I4 Arguments and results in registers in place of memory

| | |
|---|---|
| FTLC | `register_args.cpp:140` |
| LLVM | `Transforms/IPO/ArgumentPromotion.cpp:913` |
| GCC | `ipa-sra.cc:4269` |
| Cranelift | none found (`argument.?promot`) |
| Go | `ssacompile/expand_calls.go:25` |
| lean-native | **branch only** `21c48ede:LeanNative/Driver/FlatLoopsCompile.lean:80` #420; loop variables, 2 to 8 of them; results: none. LLVM after us: no: the tuple is an object [run R32: 116 ms against 11 ms] |

### I5 Dead arguments and results

| | |
|---|---|
| FTLC | none found (`dead_(param\|arg)\|unused_(param\|arg)\|drop_(param\|arg)`: an unused argument is still computed and passed [run R33]) |
| LLVM | `Transforms/IPO/DeadArgumentElimination.cpp:1103` |
| GCC | `ipa-sra.cc:4269` with the marks set at `desc->locally_unused = true` |
| Cranelift | none found (`dead.?arg\|unused.?param`) |
| Go | part: `deadlocals/deadlocals.go:18` locals |
| lean-native | **none** (`deadArg\|dropArg`). LLVM after us: yes for internal functions |

### I6 Joining identical functions

| | |
|---|---|
| FTLC | `pipeline.cpp:891` |
| LLVM | `Transforms/IPO/MergeFunctions.cpp:442` off by default (`Passes/PassesOptions.td:60`) |
| GCC | `ipa-icf.cc:1037` |
| Cranelift | none found (`identical.*function`) |
| Go | none found (`identical.*function\|merge.*functions`: 2 files hit, are about type equality and linker symbols) |
| lean-native | **none** (`sameBody\|mergeFunctions`). LLVM after us: off by default |

### I7 Function facts (reads only, no capture, no throw)

| | |
|---|---|
| FTLC | `alias.cpp:477` |
| LLVM | `Transforms/IPO/FunctionAttrs.cpp:262` |
| GCC | `ipa-modref.cc:3235` |
| Cranelift | part: `codegen/src/inst_predicates.rs:93` per instruction |
| Go | part: `ssacompile/writebarrier.go:76` for barriers |
| lean-native | **none** (`memory\(read\|nocapture\|captures\(\|readonly`: 3 files hit, are the syntax, its printer and parser; the lowering never writes it). LLVM after us: yes for bodies it sees; nothing for the big-number and allocation calls [run R25] |

### I8 Devirtualisation, known closures

| | |
|---|---|
| FTLC | `callargs.c`: a function pointer known inside one function becomes a direct, inlined call [run R33]; the line that does it was not located: neither a line nor a search stands behind this cell |
| LLVM | `Transforms/IPO/WholeProgramDevirt.cpp:2448` |
| GCC | `ipa-devirt.cc:2714` |
| Cranelift | none found (`devirtual`) |
| Go | `devirtualize/devirtualize.go:25` |
| lean-native | **not wired** `LeanNative/Transform/ClosureUnbox.lean:74` closure arguments unboxed; more places: `LeanNative/Transform/ClosureUnbox.lean:56`. LLVM after us: no: closures are applied by `lean_apply_n` |

### I9 Profile use

| | |
|---|---|
| FTLC | `profile.cpp:105` |
| LLVM | `Transforms/Instrumentation/PGOInstrumentation.cpp:2108` |
| GCC | `tree-profile.cc:1920` |
| Cranelift | none found (`profile.?guided\|\bpgo\b`) |
| Go | `pgoir/irgraph.go:122` |
| lean-native | **none** (`profile-use\|profile-generate\|\bpgo\b`). LLVM after us: would work with `-fprofile-use`; nobody passes it |

### Q1 Checker between passes

| | |
|---|---|
| FTLC | `print.cpp:82` |
| LLVM | `Passes/StandardInstrumentations.cpp:1437` |
| GCC | `tree-cfg.cc:5514` |
| Cranelift | `codegen/src/verifier/mod.rs:260` |
| Go | `ssacompile/check.go:19` |
| lean-native | **none** (`verify\|checkModule\|wellFormed`: `runPipeline` applies the passes one after the other and tests nothing between them. Each pass has a preservation theorem, checked by Lean when lean-native itself is built; that is no test at run time. The lowered LLVM module is checked once, after all passes (`moduleOk`)); more places: `LeanNative/Transform/Pipeline.lean:43,67,79`. LLVM after us: not covered by our proof; trusted |

### Q2 Record of missed optimisations with a reason

| | |
|---|---|
| FTLC | part: `../driver/facts.cpp:119` facts and decisions as JSON, see out/1 |
| LLVM | `Transforms/Vectorize/LoopVectorize.cpp:2447` |
| GCC | `tree-vect-loop.cc:215` |
| Cranelift | none found (`missed.?optimi[sz]ation`: 1 files hit, are one comment) |
| Go | part: `logopt/log_opts.go:336` JSON log |
| lean-native | **none** (`missedReason\|refusalReason`). LLVM after us: `-Rpass-missed` would report on our text; not used |

### Q3 Equality graph with cost

| | |
|---|---|
| FTLC | none found (`\be-?graphs?\b\|equality.saturation`) |
| LLVM | none found (`\be-?graphs?\b\|equality.saturation`) |
| GCC | none found (`\be-?graphs?\b\|equality.saturation`) |
| Cranelift | `codegen/src/egraph/cost.rs:34` |
| Go | none found (`\be-?graphs?\b\|equality.saturation`) |
| lean-native | **not wired** `LeanNative/Transform/DagLand.lean:318` a graph of shared terms with checked rewrites, not a full equality graph; run by `lean-native optimize` only. LLVM after us: no |
