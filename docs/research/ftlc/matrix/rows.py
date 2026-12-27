# Data for check_matrix.py. Executed there; no imports.
COLS=['FTLC','LLVM','GCC','Cranelift','Go','lean-native']
REV={'FTLC':'2233c5577e30965c7735b2ea15bb3e5c34c0a0a5','LLVM':'44c7a1af8a68855e531c1a2bd57390e5f4fec796','GCC':'9fcecad4fc4d91e0fce8a0d560341e51f47c9e6c','Cranelift':'2984ebe33cde25d67ea118063785fd101690c13b (wasmtime)','Go':'9affd0ffedd88def8409d99a04ac54a53fec1dc1','lean-native':'cabc1177cecbc8bb487a6d54aec91248176ed668'}
HEAD='''# Coverage matrix, FTLC against LLVM, GCC, Cranelift, Go and lean-native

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
'''
LT=['Transforms','Analysis']; LA=['Transforms','Analysis','CodeGen']; G=['.']; CL=['codegen/src']; GO=['ssa','ssacompile']; GA=['.']; F=['.']; T=['LeanNative/Transform','LeanNative/Backend','LeanNative/Driver']; TA=T+['LeanNative/Analysis','LeanNative/Dataflow']
def y(f,p,n=''): return ('yes',f,p,n)
def pt(f,p,n=''): return ('partial',f,p,n)
def no(p,s,e=''): return ('none',p,s,e)
def d(f,p,n=''): return ('default','LeanNative/'+f,p,n)
def u(f,p,n=''): return ('unwired','LeanNative/'+f,p,n)
def fl(f,p,n=''): return ('flag','LeanNative/'+f,p,n)
ROWS=[]
def R(i,fam,ft,ll,gc,cr,go,ln,after): ROWS.append(dict(id=i,family=fam,FTLC=ft,LLVM=ll,GCC=gc,Cranelift=cr,Go=go,after=after,**{'lean-native':ln}))

# --- values and expressions
R('V1','Constant folding and algebraic rules on one word',
 y('simplify.cpp',r'^bool simplify\('),y('Transforms/InstCombine/InstructionCombining.cpp',r'runOnInstructions|combineInstructionsOverFunction'),y('match.pd',r'^\(simplify'),y('codegen/src/opts/arithmetic.isle',r'^\(rule'),y('ssa/_gen/generic.rules',r'Add64'),
 d('Transform/WordPeephole.lean',r'^def rewriteOp'),'yes, for words; it cannot simplify through box, unbox and `Nat` calls')
R('V2','Common subexpressions, value numbering',
 y('lvn.cpp',r'local_value_numbering'),y('Transforms/Scalar/GVN.cpp',r'GVNPass::run'),y('tree-ssa-sccvn.cc',r'^do_rpo_vn'),y('codegen/src/egraph/mod.rs',r'gvn_map\.insert_with_depth'),y('ssacompile/cse.go',r'^func cse'),
 u('Transform/DagLand.lean',r'^def produce','proposes the shorter graph, `CongruenceDag.lean` checks each step; only by `lean-native optimize`'),'yes for words and loads; not across an opaque runtime call that may write (range bounds are reloaded every turn [run R25])')
R('V3','Partial redundancy elimination',
 no('partial.?redundan|\\bpre_insert\\b',F),y('Transforms/Scalar/GVN.cpp',r'GVNPassImpl::performScalarPRE\('),y('tree-ssa-pre.cc',r'^do_pre|pass_pre::execute'),no('partial.?redundan',CL),no('partial.?redundan',GO),
 no('partial.?redundan|PartialRedund',TA),'yes for words')
R('V4','Reassociation of sums and products',
 y('reassoc.cpp',r'^bool reassociate_loop_chains'),y('Transforms/Scalar/Reassociate.cpp',r'ReassociatePass::run'),y('tree-ssa-reassoc.cc',r'^reassociate_bb|reassociate_bb \('),pt('codegen/src/opts/cprop.isle',r'Canonicalize via associativity','rules for constants'),pt('ssa/_gen/generic.rules',r'[Rr]eassociat','rules for constants'),
 d('Transform/WordPeephole.lean',r'\| some \(\.addConst t x c\)','`(x+c1)+c2` and masks only'),'yes for words')
R('V5','Known bits and demanded bits',
 y('simplify.cpp',r'known_zero_bits'),y('Transforms/InstCombine/InstCombineSimplifyDemanded.cpp',r'^Value \*InstCombinerImpl::SimplifyDemandedUseBits'),y('tree-ssa-ccp.cc',r'^bit_value_binop'),no('known_?bits|demanded',CL,'hits use the word for wanted flags'),y('ssa/known_bits.go',r'^func'),
 u('Analysis/AiPcc.lean',r'^def tnumAnd','analysis only (rules for and, or, xor, shifts, sum); no pass uses the result'),'yes for words, not for `Nat` values behind a tag')
R('V6','Interval ranges that remove tests',
 y('ranges.cpp',r'^bool fold_ranged_checks'),y('Transforms/Scalar/CorrelatedValuePropagation.cpp',r'^bool CVPImpl::processICmp'),y('tree-vrp.cc',r'^execute_ranger_vrp'),no('value_range|range_analysis|interval',CL,'hits are sets of types, bit patterns of immediates and a comment in lowering, not a range analysis'),y('ssacompile/prove.go',r'^func prove\('),
 u('Analysis/AiPccJoin.lean',r'^def gdA','decides a guard from known bits, `ana` then drops the guard; not imported by the driver'),'yes for words; the test `i < a.size` stays when the bound was read before an opaque call [run R25]')
R('V7','Order facts between two values (a<b, b<c)',
 y('jumpthread.cpp',r'decided_on_edge','sets of less, equal, greater'),y('Transforms/Scalar/ConstraintElimination.cpp',r'eliminateConstraints'),y('value-relation.cc',r'^relation_intersect'),no('transitiv',CL,'hits are about unique uses and predecessors, no order facts'),y('ssa/poset.go',r'^func \(po \*Poset\) SetOrder'),
 no('poset|orderSet|ConstraintElim',TA),'in part: clang 23 kept `b < a` after `not a < b` and `a != b` [run R26]')
R('V8','Division by a constant',
 y('simplify.cpp',r'signed_magic\(c, 64'),y('CodeGen/SelectionDAG/TargetLowering.cpp',r'TargetLowering::BuildUDIV'),y('expmed.cc',r'^choose_multiplier'),y('codegen/src/opts/div_const.rs',r'pub fn magic_u64'),y('ssa/magic.go',r'^func Umagic'),
 d('Transform/WordPeephole.lean',r'^  \| \.udiv s, \[a, b\]','powers of two only'),'yes')
R('V9','Division by a loop constant through a reciprocal',
 y('constants.cpp',r'reciprocal_invariant_divisions','32 bits'),no('reciprocal.*(invariant|loop)|(invariant|loop).*reciprocal',LA,'hits are for floating point'),pt('tree-ssa-math-opts.cc',r'^execute_cse_reciprocals_1','floating point only'),no('reciprocal',CL,'hits are floating point estimate instructions'),no('reciprocal',GO,'hits are the constant-divisor rules'),
 no('reciprocal|invariantDiv',TA),'no: the division stays in the loop [run R27]')
R('V10','Remainder tests by multiplication (x % c == 0)',
 y('simplify.cpp',r'inv \*= 2 - d'),y('CodeGen/SelectionDAG/TargetLowering.cpp',r'TargetLowering::prepareUREMEqFold'),y('match.pd',r'mod_inv|wi::mod_inv'),no('mod_inv|modular inverse|divisib',CL),y('ssa/_gen/divisible.rules',r'^\(Eq8 x \(Mul8'),
 no('modInv|divisib',['LeanNative/Transform'],),'yes')
R('V11','Narrowing and widening of integer arithmetic',
 y('extend.cpp',r'narrow_low_half_arith'),y('Transforms/AggressiveInstCombine/TruncInstCombine.cpp',r'TruncInstCombine::run'),y('match.pd',r'^   \(convert \(op:s@0 \(convert1\?@3 @1\)'),pt('codegen/src/opts/extends.isle',r'^\(rule','rules'),pt('ssa/_gen/generic.rules',r'^\(Trunc64to32 \(And64','rules'),
 no('narrowArith|truncCombine',TA),'yes for words')
R('V12','Byte swap and permutation, joined byte loads',
 y('simplify.cpp',r'match_bswap'),y('Transforms/InstCombine/InstCombineAndOrXor.cpp',r'matchBSwapOrBitReverse'),y('gimple-ssa-store-merging.cc',r'^bswap_replace'),pt('codegen/src/opts/bitops.isle',r'simplify \(bswap','rules'),y('ssacompile/memcombine.go',r'^func memcombine'),
 no('bswap|byteSwap',['LeanNative/Transform']),'yes if the bytes are read as plain loads; the panic branch of `b[i]!` hides the group')
R('V13','Magic tables and small functions as tables',
 y('constants.cpp',r'form_value_tables'),pt('Transforms/Utils/SimplifyCFG.cpp',r'class SwitchLookupTable|SwitchReplacement','from a switch'),y('tree-switch-conversion.cc',r'switch_conversion::build_arrays'),no('lookup_table|switch.*table.*constant',CL),y('walk/switch.go',r'^func .*tryLookupTable','from a switch'),
 no('lookupTable|valueTable|byteTable',['LeanNative/Transform','LeanNative/Driver']),'no for 12 compares on a byte: the tests stay [run R28]')
R('V14','Floating point rules under exactness',
 y('narrow.cpp',r'^        if \(x->op == Op::SIToF && exact_in_double'),y('Transforms/InstCombine/InstCombineAddSub.cpp',r'visitFAdd'),y('match.pd',r'^ \(convert \(abs \(convert@1 @0\)\)\)'),pt('codegen/src/opts/arithmetic.isle',r'^\(rule \(simplify \(fneg','few rules; constants in `opts/cprop.isle`'),pt('ssa/_gen/generic.rules',r'Add64F','constants'),
 no('floatFold|f64\\.add.*rewrite',['LeanNative/Transform']),'yes, without fast-math')
R('V15','Floating point arithmetic in the narrower type',
 y('narrow.cpp',r'^bool narrow_floats'),y('Transforms/InstCombine/InstCombineCasts.cpp',r'InstCombinerImpl::visitFPTrunc'),y('match.pd',r'^   \(convert \(op:s@0 \(convert1\?@3 @1\)'),no('fdemote|fpromote',['codegen/src/opts']),pt('ssa/_gen/generic.rules',r'^\(Cvt64Fto32F sqrt0','square root only'),
 no('fptrunc|narrowFloat',T),'yes, but through `stock.c`: our ingestion refuses floats; small C loop vectorised by all three C compilers [run F2]')

# --- control
R('C1','Jump threading: a test decided on an edge',
 y('jumpthread.cpp',r'thread_decided_branches'),y('Transforms/Scalar/JumpThreading.cpp',r'JumpThreadingPass::runImpl'),y('tree-ssa-threadbackward.cc',r'^back_threader::maybe_thread_block'),no('jump.?thread',CL,'hits: a comment at inline.rs:1206 says there is none'),pt('ssacompile/shortcircuit.go',r'^func shortcircuit','boolean phi only'),
 d('Transform/InlineCases.lean',r'^def foldCasesCode','case of a known constructor or literal'),'yes for words; not for a tag of an object after a call')
R('C2','Dominating test removes a later test',
 y('branches.cpp',r'fold_dominated_branches'),y('Transforms/Utils/SimplifyCFG.cpp',r'isImpliedByDomCondition'),y('tree-ssa-dom.cc',r'^dom_opt_dom_walker::optimize_stmt'),no('implied.?cond|redundant.?(test|branch|compar)|dominating.?(cond|branch|test)',CL,'equal values are shared along the dominator tree (row V2), tests are not removed'),y('ssacompile/prove.go',r'^func addBranchRestrictions'),
 no('dominatedTest|impliedCondition',TA),'yes for words')
R('C3','If-conversion to select',
 y('ifconvert.cpp',r'if_convert'),y('Transforms/Utils/SimplifyCFG.cpp',r'^static bool foldTwoEntryPHINode'),y('ifcvt.cc',r'^noce_process_if_block'),no('if.?conver',CL),y('ssacompile/branchelim.go',r'^func branchelim'),
 no('ifConvert|ifConversion',TA),'yes for words')
R('C4','Chains of equality tests to mask or range',
 y('condchain.cpp',r'merge_equality_chains'),y('Transforms/Utils/SimplifyCFG.cpp',r'^bool SimplifyCFGOpt::simplifyBranchOnICmpChain'),y('tree-ssa-reassoc.cc',r'^optimize_range_tests \('),no('range_test|equality.chain',CL),pt('ssacompile/fuse_comparisons.go',r'^func fuseIntInRange|^func fuse','neighbouring tests'),
 no('equalityChain|rangeTest',TA),'yes; five vowels become one mask and three compares [run R26]')
R('C5','Switch formation and lowering',
 y('switch.cpp',r'SwitchFormer'),y('CodeGen/SwitchLoweringUtils.cpp',r'findJumpTables'),y('tree-switch-conversion.cc',r'jump_table_cluster::'),y('codegen/src/isa/x64/lower.isle',r'^\(rule \(lower_branch \(br_table'),y('walk/switch.go',r'^func .*tryJumpTable'),
 no('switch i(8|32|64)|\\.switch',['LeanNative/Backend'],'hits are the syntax, its printer, parser and checks; the lowering never writes it'),'yes: it forms the switch from our `icmp` chain')
R('C6','Joining equal arms and duplicate phis, tail merging',
 y('lvn.cpp',r'merge_duplicate_phis'),y('Transforms/Utils/SimplifyCFG.cpp',r'^static bool sinkCommonCodeFromPredecessors'),y('tree-ssa-tail-merge.cc',r'^tail_merge_optimize'),pt('codegen/src/remove_constant_phis.rs',r'^pub fn','constant phis'),y('ssacompile/copyelim.go',r'^func phielim'),
 no('tailMerge|mergeArms',TA),'yes for words')
R('C7','Splitting hot from cold code, block order',
 y('ifconvert.cpp',r'RareChains','inside the function'),y('Transforms/IPO/HotColdSplitting.cpp',r'HotColdSplitting::run','off by default (`Passes/PassesOptions.td:87`)'),y('bb-reorder.cc',r'^reorder_basic_blocks'),pt('codegen/src/machinst/blockorder.rs',r'is_effectively_cold','cold blocks last'),y('ssacompile/likelyadjust.go',r'^func likelyadjust'),
 no('branch_weights|unnamed_addr.*cold|hotCold',['LeanNative/Backend','LeanNative/Transform']),'in part: the shims carry `__builtin_expect`, our own branches carry nothing')
R('C8','Never-returning calls',
 y('jumpthread.cpp',r'infer_noreturn'),y('Transforms/IPO/FunctionAttrs.cpp',r'^static void addNoReturnAttrs'),y('ipa-pure-const.cc',r'set_noreturn_flag \(true\)'),no('noreturn|no_return',CL),no('noreturn',['ssa','ssacompile'],),
 no('noreturn',['LeanNative/Backend','LeanNative/Transform']),'a Lean panic returns a value, so the rule applies to `unreachable` and process exit only')

# --- loops
R('L1','Tail recursion to a loop',
 y('tailrec.cpp',r'eliminate_tail_recursion'),y('Transforms/Scalar/TailRecursionElimination.cpp',r'TailRecursionEliminator::eliminateCall'),y('tree-tailcall.cc',r'^tree_optimize_tail_calls_1'),pt('codegen/src/isa/x64/lower.isle',r'^\(rule 1 \(lower \(return_call','explicit tail calls'),no('tail.?call|tail.?recurs',GO,'hits are wrappers that jump to a method'),
 no('musttail|tail call',['LeanNative/Backend']),'yes for a self call in tail position (all loops of R25 became loops; 78 recursions in 24 programs [run F2])')
R('L2','Recursion made iterative with an accumulator (x + f rest)',
 y('tailrec.cpp',r'accum|Add','`+` only [run R12, out/2]'),y('Transforms/Scalar/TailRecursionElimination.cpp',r'^void TailRecursionEliminator::insertAccumulator'),y('tree-tailcall.cc',r'^adjust_accumulator_values'),no('accumulator.*recurs|recurs.*accumulator',CL),no('accumulator.*recurs|recurs.*accumulator',GO),
 no('accumulatorIntro|monoidAccum',TA),'no: the element is loaded after the call, or a release follows it [run R29]')
R('L3','Loop invariant code motion',
 y('licm.cpp',r'hoist_loop_invariants'),y('Transforms/Scalar/LICM.cpp',r'hoistRegion'),y('tree-ssa-loop-im.cc',r'^loop_invariant_motion_in_fun'),y('codegen/src/egraph/elaborate.rs',r'elaborate_licm_hoist \+='),y('ssacompile/licm.go',r'^func licm'),
 no('loopInvariant|hoistInv',['LeanNative/Transform']),'yes for words; a load is not moved past an opaque runtime call: 391 hoists, 631 loads that stayed [run F2]')
R('L4','Counting loops in closed form',
 y('constants.cpp',r'fold_counting_loops'),y('Transforms/Scalar/IndVarSimplify.cpp',r'rewriteLoopExitValues'),y('tree-scalar-evolution.cc',r'^final_value_replacement_loop'),no('scalar.?evolution|trip.?count',CL),no('scalar.?evolution|closed.?form',GO,'hits are one test that says "unclosed forms"'),
 u('Dataflow/Recurrence.lean',r'^def solveRec','theory of linear recurrences, used by proofs and tests only; it changes no loop'),'only if the counter is a word: `acc + k` 20 ns, `acc + 3` 5.9 ms for 20 million turns [run R30]')
R('L5','Running constant loops at compile time',
 y('constants.cpp',r'evaluate_constant_loops'),y('Analysis/ScalarEvolution.cpp',r'ScalarEvolution::computeExitCountExhaustively'),y('tree-ssa-loop-ivcanon.cc',r'constant_after_peeling|loop_niter_by_eval'),no('unroll|trip.?count',CL,'hits are stack probes and an elaboration stack'),no('constant.?loop|evaluat.*loop',GO),
 no('evalLoop|constantLoop',['LeanNative/Transform']),'yes for words; stock Lean also lifts closed terms and runs them once at start')
R('L6','Removing loops without a result',
 y('constants.cpp',r'remove_empty_counted_loops'),y('Transforms/Scalar/LoopDeletion.cpp',r'deleteLoopIfDead'),y('tree-ssa-dce.cc',r'^eliminate_unnecessary_stmts'),no('dead.?loop|loop.?delet',CL),no('dead.?loop|loop.?delet|empty loop',GO,'hits are a test of loops that cannot be reached'),
 no('deadLoop|removeLoop',['LeanNative/Transform']),'only when it can count the turns; our text rightly has no `mustprogress`')
R('L7','Bit loops to one instruction (popcount, clz)',
 y('bitloop.cpp',r'^bool recognize_bit_loops'),y('Transforms/Scalar/LoopIdiomRecognize.cpp',r'^bool LoopIdiomRecognize::recognizePopcount'),y('tree-ssa-loop-niter.cc',r'number_of_iterations_popcount'),no('popcnt.*loop|loop.*popcnt',CL),no('popcount.*loop|loop.*popcount',GO),
 no('popcountLoop|bitLoop',['LeanNative/Transform']),'only on word loops')
R('L8','CRC loops to a table or instruction',
 no('crc',F,'hits are target instructions in ir.h'),y('Transforms/Scalar/LoopIdiomRecognize.cpp',r'^bool LoopIdiomRecognize::optimizeCRCLoop'),y('gimple-crc-optimization.cc',r'^crc_optimization::optimize_crc_loop'),no('crc',CL),no('crc',GO,'hits are intrinsic instructions and a checksum that seeds a compiler self-check'),
 ('branch', 'c8f75ec9:LeanNative/Rewrite/CrcFold.lean', r'^@\[inline\] def fast', '#386; `rule` in the same file puts it in place of the loop'),'word loops only')
R('L9','Unrolling',
 y('unroll.cpp',r'^int unroll_loops'),y('Transforms/Scalar/LoopUnrollPass.cpp',r'tryToUnrollLoop'),y('tree-ssa-loop-ivcanon.cc',r'^try_unroll_loop_completely'),no('unroll',CL,'hits are stack probes and an elaboration stack'),no('unroll',GO,'hits are comments (loops already unrolled in the source)'),
 no('unrollLoop',['LeanNative/Transform']),'yes for word loops; we switch it off for the `Nat` countdown loop')
R('L10','Interchange, fusion, distribution',
 no('interchange_?loop|loop_?interchange|fuse_?loops|loop_?fusion|loop_?distribut',F,'it only joins nests with constant counts, `vectorize.cpp:3058`'),y('Transforms/Scalar/LoopInterchange.cpp',r'LoopInterchangePass::run','interchange and fusion run only if the tuning options ask (`Passes/PassBuilderPipelines.cpp:1535,1543`); the default value was not in the fetched files'),y('gimple-loop-interchange.cc',r'^tree_loop_interchange::interchange \('),no('interchange|loop.?fusion',CL),no('interchange|loop fusion',GO,'hits are the word interchangeably'),
 fl('Dataflow/Extract.lean',r'\| \.map f => \.fusedMapReduce','`--enable-dataflow`: a fold over a map becomes one loop; `StreamFuse.lean` (map after map) is used by proofs and tests only'),'no in most cases: array reads with panic branches and boxed counters')
R('L11','Loop unswitching',
 y('unswitch.cpp',r'^bool unswitch_loops'),y('Transforms/Scalar/SimpleLoopUnswitch.cpp',r'unswitchLoop'),y('tree-ssa-loop-unswitch.cc',r'^tree_unswitch_single_loop'),no('unswitch',CL),no('unswitch',GO),
 no('unswitch',['LeanNative/Transform']),'yes: it split the loop on `d == 0` by itself [run R25]; for values that are not trivial only at -O3')
R('L12','Splitting a loop at an index, removing range checks inside',
 pt('ranges.cpp',r'^bool fold_loop_bound_compares','folds only, no split'),y('Transforms/Scalar/InductiveRangeCheckElimination.cpp',r'InductiveRangeCheckElimination::run','not in the default pipeline: `lib/Passes` names it only in the registry'),y('tree-ssa-loop-split.cc',r'^split_loop','from -O3 on, `opts.cc:710`'),no('range.?check|bounds.?check.*elim',CL,'hits are one compare rule and label distances'),pt('ssacompile/loopbce.go',r'^func findIndVar','finds the range of the counter for `prove`, which removes the test; no split'),
 ('branch', '7db10c10:LeanNative/Transform/SafeLoops.lean', '^@\\[csimp\\] theorem range_eq', '#414; replaces the library loop by one with a word counter that carries `i < n`; it splits no loop'),'no while the counter is a tagged `Nat` [run R25]')
R('L13','Strength reduction of index products',
 y('unroll.cpp',r'^bool reduce_counter_products'),y('Transforms/Scalar/LoopStrengthReduce.cpp',r'ReduceLoopStrength'),y('tree-ssa-loop-ivopts.cc',r'^tree_ssa_iv_optimize_loop'),no('strength.?reduc.*loop|induction',CL),no('strength.?reduc.*loop',GO),
 no('strengthReduc',['LeanNative/Transform']),'yes for word loops')
R('L14','Word counter in place of a wider or checked counter',
 y('widen.cpp',r'^bool widen_counted_extensions','32 to 64 bits'),y('Transforms/Utils/SimplifyIndVar.cpp',r'WidenIV::createWideIV'),y('tree-ssa-loop-ivopts.cc',r'^add_iv_candidate_for_biv ','adds candidates for the counter; `tree_ssa_iv_optimize_loop` chooses by cost'),no('induction',CL),no('widen.*induction|induction.*widen',GO),
 d('Transform/NatCountdownSpec.lean',r'^def guarded','one shape: `Nat` counting down, one `UInt64`, predecessor converted'),'no: the big-number path joins the counter again each turn [run R25, R30]')
R('L15','Prefetching',
 y('ifconvert.cpp',r'prefetch_tree_descents'),y('Transforms/Scalar/LoopDataPrefetch.cpp',r'LoopDataPrefetch::run'),y('tree-ssa-loop-prefetch.cc',r'loop_prefetch_arrays'),no('prefetch',CL),no('prefetch',GO,'hits are the intrinsic'),
 no('prefetch',['LeanNative/Transform','LeanNative/Backend']),'no on x86-64 by default')
R('L16','Loop vectorisation',
 y('vectorize.cpp',r'^bool vectorize_loops'),y('Transforms/Vectorize/LoopVectorize.cpp',r'processLoop'),y('tree-vect-loop.cc',r'^vect_transform_loop \('),no('vectori[sz]',CL,'hits are NaN handling and a comment'),no('auto.?vectori[sz]',GO),
 u('Dataflow/LowerSimd.lean',r'^def lowerSimd','one square-and-add kernel, called by tests only'),'only for word loops without calls: summing 20 MB takes 13.5 ms by `for i in [0:n]`, 2.0 ms by a word loop [run R31]; none of the loops of 24 programs [run F2]')
R('L17','Straight-line (SLP) vectorisation',
 y('slp.cpp',r'^bool slp_vectorize\('),y('Transforms/Vectorize/SLPVectorizer.cpp',r'SLPVectorizerPass::runImpl'),y('tree-vect-slp.cc',r'^vect_slp_bbs|^vect_slp_function'),no('vectori[sz]',CL,'hits are NaN handling and a comment'),no('\\bslp\\b',GO),
 no('SLP|superword',['LeanNative/Transform','LeanNative/Backend']),'yes for unboxed words, bytes and floats without calls; 1 group in 24 programs [run F2]')
R('L18','Loops split over threads',
 no('parallel(ize|ise)|openmp',F),no('parallelize|parloop',['Transforms/Scalar','Transforms/Vectorize'],''),y('tree-parloops.cc',r'^parallelize_loops'),no('paralleli[sz]e',CL),no('paralleli[sz]e',GO),
 fl('Driver/Par.lean',r'^def buildParallel','`--dataflow-workers=W` with `--enable-dataflow`'),'no')
R('L19','Unroll and jam',
 y('unroll_jam.cpp',r'^bool unroll_and_jam','factor 2'),y('Transforms/Scalar/LoopUnrollAndJamPass.cpp',r'LoopUnrollAndJamPass::run','off by default'),y('gimple-loop-jam.cc',r'^tree_loop_unroll_and_jam','from -O3 on'),no('unroll',CL,'hits are stack probes and an elaboration stack'),no('unroll.*jam|\\bjam\\b',GO),
 no('unroll.*jam|\\bjam\\b',T),'no, the pass is off')

# --- memory
R('M1','Locals to registers (mem2reg), aggregates to scalars',
 y('memory.cpp',r'bool sroa\(|sroa'),y('Transforms/Scalar/SROA.cpp',r'SROA::runOnAlloca'),y('tree-sra.cc',r'^perform_intra_sra'),pt('frontend/src/ssa.rs',r'pub fn use_var\(','in the front end only'),y('ssacompile/decompose.go',r'^func decomposeUser\('),
 d('Transform/ScalarJoinArgs.lean',r'^def factor','a pair of scalars passed to a join point becomes two arguments (`edge` rewrites the jumps); `UnboxScalarTuple.lean` removes objects built and released in one function'),'no: the pair lives in an allocated object; three allocations stay although the pair is taken apart at once [run R26]')
R('M2','Dead store elimination',
 y('dse.cpp',r'eliminate_dead_stores'),y('Transforms/Scalar/DeadStoreElimination.cpp',r'eliminateDeadStores'),y('tree-ssa-dse.cc',r'^dse_optimize_stmt'),y('codegen/src/egraph/mod.rs',r'OptResult::DeadStore'),y('ssacompile/deadstore.go',r'^func dse'),
 no('deadStore',['LeanNative/Transform'],'the first stores of an object go only when the whole object goes, row M7'),'yes for plain stores into fresh objects')
R('M3','Store to load forwarding',
 y('dse.cpp',r'fold_fresh_local_loads'),y('Transforms/Scalar/EarlyCSE.cpp',r'AvailableLoads\.lookup'),y('tree-ssa-sccvn.cc',r'^vn_reference_lookup \('),y('codegen/src/alias_analysis.rs',r'pub fn process_inst\('),y('ssa/_gen/generic.rules',r'Load <t1> p1 \(Store'),
 d('Transform/UnboxScalarTuple.lean',r'match u\.lookupObjField\?','fields of an object built in the same function; copies of variables in `CopyForward.lean`'),'yes until a call that may write')
R('M4','Merging narrow stores and copies',
 y('storemerge.cpp',r'merge_constant_stores'),y('Transforms/Scalar/MemCpyOptimizer.cpp',r'tryMergingIntoMemset'),y('gimple-ssa-store-merging.cc',r'^imm_store_chain_info::output_merged_stores'),no('store.?merg|merge.*stores',CL),y('ssacompile/memcombine.go',r'^func combineStores'),
 no('storeMerge|mergeStores',TA),'yes (object headers are still written in two parts [run R26])')
R('M5','Loops that fill or copy to memset, memcpy',
 y('unroll.cpp',r'^bool fill_loops_as_memset'),y('Transforms/Scalar/LoopIdiomRecognize.cpp',r'^bool LoopIdiomRecognize::processLoopStridedStore'),y('tree-loop-distribution.cc',r'^generate_memset_builtin'),no('memset.*loop|loop.*memset',CL),y('walk/range.go',r'^func .*\) arrayRangeClear\('),
 ('branch', 'c8f75ec9:LeanNative/Roadmap/Loop/Lower.lean', r'^def clearItems', '#386; clears a buffer byte by byte and leaves `memset` to LLVM; it recognises no loop'),'only for word loops over bytes')
R('M6','Alias analysis',
 y('alias.cpp',r'compute_roots'),y('Analysis/BasicAliasAnalysis.cpp',r'BasicAAResult::alias'),y('tree-ssa-structalias.cc',r'compute_points_to_sets|compute_may_aliases'),y('codegen/src/alias_analysis.rs',r'fn get_last_store\('),y('ssa/rewrite.go',r'^func Disjoint'),
 no('noalias|aliasAnalysis',['LeanNative/Backend','LeanNative/Transform'],'hits are the syntax, its printer and parser; the lowering never writes it'),'from the shims only; no `noalias`, no fact on unique objects reaches LLVM')
R('M7','Escape analysis, stack in place of heap',
 y('vector_buffers.cpp',r'^bool promote_vector_buffers','buffers of `std::vector` with constant size, 64 bytes together'),y('Transforms/InstCombine/InstructionCombining.cpp',r'visitAllocSite','deletes unused allocations; heap to stack exists but is off by default'),y('tree-ssa-dce.cc',r'^valid_new_delete_pair_p','deletes unused allocation pairs'),no('escape',CL,'hits are text escapes'),y('escape/escape.go',r'^func Batch'),
 ('partial','LeanNative/Transform/UnboxScalarTuple.lean',r'^def eliminateDeadTupleDrop','an object that is built, read and released in straight-line code is removed; no escape analysis, nothing goes on the stack; default'),'no: `lean_alloc_small_object_core` and `lean_dec_ref_cold` are opaque to it')
R('M8','Reference count pairs, reuse',
 no('refcount|retain|release_pair',F),y('Transforms/ObjCARC/ObjCARCOpts.cpp',r'^bool ObjCARCOpt::PerformCodePlacement','Objective-C counts only'),no('reference.?count.*(pair|elim)',G),no('ref(erence)?.?count',CL,'hits count uses inside the compiler'),no('ref(erence)?.?count',GO,'hits count uses inside the compiler'),
 d('Transform/PerceusReuse.lean',r'^def perceusCode','count pairs through `cancelReadOnlyBorrow?`'),'no: after inlining it sees loads, tests and stores of the count and keeps them')
R('M9','Boxing of scalars',
 no('unbox',F),no('\\bunbox',LT),no('\\bunbox',G),no('unbox',CL),pt('walk/convert.go',r'^func .*\) dataWord\(','small values without allocation'),
 d('Transform/UnboxScalarTuple.lean',r'\(\.unbox s\'\) \[src\] k','unboxing of a value boxed in the same function; join points by `ScalarJoinArgs.lean`; whole functions only by `ClosureUnbox.lean`, not wired'),'no')

# --- calls, module
R('I1','Inlining',
 y('inline.cpp',r'inline_calls'),y('Transforms/IPO/Inliner.cpp',r'InlinerPass::run'),y('ipa-inline.cc',r'^inline_small_functions'),y('codegen/src/inline.rs',r'pub\(crate\) fn do_inlining|fn do_inlining'),y('inline/inl.go',r'^func TryInlineCall'),
 d('Transform/InlineCases.lean',r'^def inlineCodeRound','internal, not recursive'),'yes for our own functions with internal linkage and for the shims')
R('I2','Partial inlining, guard before the call',
 y('inline.cpp',r'guard_inline'),y('Transforms/IPO/PartialInlining.cpp',r'PartialInlinerImpl::run','off by default (`Passes/PassesOptions.td:75`)'),y('ipa-split.cc',r'^split_function'),no('partial.*inlin',CL),no('partial.*inlin',['inline','ssa']),
 no('partialInline|guardInline',T),'no, the pass is off by default')
R('I3','Specialising a function for a constant argument',
 y('constants.cpp',r'propagate_constant_arguments'),y('Transforms/IPO/FunctionSpecialization.cpp',r'FunctionSpecializer::run'),y('ipa-cp.cc',r'^decide_whether_version_node|^ipcp_driver'),no('speciali[sz]e.*function',CL,'hits are a calling convention for stack probes'),no('function speciali[sz]ation',GA),
 no('specializeConst|constArgSpec',['LeanNative/Transform']),'yes for words; stock Lean specialises on type classes and closures before us')
R('I4','Arguments and results in registers in place of memory',
 y('register_args.cpp',r'pass_in_registers'),y('Transforms/IPO/ArgumentPromotion.cpp',r'ArgumentPromotionPass::run'),y('ipa-sra.cc',r'^process_isra_node_results|^ipa_sra_analysis'),no('argument.?promot',CL),y('ssacompile/expand_calls.go',r'^func expandCalls'),
 ('branch', '21c48ede:LeanNative/Driver/FlatLoopsCompile.lean', '^def flatten', '#420; loop variables, 2 to 8 of them; results: none'),'no: the tuple is an object [run R32: 116 ms against 11 ms]')
R('I5','Dead arguments and results',
 no('dead_(param|arg)|unused_(param|arg)|drop_(param|arg)',F,'an unused argument is still computed and passed [run R33]'),y('Transforms/IPO/DeadArgumentElimination.cpp',r'DeadArgumentEliminationPass::run'),y('ipa-sra.cc',r'^process_isra_node_results','with the marks set at `desc->locally_unused = true`'),no('dead.?arg|unused.?param',CL),pt('deadlocals/deadlocals.go',r'^func Funcs','locals'),
 no('deadArg|dropArg',['LeanNative/Transform']),'yes for internal functions')
R('I6','Joining identical functions',
 y('pipeline.cpp',r'&& same_body\('),y('Transforms/IPO/MergeFunctions.cpp',r'MergeFunctions::runOnFunctions|MergeFunctions::run','off by default (`Passes/PassesOptions.td:60`)'),y('ipa-icf.cc',r'^sem_function::merge'),no('identical.*function',CL),no('identical.*function|merge.*functions',GA,'hits are about type equality and linker symbols'),
 no('sameBody|mergeFunctions',T),'off by default')
R('I7','Function facts (reads only, no capture, no throw)',
 y('alias.cpp',r'^void compute_write_summaries'),y('Transforms/IPO/FunctionAttrs.cpp',r'addMemoryAttrs|addNoCaptureAttrs|addCapturesAttrs'),y('ipa-modref.cc',r'^analyze_function'),pt('codegen/src/inst_predicates.rs',r'^pub fn is_pure_for_egraph','per instruction'),pt('ssacompile/writebarrier.go',r'^func needwb','for barriers'),
 no('memory\\(read|nocapture|captures\\(|readonly',['LeanNative/Backend'],'hits are the syntax, its printer and parser; the lowering never writes it'),'yes for bodies it sees; nothing for the big-number and allocation calls [run R25]')
R('I8','Devirtualisation, known closures',
 ('run','callargs.c','','a function pointer known inside one function becomes a direct, inlined call [run R33]; the line that does it was not located: neither a line nor a search stands behind this cell'),y('Transforms/IPO/WholeProgramDevirt.cpp',r'^bool DevirtModule::run\('),y('ipa-devirt.cc',r'^possible_polymorphic_call_targets'),no('devirtual',CL),y('devirtualize/devirtualize.go',r'^func StaticCall'),
 u('Transform/ClosureUnbox.lean',r'^def rewrite\?','closure arguments unboxed'),'no: closures are applied by `lean_apply_n`')
R('I9','Profile use',
 y('profile.cpp',r'^int attach_profile'),y('Transforms/Instrumentation/PGOInstrumentation.cpp',r'annotateAllFunctions'),y('tree-profile.cc',r'^tree_profiling'),no('profile.?guided|\\bpgo\\b',CL),y('pgoir/irgraph.go',r'^func New\('),
 no('profile-use|profile-generate|\\bpgo\\b',['LeanNative/Driver','LeanNative/Backend']),'would work with `-fprofile-use`; nobody passes it')

# --- how the optimiser is kept right
R('Q1','Checker between passes',
 y('print.cpp',r'^void verify\(const Function'),y('Passes/StandardInstrumentations.cpp',r'VerifyInstrumentation'),y('tree-cfg.cc',r'^verify_gimple_in_cfg'),y('codegen/src/verifier/mod.rs',r'pub fn verify_function'),y('ssacompile/check.go',r'^func checkFunc'),
 no('verify|checkModule|wellFormed',['LeanNative/Transform'],'`runPipeline` applies the passes one after the other and tests nothing between them. Each pass has a preservation theorem, checked by Lean when lean-native itself is built; that is no test at run time. The lowered LLVM module is checked once, after all passes (`moduleOk`)'),'not covered by our proof; trusted')
R('Q2','Record of missed optimisations with a reason',
 pt('../driver/facts.cpp',r'^void not_inlined','facts and decisions as JSON, see out/1'),y('Transforms/Vectorize/LoopVectorize.cpp',r'OptimizationRemarkMissed|reportVectorizationFailure'),y('tree-vect-loop.cc',r'MSG_MISSED_OPTIMIZATION'),no('missed.?optimi[sz]ation',CL,'hits are one comment'),pt('logopt/log_opts.go',r'^func LogOpt','JSON log'),
 no('missedReason|refusalReason',['LeanNative/Transform']),'`-Rpass-missed` would report on our text; not used')
R('Q3','Equality graph with cost',
 no('\\be-?graphs?\\b|equality.saturation',F),no('\\be-?graphs?\\b|equality.saturation',LT),no('\\be-?graphs?\\b|equality.saturation',G),y('codegen/src/egraph/cost.rs',r'struct Cost'),no('\\be-?graphs?\\b|equality.saturation',GO),
 u('Transform/DagLand.lean',r'^def produce','a graph of shared terms with checked rewrites, not a full equality graph; run by `lean-native optimize` only'),'no')

# More places for the lean-native cells, checked in the same way as those of the second review.
def MORE(i,*refs): next(r for r in ROWS if r['id']==i)['extra']=[('lean-native',)+re.match(r'(\S+):(\d+) (.+)','LeanNative/'+x).groups() for x in refs]
MORE('M1','Transform/ScalarJoinArgs.lean:57 def edge','Transform/ScalarJoinArgs.lean:64 .jmp j [x,y]','Transform/UnboxScalarTuple.lean:139 .alloc dst tag objs scalars k')
MORE('M3','Transform/UnboxScalarTuple.lean:130 lookupScalarField?','Transform/CopyForward.lean:44 def forward')
MORE('M8','Transform/PerceusReuse.lean:27 cancelReadOnlyBorrow?','Transform/PerceusReuse.lean:101 .reuse dst slot')
MORE('M9','Transform/UnboxScalarTuple.lean:106 .box s','Transform/ScalarJoinArgs.lean:91 def factor')
MORE('V2','Transform/DagLand.lean:260 def step','Transform/CongruenceDag.lean:245 checkDagStep')
MORE('V6','Analysis/AiPccJoin.lean:110 def ana')
MORE('L14','Transform/NatCountdownSpec.lean:39 def loop','Transform/NatCountdownSpec.lean:57 def candidate')
MORE('L18','Driver/Par.lean:308 def tryBuild')
MORE('I8','Transform/ClosureUnbox.lean:56 def specialize?')
MORE('Q1','Transform/Pipeline.lean:43 def runPipeline','Transform/Pipeline.lean:67 def optimizeModuleCore','Transform/Pipeline.lean:79 theorem optimizeModuleCore_eq')

# --- second review (F2, `../loops/rows.json`, same pins): 12 families merged into the rows above.
# Refs: 'column file:line word'. Each is checked: the file and the line exist, the word stands within 3 lines.
def F2(i,fam,by,decision,refs):
    r=next(r for r in ROWS if r['id']==i)
    r['by']=by; r['merge']=dict(family=fam,decision=decision)
    r['refs']=[(c,)+re.match(r'(\S+):(\d+) (.+)',x).groups() for c,x in refs]
PB='Passes/PassBuilderPipelines.cpp:'; LN='LeanNative/'
F2('L16','vectorize','F1 and F2','lean-native cell corrected in both: F1 had named a helper, F2 had put `LowerSimd` behind `--enable-dataflow`, but no driver file calls it',[
 ('FTLC','vectorize.cpp:124 ranges_apart'),('FTLC','vectorize.cpp:254 tiny_trip'),('FTLC','vectorize.cpp:464 try_block'),('FTLC','vectorize.cpp:904 enter_guard'),('FTLC','vectorize.cpp:5034 vectorize_loops'),
 ('LLVM',PB+'1255 LoopVectorizePass'),('GCC','tree-vect-loop-manip.cc:4468 vect_create_cond_for_alias_checks'),('GCC','tree-vect-loop-manip.cc:4508 vect_loop_versioning'),('GCC','passes.def:324 pass_vectorize'),('GCC','opts.cc:692 OPT_LEVELS_2_PLUS_SPEED_ONLY, OPT_ftree_loop_vectorize'),
 ('Go','ssacompile/simdenlarge.go:38 simdEnlarge'),('lean-native',LN+'Dataflow/LowerSimd.lean:52 lowerSimd')])
F2('L17','slp','F1 and F2','same finding; F2 adds cost test and pipeline',[
 ('FTLC','slp.cpp:769 accumulators'),('FTLC','slp.cpp:886 gain > cost'),('FTLC','slp.cpp:915 sums'),('LLVM',PB+'1356 SLPVectorizerPass'),('GCC','passes.def:335 pass_slp_vectorize'),('GCC','passes.def:347 pass_slp_vectorize'),('GCC','opts.cc:693 OPT_LEVELS_2_PLUS_SPEED_ONLY, OPT_ftree_slp_vectorize')])
F2('L9','unroll','F1 and F2','same finding; F2 adds that we switch LLVM off for one loop shape',[
 ('FTLC','unroll.cpp:65 base_unroll_factor'),('FTLC','unroll.cpp:72 max_body'),('FTLC','unroll.cpp:267 try_counted'),('FTLC','unroll.cpp:468 max_trip'),('FTLC','unroll.cpp:1207 max_trip'),
 ('LLVM',PB+'451 LoopFullUnrollPass'),('LLVM',PB+'1276 LoopUnrollPass'),('LLVM',PB+'1377 LoopUnrollPass'),('GCC','passes.def:227 pass_complete_unrolli'),('GCC','passes.def:329 pass_complete_unroll'),('GCC','passes.def:496 pass_rtl_unroll_loops'),
 ('lean-native',LN+'Backend/LLVMLower.lean:250 applyLatchMarks'),('lean-native',LN+'Tests/CountdownNoUnrollTests.lean:5 unroll.disable')])
F2('L19','unroll_jam','F2','taken from F2; it was a part of L10',[
 ('FTLC','unroll_jam.cpp:363 unroll_and_jam'),('LLVM',PB+'1273 enable_unroll_and_jam'),('LLVM',PB+'1373 enable_unroll_and_jam'),('LLVM','Passes/PassesOptions.td:81 "enable-unroll-and-jam", "false"'),('GCC','passes.def:302 pass_loop_jam'),('GCC','opts.cc:707 OPT_LEVELS_3_PLUS, OPT_floop_unroll_and_jam')])
F2('L11','unswitch','F1 and F2','same finding; F2 adds the levels',[
 ('FTLC','unswitch.cpp:13 max_growth'),('LLVM',PB+'433 SimpleLoopUnswitchPass'),('LLVM',PB+'608 NonTrivial'),('LLVM',PB+'617 NonTrivial'),('LLVM',PB+'1320 NonTrivial'),('GCC','passes.def:298 pass_tree_unswitch'),('GCC','opts.cc:713 OPT_LEVELS_3_PLUS, OPT_funswitch_loops')])
F2('L14','widen','F1 and F2','F1 kept for lean-native: F2 has "none", but `NatCountdownSpec` does it for one shape',[
 ('FTLC','widen.cpp:269 nsw'),('FTLC','widen.cpp:461 widen_sign_extensions'),('FTLC','widen.cpp:463 widen_counted_extensions'),('FTLC','widen.cpp:631 retire_narrow_counters'),('FTLC','widen.cpp:639 nsw'),
 ('LLVM',PB+'438 IndVarSimplifyPass'),('LLVM',PB+'613 IndVarSimplifyPass'),('GCC','passes.def:339 pass_iv_optimize'),('lean-native',LN+'Backend/ExtAttrs.lean:88 widenFn')])
F2('V15','narrow','F2','taken from F2; V11 stays for integers, where F2 names `narrow_low_half_arith` only',[
 ('FTLC','narrow.cpp:299 float_phi_webs'),('FTLC','narrow.cpp:372 narrow_floats'),('LLVM','Transforms/InstCombine/InstCombineCasts.cpp:2305 visitFPTrunc'),('LLVM',PB+'1499 Float2IntPass'),('GCC','match.pd:10863 double_value_p'),('GCC','match.pd:11138 newtype'),
 ('Go','ssa/_gen/generic.rules:1388 Sqrt32'),('lean-native',LN+'IR/LCNFIngest.lean:131 Float/Float32')])
F2('V4','reassoc','F1 and F2','F2 kept for Cranelift, a clearer place',[
 ('FTLC','reassoc.cpp:13 max_leaves'),('FTLC','reassoc.cpp:15 assoc_vop'),('FTLC','reassoc.cpp:31 assoc_op'),('FTLC','reassoc.cpp:136 reassociate_loop_chains'),('LLVM',PB+'400 ReassociatePass'),('LLVM',PB+'571 ReassociatePass'),('GCC','passes.def:269 pass_reassoc'),('GCC','passes.def:359 pass_reassoc'),
 ('Cranelift','codegen/src/opts/cprop.isle:187 associative'),('Cranelift','codegen/src/opts/cprop.isle:246 Reassociate across'),('Go','ssa/_gen/generic.rules:1252 Reassociate'),('Go','ssa/_gen/generic.rules:1255 Reassociate'),('lean-native',LN+'Transform/WordPeephole.lean:280 reassociation')])
F2('C3','ifconvert','F1 and F2','same finding; F2 adds places',[
 ('FTLC','ifconvert.cpp:21 hoistable'),('FTLC','ifconvert.cpp:113 RareChains'),('FTLC','ifconvert.cpp:299 if_convert'),('FTLC','ifconvert.cpp:599 branch_loaded_steps'),('FTLC','ifconvert.cpp:723 branch_recurrent_selects'),
 ('LLVM','Transforms/Vectorize/VPlanPredicator.cpp:1 VPlan predicator'),('GCC','passes.def:101 pass_phiopt'),('GCC','passes.def:321 pass_if_conversion'),('GCC','passes.def:487 pass_rtl_ifcvt'),('Cranelift','codegen/src/opts/selects.isle:1 rewrites'),('Go','ssacompile/branchelim.go:27 branchelim'),('Go','ssacompile/phiopt.go:34 phiopt')])
F2('M7','vector_buffers','F1 and F2','F2 kept for FTLC (F1 had the capture facts only)',[
 ('FTLC','vector_buffers.cpp:20 vs_budget = 64'),('FTLC','vector_buffers.cpp:142 in_d'),('FTLC','alias.cpp:379 compute_no_capture'),('LLVM','Transforms/IPO/AttributorAttributes.cpp:6154 AAHeapToStackFunction'),('LLVM','Passes/PassesOptions.td:21 AttributorRunOption::NONE'),('LLVM',PB+'899 attributor_enable'),('LLVM',PB+'1094 attributor_enable'),
 ('GCC','tree-ssa-dce.cc:301 OPERATOR_NEW'),('GCC','tree-ssa-dce.cc:829 OPERATOR_NEW'),('Go','ir/cfg.go:8 MaxStackVarSize'),('Go','ir/cfg.go:19 MaxImplicitStackVarSize'),('Go','base/debug.go:95 VariableMakeThreshold')])
F2('L3','licm','F1 and F2','same finding; F2 adds places and counts',[
 ('FTLC','licm.cpp:98 dereferenceable_at'),('FTLC','licm.cpp:200 may_write_memory'),('FTLC','licm.cpp:205 hoist_into_guard'),('FTLC','licm.cpp:338 hoist_loop_invariants')]+[('LLVM',PB+n+' LICMPass') for n in ('425','431','599','605','1318')]+[('GCC','passes.def:'+n+' pass_lim') for n in ('137','279','314','340')]+[
 ('Cranelift','codegen/src/egraph/elaborate.rs:139 loop-invariant'),('Cranelift','codegen/src/egraph/elaborate.rs:258 enable_licm'),('Cranelift','codegen/src/egraph/elaborate.rs:695 elaborate_licm_hoist'),('Go','ssacompile/licm.go:42 licm')])
F2('L1','tailrec','F1 and F2','F1 kept for Cranelift, which has explicit tail calls; the accumulator is row L2',[
 ('FTLC','tailrec.cpp:134 eliminate_tail_recursion'),('FTLC','tailrec.cpp:214 Op::Add'),('FTLC','tailrec.cpp:225 Op::Add'),('LLVM','Transforms/Scalar/TailRecursionElimination.cpp:96 NumAccumAdded'),('LLVM',PB+'563 TailCallElimPass'),('GCC','tree-tailcall.cc:63 accumulators'),('GCC','passes.def:105 pass_tail_recursion'),('GCC','passes.def:250 pass_tail_recursion')])
