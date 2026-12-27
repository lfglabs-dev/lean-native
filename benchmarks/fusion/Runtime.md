# What the fold diagnostic can establish about runtime calls

Run `bash benchmarks/fusion/check.sh` from the repository root on x86-64
Linux after building `LeanNative` and `lean-native`. It defaults to the project
and lean-sys olean roots; set `LEAN_PATH` for an isolated build. This is the
non-timing regression step in the non-blocking Tier-1 benchmark job. It runs
the shadow self-test, batch (including proof rejection), linked pair, primitive
caller and replay diagnostics. It does not run the separate stock-only C smoke
test, annotation inventory or any performance measurements.

`calls.py` inspects trusted fixtures and a fresh private view of Lean 4.37.1.
`standardC` joins a saved mono external name to the toolchain's standard C
extern entry and impure parameter signature. Like Lean's `LCNF/EmitC.lean`
standard extern path, it skips erased and void slots. It records no signature
when the entry or signature is unavailable. A missing signature is not a pass.
Neither an empty `indirect` result nor an external signature rules out a
callback inside native code. These are not observations of the linked program.

## Shadow decision records

Each original `calls.py` row contains `shadowDecision`; join the alternative by
`visibility` and its `root` in the same run. Both rows identify the checked
equation and its collected axioms, checked here against `Gate.allowedAxioms`.
`impureSignature` records all impure slots before C argument filtering. A
borrow difference rules out assuming an unchanged caller convention; it is
not a rejection of recompilation. Equal printed types and flags do not prove
ABI compatibility. `observedBlockers` identifies the side of each failed
screen. The test-only module replay never substitutes for production replay.
Even an empty blocker list leaves executable equivalence, linked identity and
profitability unestablished. Costs are null and the original always wins;
the diagnostic does not authorize installation. Experimental direct-private and
module replay results are deliberately excluded from `observedBlockers`.

`#trial_fold off rank_sites` invokes `OrderedOffers.rank` on all local offers
at each site rewritten by the proof experiment. `sourceRanking.siteRanks` is in
visitor order, paired with `proofPaths` by index. The latter records the longest
ordinary chain used for proof exploration, **not** a cost winner. A null selection
keeps the original expression. Site offers are not whole-definition alternatives,
and their costs cannot be added to estimate whole-program cost. The uncalibrated
model supplies no measurements; enabling registration together with `rank_sites`
is rejected. `batch.py` checks an Array with two prefixes and a loop candidate.

## Optional whole-process cost screen

With `LeanNative.Driver.Optimize` built and on `LEAN_PATH`, run
`taskset -c 4 python3 -B benchmarks/fusion/order_trial.py --generated --screen`
(choose an available CPU). Run `python3 -B benchmarks/fusion/test_cost_screen.py`
for the synthetic controls without timing. This is separate from `check.sh`.

The open `order_report` experiment explicitly registers the trial only in B.
All builds include generation and use stock EmitC, not the standalone LNIR
link below. The screen passes the 11 shuffled A/A2/B blocks (one shared A
per block) to `Optimize.benchmarkGate` after validating exits and equality of
outputs. Work checks compare input arguments, not instrumented work counts.
`CostScreen.lean` uses the driver's integer median and permille conventions;
the gate compares medians, **not** the median of paired ratios. Slowdowns
clamp to zero gain; inspect the signed direction in `median_relative_time`.
The spread of control medians is not a confidence interval. Build times and
sizes are separate observations. A pass cannot price either of the two sites
individually, transfer to another regime or authorize production installation.

## Manual Array regime screen

With the same `Optimize` build and CPU pin as above, run
`taskset -c 4 python3 -B benchmarks/fusion/regimes.py`. One synthetic program
has two reductions: increment then sum, and a sparse filter followed by a
rolling hash. This is not a two-program sample. Runtime dispatch explicitly
chooses the fixture; the compiler's rule selection does not use fixture names.
`A` and `A2` must be byte-identical; `B` registers both generated equations.
The script checks the emitted closure targets, not post-LTO instruction traces.

Each mode uses sizes 16 and 65536, with 50000 and 16 rounds respectively.
`fresh` constructs an array from a changing seed each round; `shared` reuses a
single input. Whole-process times include construction, destruction, runtime
startup and dispatch. The small shared filter input has no hits. Compare only
within each case: ownership is not isolated from construction, selectivity,
cache behavior or seed changes. For each case the harness shuffles A/A2/B,
checks three edge sizes, discards one warmup block, then measures eleven blocks.
A gate pass for a single regime is not a model or installation permission.

### Runtime selectivity sweep

Add `--selectivity --shuffle-seed 187` to the `regimes.py` invocation and
repeat with `--shuffle-seed 3391`. This runs one parameterized filter/hash
reduction, not additional programs. The shuffle seed changes case and block
order only. Each process receives a runtime limit from 0, 1, 4, 16, 64, 128,
256. It keeps values whose low byte is strictly below that limit. The limit
is captured once in the closure; check the partial application target in
EmitC for each build. Inputs remain 65536 elements for 16 rounds, with the
same seed sequence at every threshold within each usage. `filterHits` counts
actual retained elements over all rounds in one process, recomputed by the
independent reference. The gate checks size and rounds; the Python harness
supplies the same mode, usage and limit to every build in the block.

Changing selectivity changes branch behavior and how often the rolling hash
runs, not just intermediate allocation. This parameterized predicate also
has a different closure from the fixed sparse predicate. Compare A and B
**within** each threshold, not absolute times against the earlier fixture.
In the two #492 shuffles, at limits 0/1/4 the shared-input paired medians
were 2.4–6.4% slower; fresh inputs showed no clear effect. Rejection by the
gate alone does not establish a slowdown: the loss is visible in the shared
raw ratios. At the sampled limits from 16 through 256 both usages passed the
gate, with small gains at 16. The two shuffles test repeatability on one
host, not generalization to other
inputs, architectures or compiler versions. No observed boundary is a rule
for the optimizer.

### Matched predicate outcomes

Use `--patterns --shuffle-seed 187` and repeat with `--shuffle-seed 3391`.
Both runs use the same data but different timing orders (in contrast to the
two #491 runs, which used the same shuffle). For each runtime limit, both
layouts are built once per process. `mixed` uses the original 65536 values;
`grouped` uses a stable partition with matches first. This preserves even the
order of the accepted values passed to the hash. Both reuse one array for 64
rounds. `filterHits` covers all rounds; `expectedTransitionsPerArray` counts
adjacent changes in the modeled predicate, excluding round boundaries. Neither
is a hardware counter. Edge sizes check cross-build agreement only; the Python
reference checks every measured output against the original accepted sequence.
The script and Lean fixture hashes identify the two input files, not a build
attestation.

Compare paired runtime ratios within each layout. Construction, layout
selection, memory locality, closure dispatch and process overhead remain in
the timings. Changing input order need not change branch misses, or even
produce a machine branch. No causal inference about branch prediction follows
without inspecting the optimized code and collecting independent evidence.

### Stock code generation check for the pattern screen

From the repository root on x86-64 Linux, with GNU `nm` and `objdump`, run
`python3 -B benchmarks/fusion/codegen.py /path/to/saved-patterns.json`.
This rebuilds A and B via `regimes.build`, requires their executable hashes
and the two fixture file hashes to match the supplied run, and inspects the
linked boxed roots. It separately emits optimized **pre-link** LLVM from the
same generated C. Both implementations can occur in pre-link IR, so follow
local direct calls from the selected root, not a module-wide string search.

For the #493 builds the original filter helper calls `lean_array_push` and
another helper performs the rolling hash. Despite its `sparseHash` name the
latter is called from the threshold implementation. The fused helper contains
both the predicate and hash update. In the linked image both boxed entries
contain a byte load, compare and conditional jump; only the original contains
a direct push call. The original calls out to the hash helper, whereas the
fused entry contains the shift and adds itself. Boxed symbol sizes therefore
do **not** measure total implementation sizes.

These are deliberately version-specific text checks, not a general LLVM
parser or machine-code verification. An absent pattern is a diagnostic error
rather than evidence of a compiler bug. The saved JSON is trusted input;
hashes check reproducibility, not provenance or timing validity. No claim
about dynamic call counts, branch misses, all allocations or causal speedup.

### Conditional source visits, not runtime costs

Run `python3 -B benchmarks/fusion/work.py 65536` from the repository root,
optionally adding `--retained 278` as a hypothetical **per-fold** output
count for each filter. Run `python3 -B benchmarks/fusion/test_work.py` for
controls. This offline probe re-elaborates `Regimes.lean` in `off rank_sites`
mode. `conditionalVisits` follows the order of each rank's `alternatives`.
No timings, target costs or implementation authorizations are supplied.

For one full List/Array producer and fold, count one abstract unit for each
element visited by each traversal. Evaluate `IR08.Work` separately at two
cardinalities: `n` for the producer traversal and `m` for the fold. Use its
map node only as the unit input traversal, not as a representation of filter
semantics. The fused traversal visits `n`; in the Regimes filter fixtures its
conditional hash updates still number `m`. `Work.lean` proves the difference `m` in this model and the
conditional bounds, plus the filter count identity for List and Array.
For map, `m = n`; for filter/filterMap without a supplied count the reported
original interval is `[n, 2n]`. A supplied count is an assumption, not inferred
from the source or a measured run. Without region information, multi-stage paths return null rather than zero.
Specialized loop lowering is not modeled in either mode.

The counts assume a complete traversal. They do not model nested callback
work, execution effects, allocation, sharing, bytes, vectorization or elapsed
time. In particular #494's push call site is not a dynamic counter, and a
smaller visit count cannot override the negative timing evidence in #492–493.

### Partial fusion in a common source region

`python3 -B benchmarks/fusion/work.py 10 --chains` runs `Chains.lean` in
`off rank_sites` mode. Compare each alternative with the **same** longest
ordinary proof path at that site. The region stops at that path's input,
including when discovery stops at a shared binding or its fuel limit. The
argument is the hypothetical cardinality **there**, not necessarily at the
function input. In `shared` it describes `ys`; computing the shared filter
is outside the model. Never sum these local counts as whole-function work.

For source cardinalities `n → a → b → c`, output sizes in proof order are
`[c,b,a]`. Original visits are `n+a+b+c`. Fusing just the outermost producer
removes `c`, not `a`. `FoldWork.prefixDelta` proves the arithmetic identity
for any vector and prefix, not a refinement theorem about traversals. The
adapter accepts only nonempty prefixes of supported same-family paths.
`stageOutputBounds` and optional complete `region.outputs` vectors are in
source order. The latter are assumptions checked for length, nonincrease and
map equality, not for feasibility under a particular predicate. The CLI uses
bounds only. Map preserves both endpoints; a selective stage can drop all or
keep all. The removed interval is computed from the same stage scenarios,
not by subtracting unrelated extrema. These summaries neither estimate
allocation and callback costs nor choose a prefix.

### Stock push observations, not allocation counts

Run `python3 -B benchmarks/fusion/storage.py` on Linux x86-64. This is a
separate diagnostic link, **not** the timed binary. The harness compiles the
producer definitions from `Regimes.lean` through `#trial_fold off`, then calls
both boxed entries directly. The linker wraps `lean_array_push` only for
observation; calls outside the observation window go straight to the runtime.
The wrapper saves scalar metadata and an integer address, not a reference
that would change exclusivity. The C harness checks hash values and the
surviving input alias, and Python checks all hit counts and the 96-case matrix
at `-O0` and `-O3 -flto=thin`. The two levels must agree.

`shared` describes the **input** at the boxed call. The `full`, `nonexclusive`,
`changed` (address), `grew` (capacity) and `last_capacity` fields describe the
**filter output** at wrapped pushes. Zero last capacity means no observed push
when `pushes` is zero. In the pinned runs every original hit caused one push;
the first push used a nonexclusive empty array. Only full-buffer pushes changed
addresses and grew capacity in this filter. A separate spare-capacity control
shows why that is not universal: a shared destination changes address even
when not full; its exclusive counterpart does not. No trial pushes were seen.

`Wave1Specs.arrayCowPush` models an exclusive update to the same abstract
cell and a shared copy path, not physical capacity or the persistent empty
array. These observations do not connect that model to linked C. Neither an
address change nor growth measures allocator calls, copied bytes or peak live
memory. The wrapper does not count boxing, other allocation paths, or any
calls inlined away before linking. Successful fixture calls only; no claims
about resource failure, concurrency or real-world profitability.

### Conditional destination capacity model

`python3 -B benchmarks/fusion/storage.py --model` compares the two linked
optimization levels byte for byte, then checks the common rows against
`PushModel.lean`. It adds 306 single pushes: requested capacity 0 through
16, initial size 0 through the request, exclusive and shared. The probes
use immediate elements and check the returned contents and retained alias.
The model uses the measured starting capacity `c` and size `s`, not the
reservation request. For this pinned stock runtime the hypothesis is:

| Destination | Address changes | Capacity grows to `2c+2` |
| --- | --- | --- |
| Exclusive | `s = c` | `s = c` |
| Nonexclusive | always | `2s ≥ c` |

Otherwise capacity is unchanged. For example, with capacity 8 a shared
push at size 3 changes the address but keeps capacity 8; at size 4 it
changes the address and grows to 18. An exclusive push at either size reuses
capacity 8. This describes the two expansion paths seen in `lean_array_push`
and `lean_copy_expand_array` in the linked x86-64 disassembly. It is not
a portable ABI guarantee. In particular **full is not necessary for growth**
when a destination is shared.

For the 96 filter rows, replay one step per original hit (zero for the trial),
assuming a persistent empty destination and exclusive results thereafter.
Compare aggregate events and last capacity, not a per-event trace. `fits`,
`reuse` and `sharedGrowth` are theorems about this natural-number model with
valid inputs, successful allocation and no machine overflow assumed. They do
not prove the C implementation, connect addresses to `Wave1Specs` cells, or
infer bytes allocated or elapsed time. The nonexclusive class includes the
persistent empty array as well as arrays with a retained reference.

### Cumulative occupied slots at address changes

In `storage.py --model`, `prior_slots` sums the pre-push size whenever the
filter destination address changes. Count each event once, even when both
ownership and capacity require a new destination. Keep the newly appended
elements (`pushes`) separate. Repeated changes may count a given element
multiple times. These are **not** measured copies, bytes, allocator traffic,
reference-count operations, unique elements or peak memory.

For the modeled filter sequence only (initial capacity zero, first destination
persistent, later ones exclusive), `PushModel.accounting` proves that final
capacity covers the push count and equals `priorSlots + 2 * grew`. A full
buffer of size `s` grows by `s + 2`, while an exclusive spare-capacity push
adds neither prior slots nor capacity. `summary_eq` relates the tail-recursive
reporting loop to this recurrence. The wrapper computes the slot sum from
sizes and observed addresses, not from final capacity. Do not apply this
identity to arbitrary producers: nonexclusive spare-capacity pushes in the
separate controls can change address without growing at all.

### Conditional storage beside traversal work

Run `python3 -B benchmarks/fusion/resources.py 65536` from the repository
root, optionally with `--retained 278` or `--chains`. Run
`python3 -B benchmarks/fusion/test_resources.py` for regression checks.
The adapter adds `conditionalStorage` to each diagnostic rank without changing
any costs, selections or proof paths. It builds one **source-order** stage
table per site. `originalStages` and `candidateStages` refer to zero-based
positions, not rule names: repeated maps are distinct stages. Each candidate
entry aligns with one alternative. An empty index list means no producer
stage remains inside the region; null means unsupported, not zero work.
No tables are summed across alternatives or sites. Shared dependencies
outside a region stay outside it.

Only an `Array.foldl_filter` stage with a known output count receives
`PushModel.summary` totals, under the explicit persistent-empty-then-exclusive
scenario. For unknown selectivity retain the bounds and leave totals null:
the scenario label describes a hypothesis, not a measured or computed count.
`resources.py --chains` does not accept stage sizes; the chain filter output
is unknown except for empty input. Without `--chains`, a multi-stage path
with a single-stage estimate fails with `missing chain bounds`.
Map, filterMap, List and specialized loop storage have no model here. Replay
is bounded to one million pushes per distinct count; larger exact counts fail
rather than silently truncating. No assertion is made that any particular
backend will materialize these stages, use this stock policy, or leave other
storage untouched. A removed stage is not a prediction of total allocation
savings; in particular `[]` does not mean an allocation-free program.

### Screening before source ranking

Run `python3 -B benchmarks/fusion/admission.py` at the repository root.
`AdmissionCases.lean` re-enumerates the four offers for the trusted `pipeline`
fixture. It requires unique matching rule paths in enumeration order before
associating scenario data with those offers. This checks local correspondence
in a fixed fixture; a path is not a portable identifier for a proof or binary.
Only the ordinary full chain is the subject of the named trial equation.

The hypothetical ceiling of ten slots applies **per retained producer
destination**, not to peak memory, the input, or allocation elsewhere. With
unknown stage outputs, the two partial prefixes have unknown capacity status.
Assuming all three stage sizes are ten, the stock filter scenario predicts
capacity 14, exceeding ten even if the remaining map capacity is unknown.
The ordinary full chain retains no producer inside the region, so that one
check passes vacuously. Loop lowering has an unknown layout. In both scenarios
all executable statuses and costs are unknown. No offer is selected. Keeping
the original is a fallback, not a certificate that it meets the ceiling.

`FusionAdmission` masks a raw price before `OrderedOffers.rank` unless both
checks pass. The lemmas show that a known violation fails and that an
eligible price requires both checks to pass;
they do not establish that status inputs are trustworthy. Synthetic controls
exercise blocked but cheap alternatives, exact-limit acceptance, unknown
baseline and prices, and ties. No fabricated prices enter the reported rows,
no theorem is registered for rewriting, and the adapter returns no code.

### Whole-definition admission diagnostics

With the driver path set as for `calls.py`, run from the repository root:

```sh
rows=$(mktemp) && python3 -B benchmarks/fusion/calls.py > "$rows" &&
python3 -B benchmarks/fusion/pair_screen.py < "$rows" && rm "$rows"
python3 -B benchmarks/fusion/test_pair_screen.py
```

Use a single trusted run, not concatenated reports. The adapter pairs by
visibility and root and rechecks the shadow decision against both bodies.
It carries site rankings through unchanged, without revalidating their source
or using them to screen individual offers. There is only one compiled pair per
whole proposal, even for the two sites of `report`. No per-site capacity bound
is lifted to a whole-definition bound. No artifact authentication is implied.

`fail` means at least one diagnostic blocker (including unconfirmed stock
replay), **not** demonstrated miscompilation or effects. Even a clean pair
is `unknown`, never `pass`. A signature change is reported separately; it
neither certifies adaptation nor proves incompatibility. `noDiagnosticPrice`
shows this status mapping always masks a price, even given a passing resource
check and a hypothetical known price. No evidence is sent to installation.

### Decoding one imported list helper

Run `lean benchmarks/fusion/ReverseMono.lean` at the repository root on the
pinned toolchain. This independent probe reads saved monomorphic LCNF for
`List.reverse._redArg` and `List.reverseAux._redArg` from its Lean import.
It checks the entry, both branches, erased slots, argument flow, fresh binder
IDs and returns. The decoder admits a small family of recursive calls; only
`takeTail = true, takePush = true` is the expected step. Two in-memory mutants
keep every direct callee but recur on the original input or discard the new
accumulator. On `[1,2]` the first exhausts the model budget, the second returns
`[]`, and the stock decoding yields `[2,1]`.

`ReverseMono.exactBudget` proves the expected recurrence succeeds with
`length + 1` helper invocations including the empty case, and fails with
`length`. `ReverseMono.result` proves the decoder's pure list evaluator
returns `List.reverse` conditional on the two shape checks. It is not a
correctness theorem for LCNF semantics. The checks on actual declarations
run in `run_meta`, not as kernel proofs of those premises. This does not
check type annotations, link the probe to a particular compilation, or cover
borrow inference, RC, allocation, stack, effects, or the linked implementation.
The original `outsideQuiet` blockers and all admission decisions stand.

## Open report, both bodies

The four external leaves outside `Gate.quiet` have the following metadata.
These names are test expectations, not an admission list. `tobj` can denote a
tagged immediate or a pointer; a borrow bit alone does not establish lifetime.

| C entry | Parameter types | Borrow bits | Result |
|---|---|---|---|
| `lean_nat_mul` | tobj, tobj | true, true | tobj |
| `lean_mk_empty_array_with_capacity` | tobj | true | obj |
| `lean_array_push` | obj, tobj | false, false | obj |
| `lean_array_to_list` | obj | false | tobj |

## Existing evidence and gaps

- `LeanNative/Semantics/Wave1Specs.lean` defines `arrayCowPush` and proves
  `arrayCowPushContract_posWitness`. `LeanNative/Proofs/Wave1SliceWorldLoweringProofs.lean`
  connects the modeled push to `sliceExtCall`. This is a useful starting point
  for shared versus exclusive arrays, not a proof of the linked C function.
- `LeanNative/Proofs/Replace/ArrayWrapperProof.lean` assumes an `empty` contract
  with size and fresh allocation conditions for a different wrapper. Its scope
  excludes out-of-memory termination. The pinned `include/lean/lean.h` explicitly
  panics for a non-scalar capacity. Do not silently drop size and resource assumptions.
- Conversion to a list needs element order and an ownership account for each
  retained element and the consumed array. Multiplication must cover both
  immediate and large naturals, including allocation. Slot types prove neither.
- `scripts/check_runtime_abi_sync.py` compares the project's shim declarations
  against `LeanNative/Backend/RuntimeAbi.lean`. It normalizes both `lean_obj_arg`
  and `b_lean_obj_arg` to pointer slots. In `runtime/lean_native_rt.c`, the
  `lean_native_rt_nat_mul` and `lean_native_rt_nat_sub` forwarders, for example, spell both
  inputs `lean_obj_arg`, whereas the corresponding stock header functions use
  `b_lean_obj_arg`. The typedefs have the same C representation. This is an
  annotation discrepancy, not evidence of an actual reference-count error.
  The stock C fixture is not evidence that these project forwarders are used.

## Source annotation inventory

Run `python3 -B benchmarks/fusion/borrow.py` from the repository root with the
pinned toolchain. This complements the ABI checker by comparing the literal
parameter typedefs on the 18 `lean_native_rt_nat_*` direct forwarders against
`include/lean/lean.h`. This is a naming group, not a Lean type classification:
`lean_nat_abs`, for example, takes an integer. The script checks the expected
one-line syntax and argument order and exercises three in-memory mutations.
Differences are **reported**, not treated as tool failures.

On 4.37.1, 14 forwarders (26 slots) spell standard arguments where the stock
function spells borrowed: `abs`, `dec_lt`, `div`, `gcd`, `land`, `log2`, `lor`,
`lxor`, `mod`, `mul`, `pow`, `shiftl`, `shiftr`, `sub`. The other four (`add`,
`dec_eq`, `dec_le`, `to_int`) agree. This checks source text, not preprocessed
C, actual caller RC operations or linked behavior. No annotation is changed.

## Caller-side ingestion regression

With the driver oleans on `LEAN_PATH`, run `lean --run benchmarks/fusion/Caller.lean`
manually from the repository root. This elaborates the trusted `CallerCases.lean`
fixture and runs `ingestLocalImpureModule`. It checks the complete initial LNIR0
bodies and parameter borrow bits of seven functions and five boxed entry points.
The checks intentionally pin the toolchain's inferred borrowing and RC order.

- The product and square call the multiplication shim without surrendering the
  borrowed inputs, even when both arguments are the same variable. Allocation
  similarly borrows the capacity.
- Array push and conversion pass owned inputs directly. The explicitly borrowed
  variants increment each consumed argument before the call.
- The boxed wrappers accept owned arguments and decrement them after calling
  the borrowing functions.

This is evidence about compiler output on small functions, not a check of the
fold callers, later transformations, actual linked code, or shim behavior.

## Linked caller smoke test

On x86-64 Linux, `lean --run benchmarks/fusion/Caller.lean --linked` also
runs `optimizeModuleCore`, emits the module through `ExtAttrs.emitModuleLLVMExtAttr?`
(including LLVM print/parse and extension attribute checks), and uses `BuildExe.compileGenerated`
to combine it with `runtime/lean_native_rt.c` as bitcode. `leanc` links that
object with `LinkedCaller.c`, without any stock C version of the Lean fixtures.
Both `-O0` and `-O3 -flto=thin` must execute successfully.

The C harness exercises all twelve entry points, including a large natural
multiplied by a small one, a square, a scalar array element and a retained
heap element. It checks values, aliases, and selected exclusivity observations
after dropping results. This is a manual standalone link, not the CLI build,
its classification and fallback logic, an authenticated binary, a complete
RC check, or evidence that the whole fold uses this route.

## Generated List pair

On x86-64 Linux, with `LeanNative.Driver.BuildExe` and its dependencies built
and their olean roots on `LEAN_PATH`, run `python3 -B benchmarks/fusion/pair.py`.
It builds the trial tools in a temporary directory, then uses the same standalone
link path with `PairCases.lean` and `LinkedPair.c`. `#trial_fold off no_choice`
generates and proves the alternative without registering it. After adding each
equation and before any trial registration, `Generate.lean` checks Lean's
`collectAxioms` result against the three standard axioms used by
`Gate.allowedAxioms`. The optional `no_choice` flag further restricts this to
`propext` and `Quot.sound` for this pair. This narrower budget is not suitable
for every fixture: `labelSum` in the diagnostic suite depends on `Classical.choice`.
`batch.py` checks that `ProofBudget.lean` produces the expected rejection
for a transitive choice dependency. Imported metadata remains trusted. This
axiom check does not implement the production gate's separate checks for
unsafe, partial or opaque dependencies. A later section activates
only its equality via `[local csimp]` for three test callers. The fixture checks the named
equation, distinct root call lists, ownership conventions and no ingestion
fallback. Helper names pin a compiler regression test, not a selection rule.
The original also uses the imported stock List reverse helper.

**The direct calling conventions differ.** `total` consumes the list, but
`total.trialFold` borrows it. The boxed trial consumes it. A symbol swap based
only on the Lean equation would overlook the caller's ownership obligations.
The harness explicitly honors each convention, checking independent expected
sums for lengths 0, 1, 4 and 256, shared list contents and selected exclusivity
observations. The input at index `i` before reversal is `2^64` when `3 ∣ i`,
otherwise `i`; each term contributes one more than its input value.

### Recompiling callers instead of swapping symbols

The same `total xs` expression is compiled before, inside and after the local
rule. All three in-section callers target the trial; only `duringTrial` changes
its inferred parameter from owned to borrowed. For callers with a fixed `@&` input, the
control increments the input before calling `total`; the rewritten version
needs no increment. The three generated boxed callers each decrement after
the borrowed call.

The `@[export]` controls exercise the opposite constraint: Lean 4.37.1's
`LCNF/InferBorrow.lean` keeps their inputs owned. `ownedBefore` passes the
input to the consuming original, whereas `ownedDuring` calls the borrowing
trial and decrements the input afterwards. Initial LNIR checks pin all ten
caller bodies. `pair.py` exercises these entries with the same C assertions
in separate stock EmitC and LNIR binaries, each at `-O0` and `-O3 -flto=thin`.
The self-contained fixture calls need no module data initialization; the stock
link relies on discarding unused initializer sections.

`pair.py` checks the straight-line stock C definitions before linking, including
which target receives the input and the release in `fusion_during`. This is a
pinned EmitC format check, not a C parser. The pair now uses the driver's
strict `ingestValidatedForMode` in LNIR mode. On a second ingestion we remove
just the post-call decrement from `l_ownedDuring` and require the production
validator to reject exactly this declaration. The mutant is never lowered.
This tests agreement with impure LCNF, not correctness of that LCNF itself.

The two links do **not** expose identical symbols. The harness must use the
requested `fusion_before` and `fusion_during` names for stock C but the local
`l_ownedBefore` and `l_ownedDuring` symbols for validated LNIR ingestion. This tests
ownership adaptation, not export-name preservation or drop-in ABI compatibility.

This is scoped compiler rewriting during elaboration, not rewriting previously
compiled code. Changing an inferred caller signature can move the obligation
outward again. It does not prove a general adapter, establish stack safety on
long lists, exercise the hybrid `unmark` step or measure profitability.

## Stock runtime smoke test

From the repository root, with the pinned `leanc` on Linux:

```sh
mkdir -p .lake
leanc -O0 benchmarks/fusion/Ownership.c -o .lake/ownership-o0 && .lake/ownership-o0
leanc -O3 -flto=thin benchmarks/fusion/Ownership.c -o .lake/ownership-lto && .lake/ownership-lto
```

This standalone test links the stock runtime, **not** the project shims or
`order_report`. Three initial capacities × two push sharing states × three
conversion cases (exclusive, shared with either release order) exercise retained
aliases and heap elements. It also checks empty and duplicate-element conversions
and small, overflowing-small and large natural products. `lean_is_exclusive`
checks selected single-threaded lifetime observations, not exact reference
counts, absence of leaks, or multi-threaded behavior. Only successful allocations
are exercised. A pass cannot authorize a replacement.

No replay result here establishes heap refinement, primitive equivalence,
termination, unchanged allocation failure behavior or a safe replacement.
