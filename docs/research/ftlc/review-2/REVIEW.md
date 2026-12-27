# FTLC at 2233c557: the rest of the IR optimiser and the driver
All FTLC paths are below `src/`. **[run Rn]** = checked by a run (`runs/run.sh`, `runs/output.txt`). Everything without a mark is **read in the source, not run**. gcc and clang-18 are the versions on this machine, not the pinned ones. F2's files (loops, vectors, backend) are not covered.

## 1. Value numbering and memory
**`ir/lvn.cpp:302`.** One walk over the dominator tree with a scoped table that is rolled back on the way up. A load's key contains version numbers for the memory it may see (alias class, type class, 4-byte cell), so a store only raises a number and nothing has to be searched for and deleted. At a join it scans the blocks back to the dominator and gives up above 32.
- *Limits:* 5 narrowed loads, 16 remembered runs of stores, 64 remembered read-only calls. Nothing is numbered across the back edge of a loop, phis are not assumed equal and then checked. LLVM's NewGVN finds more.
- *Simpler than LLVM:* memory state is part of the key; no MemorySSA graph beside the IR.
- *Flaw:* `merge_duplicate_phis` (`:1142`) compares the phis of a block pairwise until nothing changes, so quadratic in the phis per block.
- `propagate_equalities` (`:1244`): after `a == b`, `b` is replaced by `a` where the test holds. For 64-bit values only if both point into the same object (`interchangeable`, `:1230`). That guard exists because of C pointer provenance. Lean machine words need no such guard: equality of words is equality.

**`ir/alias.cpp`.** Per address: a class (own local, global, argument, buffer owner), escape state, offset, stride. Functions get a mask of the parameters they write (`compute_write_summaries`, `:477`), parameters an "is not kept" flag by a greatest fixpoint (`:379`). `MemoryWrites` (`:626-760`) sums up a loop's writes as class bits plus exact byte intervals.
- *C rule:* accesses of different types do not overlap. An `int` load is reused across a write through a `long*`; with `-fno-strict-aliasing` it is loaded again **[run R21]**.
- *Lean replacement:* there are no types on memory to rely on. An exclusive object (reference count 1) shares nothing with another live reference. That is a theorem about the heap model and gives more than the type rule. For shared objects: read only.

**`ir/dse.cpp`.** Within one block an overwritten store goes away; the pattern "store, then both arms of the branch overwrite it" keeps all three stores **[run R13]**. For locals up to 64 bytes it is a real dataflow with one bit per byte (`:39`); if its budget runs out it answers "is read", the safe side. `fold_fresh_local_loads` (`:230`) reads uninitialised locals as 0 **[run R21: `c ? 4 : 0`]**; it cannot arise in Lean, every value is initialised.

**`ir/licm.cpp:338`.** Pure operations are hoisted. A division only if it cannot trap or runs on every entry. A load only if the loop does not write it and the address is known to be readable (own object, or accessed before on every path, `dereferenceable_at` `:98`). `s += *p` ends with one load **[run R21]**. *C rule:* an object's size and lifetime follow from its declaration. *Lean:* the size field of an array object or a bounds guard gives the same fact; `a[i]!` may only be hoisted if `i < size` is known at the entry, because the panic message is visible.

**`ir/storemerge.cpp`, byte loads.** Four byte loads become one load, plus a byte swap for the other order; the shift pattern becomes a byte swap **[run R18]**. In Lean each byte access of a `ByteArray` has its own bounds test, so the bytes must be proved in range first. After that LLVM does the rest.

## 2. Branches and conditions
**Order sets.** `decided_on_edge` (`ir/jumpthread.cpp:143`) codes every comparison as a subset of {less, equal, greater}. A known fact F decides a wanted relation Q: true if F is inside Q, false if they share nothing. One rule replaces the table of all pairs of comparisons. Mixing signed and unsigned keeps only "equal or not" (`:156`). `fold_three_way_compares` (`ir/branches.cpp:1427`) uses the same idea for results in {-1, 0, 1}. *C rule:* none. **The best candidate for one theorem in this delivery.** LLVM keeps the facts of a branch in ConstraintElimination, LazyValueInfo and CorrelatedValuePropagation.
- What it decides **[run R19]**: `a<b` removes later tests `b<=a`, `a==b`, `a>b`.
- What it misses **[run R19]**: `a>3 && b>a` does not give `b>3` (facts are not chained; clang removes both tests, gcc keeps some). `(x&7)==3` does not decide `x&1` or `x&4` in my test; clang removes both, gcc keeps them. There is code for such masks (`masked_decided`, `:208`), but it did not cover this shape.

**`fold_dominated_branches`** (`branches.cpp:336`): dominator walk with an undo stack of facts from branches, switches and ranges. A relation that holds on every edge into a loop header becomes a fact in the loop. *C rules:* an accessed pointer is not null, `inbounds`, `nsw`. *Lean:* only the first group (facts from tests) carries over; it needs no assumption.

**Jump threading** (`branches.cpp:12`, `:148`; `jumpthread.cpp:362`, `:508`): copies of at most 8 instructions, 32 copies per function, never through a loop header. SSA is repaired by putting the values into a temporary slot and running the ordinary slot promotion. That is simpler than LLVM's SSAUpdater. In LNIR a join point is a function with parameters, so there is nothing to repair.

**Condition chains** (`ir/condchain.cpp`): three or more equalities with constants within a span of 64 become a bit test. **[run R16]**: two constants stay two compares, three become a mask, span 64 yes, 65 no; 4,5,6 becomes one interval test. *C rule:* none.

**Selects** (`ir/ifconvert.cpp:299`): arms of at most 5 instructions, 8 in total, 4 selects. `RareChains` (`:113`) refuses if the arm looks rare and its result feeds the next round of the loop, because then the branch is cheaper than the dependency. `branch_recurrent_selects` (`:723`) turns such selects back into branches. *Flaw:* "rare" is guessed from the form of the test, not measured, unless a profile exists. *C rule:* none in the main conversion.

**Calls that never return** (`jumpthread.cpp:10`, `:36`): found from "no reachable return"; the code after such a call is cut **[run R18]**. In Lean a panic normally returns a default value, so this fits only true unreachable code and calls that exit the process.

## 3. Loops as closed forms, constants, tables
**What becomes a closed form [run R14, values R15]**

| Loop body | FTLC | gcc | clang-18 |
|---|---|---|---|
| `s += 3` | closed (`n*3`) | closed | closed |
| `s |= k` | loop | closed | closed |
| `s += i`, `s += i*i` | loop | loop | closed, behind one test |
| `s *= 3`, `s ^= k` | loop | loop | loop |

`fold_counting_loops` (`ir/constants.cpp:1215`) knows the linear case only. All six are one theorem about repeating a step function; see out/3.

**Constant loops** (`:1121`): run at compile time if at most 256 rounds and 8192 steps: 256 yes, 257 no **[run R14]**. *Flaw:* a sharp edge; one more round and the whole computation stays in the program, without a message.

**Unused loops** (`:1091`): removed only if the end is shown: step 1, or `!=` with an odd step, or `<` with a positive step and no signed overflow. `i += 2` with an unsigned bound and an unused collatz loop are **kept [run R14]**. clang-18 removes both under C's rule that loops make progress; gcc keeps both. So FTLC is the right model for us: end shown, then removed. The leftover is a branch to an empty block in the IR. *C rule:* the signed case only; in Lean a proof that `i + step` does not pass 2^w.

**Tail recursion** (`ir/tailrec.cpp:134`): a self call in tail position, or below an addition, becomes a loop. `n + f(n-1)` yes, `n * f(n-1)` and `x | f(n-1)` no **[run R12]**; gcc converts the product, clang all. *C rule:* none. Correct for every associative operation with a unit; FTLC has one of them. A Lean limit: with `Nat` or strings each step allocates, and a deep recursion that overflows the stack today would then succeed.

**Classifier to table** (`form_value_tables`, `:1794`): a tree of tests on one byte (or a value below 1024) is evaluated for every input and stored as a table. With the classifier inlined: no branch left, where clang keeps 8 to 10 and gcc 3 to 6 **[run R17]**. If each arm returns directly, it is **not** formed: the pass wants one join block with phis (8 branches stay) **[run R17]**. *Flaw:* this makes it depend on whether the function was inlined. *C rule:* none. The proof is evaluation over a finite domain, which suits Lean.

**Searched tables** (`:628`, `:769`): a linear search in a constant sorted table with 8 to 4096 entries becomes a lookup; 7 entries become compares **[run R18]**.

**Division by a value fixed in the loop** (`:492`): 32-bit only. One 64-bit division before the loop, then a multiplication per round; signed only in loops of at most 20 instructions per division **[run R21: no division left in the loop]**. gcc keeps the division in the loop, clang-18 too. *C rule:* division by 0 is undefined; the code only avoids a trap by computing with 1 instead of 0. *Lean:* `x / 0 = 0` and `x % 0 = x`, so the result needs a select on `d = 0`. That select can stand before the loop only if the reciprocal is chosen to give 0 for d = 0. LLVM will not do this for us.

**Constant arguments** (`:1646`): if every caller passes the same constant, it moves into the callee **[run R21]**. Needs the whole program. In Lean: only for private definitions without other uses, and never across an exported C symbol.

## 4. `simplify` and its small domains
`simplify` (`ir/simplify.cpp:1441`) is about 1480 lines of rules by hand, repeated until nothing changes. No table, no stated reason why it ends, no proof. LLVM's InstCombine has the same shape. Our `word-peephole` with one theorem per rule is the better base. Worth taking are the places where **one small domain replaces many rules**:

| Domain | Where | Replaces |
|---|---|---|
| where each byte of the result comes from | `byte_perm` `:368`, `match_bswap` `:433` | all byte-swap and rotate-by-bytes patterns |
| interval test on one value | `range_test` `:698`, `merge_range_tests` `:736` | pairs of `&&`/`||` of bounds |
| `x / C op K` as interval of x, computed in 128 bits | `:2340-2362` | one rule per comparison operator |
| bits known zero, bits needed | `:803`, `:1000`; `ir/extend.cpp:947` | mask and extension rules |
| sign of two values as sign of their xor | `fold_known_compares` `:621` | sign-test pairs |
| remainder test by multiplication with an inverse | `:1500-1580` | `x % C == K` for each C **[run R18: one multiplication, no division]** |

- *Limits:* each analysis is a recursion with a depth of 4 to 8 and no memory, so the same value is analysed again at every use.
- *C rules:* `known_bound` (`:166`) uses `nsw`; exact division by an inverse uses pointer differences. Neither applies in Lean without a proof. The rest is plain modular arithmetic.

**Extensions** (`ir/extend.cpp`, outline read): `drop_undemanded_extensions` passes a mask of needed bits backwards through the graph and drops extensions nobody reads. For us LLVM does this after lowering, on machine words.

## 5. Calls
**Inlining** (`ir/inline.cpp:1427`). Bottom-up over the call graph, in parallel waves. `specialized_size` (`:996`) walks the callee with the constants of this call and counts only what remains. That is a cheap and honest estimate.
- Limits: 60 instructions normally, 12 for a very small callee, 32 for cold sites, 400 for a single call site (1200 in a loop), 4000 per caller. A callee of 60 goes in at two sites, 61 is refused with the numbers in the reason **[run R20]**.
- *Flaw:* the decision is some 15 rules in a row, "if not yet accepted and this, then accept" (`:2130-2260`), each with its own hand-set limit. No common cost value, so a refusal cannot say how far away it was in general.
- *C rule:* none. *Lean:* same theorem as beta reduction; the borrow or own mode of parameters must fit, and so must the reference counts.

**Results in registers** (`ir/register_args.cpp:361`). A two-word struct result needs no memory, three words cost three stores and three loads **[run R18]**. Caller and callee change in one step over the whole program. This is what F5 needs for functions that return a tuple: a worker with scalar results and a wrapper that boxes. Lean has no two-word limit if the lowering returns an LLVM struct; what fits in registers is then LLVM's choice.

**Partial inlining** (`guard_inline`, `ir/inline.cpp:782`): only the callee's first exit test is copied before a recursive call. Small and without C rules; for recursive functions over inductive values it saves the call at every leaf.

## 6. Switches and preparation for code
`SwitchFormer` (`ir/switch.cpp:324-773`) finds trees of tests on one value and rebuilds a jump table. `switch_tree_size` runs the same code in counting mode, so the estimate cannot drift from the real thing: a simple idea worth copying for our decision records. LLVM does the switch work for us. `prepare_codegen.cpp`, `coroutines.cpp`, `target_ops.cpp`, `exception_flag.cpp` serve FTLC's own back end or C++; nothing for us, except that `fold_exception_flag` (`exception_flag.cpp:227`) treats a flag that is only read and written as a dataflow fact. The same would remove repeated "is this module initialised" tests.

## 7. Driver
- **Levels** (`driver/main.cpp:903`): `-O`, `-O1`, `-O2`, `-O3`, `-Og` are the same level 3; `-Os`, `-Oz` are level 2. Less to test than seven pipelines. *Flaw:* `-Og` promises debugging and does not deliver it.
- **Result cache** (`driver/cache.cpp`): key = compiler hash, options, contents of the files read. A candidate counts only if every recorded observation (file, "file was missing", variable) still holds (`:275-295`). At most 8 candidates per key. Unknown `FTLC_*` variables, facts, profiles and timing switch it off (`main.cpp:3472`). Recording "file was missing" is right and easily forgotten: check it in our `Driver/ArtifactCache.lean`.
- **Comparison of levels** (`driver/run.cpp:176`): `--diff-opt` builds the program at `-O0` and `-O3`, runs both and compares output and exit value. It agrees on one program and reports a planted difference **[run R24]**. It tests one input and does not say which pass is guilty.
- **Profile** (`ir/profile.cpp:14-121`): one counter per block; the file starts with a description of the whole program. If one constant changes, the profile is refused with a warning **[run R22]**. Safe, but one edit loses everything; no value profiles, no counts per call target.

## 8. What Lean should take, in order
1. Order sets: one theorem for all decisions of a comparison by a known comparison (section 2).
2. Closed forms by one theorem on repeated steps, with the end of the loop shown (section 3).
3. Small finite functions as tables, proved by evaluation (section 3).
4. Reciprocal before the loop, with an own case for 0 (section 3).
5. Worker and wrapper for tuple results (section 5).
6. Counting by the same code that transforms (section 6), and the comparison of two levels as a test (section 7).

**Avoid:** rule lists without termination measure, analyses without memory, sharp round limits without a report, everything resting on types, `nsw`, `inbounds` or progress of loops.
