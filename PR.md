# Loops keep their state in registers, and `while` loops become native

A loop over several variables reaches our code as a function that takes and returns a tuple. The new stage `UnpackLoops` passes the fields instead. It runs before `optimizeModule`, and only on loops where the search shows a saved cell.

The last commit lets the toolchain's own `while` loop through to our backend. Without it, most of the gain of the first
five is out of reach. Please merge without squashing. This replaces #420.

Base: `proofs/inline-check` (5c6c8eca).

## Why the loops can be trusted
- `optimizeAll_refinesUp_checked` covers a whole build in one theorem: this stage and then the stages of `optimizeModule`. Its premises are laws of the runtime and checks that evaluate to `true`; it speaks about calls that `startAdm` admits. `loop_build` shows on one oracle and one loop that the premises hold together.
- The search (`Analysis/UnpackPlan.lean`) is not trusted. `runModule_refines` holds **for every plan**.
- No new trusted file. `TRUSTED.md` gets one paragraph for two laws about C functions, and one for `while`.

## The two laws
- `ObjSetterSpec`: the contract of `lean_native_rt_ctor_set`, a function of the runtime that this stage calls.
- `ExtFrameOn A`: a function in `A` does not need cells that it cannot reach from its arguments. The stage removes cells, and the present laws compare only heaps with equally many cells. `count_laws` proves that the new law does not follow from them.

`ExtLocal` is no longer assumed; it is derived. As for `ExtDeadOn A`, `unbox` of a pointer, `ptr_eq` and `st_ref_ptr_eq` cannot be in `A`: the theorem assumes all laws for one `A`, and each of the three breaks one of them.

## Please check
- `verification/continuity` fails until reviewers have read the change of `TRUSTED.md` and set `TREE` and `TRUSTED_TEXT`.
- No ordinary program meets `extCallsIn A` unless `lean_native_rt_apply_*` is in `A`, because all of them print through a closure. With it, 24 of 24 do. The theorem of the base branch asks the same.
- All 24 also call `lean_native_rt_get_stdout`, which returns a fixed address held by a C global. Taken literally it breaks `ExtRenameOn` for every `n₀` (a premise of the base branch too) and `ExtFrameOn`. So the check is true for these programs, but the laws are not literally true for that `A`.

## `while`
Lean runs every `while` through `repeatM.erased` of `Init/While.lean`, a `partial def`, so its copies count as unsafe.
`LCNFIngest.whileCopy?` accepts a copy only if the original comes from that module in the toolchain, has the code that
this compiler was built with, and is not redirected by `implemented_by`, `extern` or `csimp`, and if Lean's own record
says that the copy was made from it for a safe function. The copy is then lowered and checked like any other code.
All other `unsafe` declarations are refused with the same message as before.

- For a loop that ends, the theorem above applies with the same premises.
- For a loop that does not end, nothing is proved: the semantics describes only runs that end. Three tests compare the
  output with stock Lean and check that the program keeps running.

## Effect on the 24 ordinary programs, against the base
| | Loops alone | Loops + `while` |
|---|---|---|
| same executable as the base | 18 programs | 10 programs |
| `bit_count` | same file | cells −97 %, time −90 % |
| `union_find` | cells −33 %, time −11 to −13 % | the same cells, time −12 to −13 % |
| `bst_insert` | cells −61 %, time −4 to −5 % | the same file as loops alone |
| `priority_queue` | same file | cells −23 %, time −10 % |
| `rle` | same file | time −13 to −15 % |
| `utf8_decode`, `json_parse` | same file | **about 5 % slower** |
| `knapsack` | same file | **3 to 7 % slower**, close to the noise |

Smaller changes of cells with loops alone: `graph_bfs` −13 %, `edit_distance` −6 %, `wordcount` −3 %. Compile time with
loops alone: 1.9 % more on average, at most 6 %. With `while`: 5.7 % more on average, at
most 18 % (`bit_count`).

## Tests
- `Tests/UnpackLoopsTests.lean` compares one large program and small ones with stock Lean: output, error output and exit
  code. It also checks which loops are split and which must stay whole.
- `Tests/WhileLoopTests.lean` has what must be refused (own functions under the same name, an own `Init/While.lean`, a
  changed body, redirections, loops in unsafe functions, another unsafe loop of the toolchain), a loop with effects and
  the endless loops.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
