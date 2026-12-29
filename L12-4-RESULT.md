# Can `UnpackLoops` do without `ExtFrameOn` and `ObjSetterSpec`? Measurement

**Answer: not in a useful way. Without both assumptions the stage changes nothing in any of the 24 programs.**
I therefore do not prove the restricted stage. `while` needs neither assumption, and it has a gain of its own.

Everything here is measured with a prototype. Nothing new is proved in this delivery.

## 1. What remains

24 programs, two trees: loops alone (b33d19e7) and loops + `while` (f42bfaf7). The reference is the same compiler with the
stage switched off. "Same" means the same LLVM text.

| Rule for the stage | Needs | Loops alone | Loops + `while` |
|---|---|---|---|
| Strict: no call to an outside function while a removed object lives, and no field write by the setter | nothing new | **24 of 24 same** | **24 of 24 same** |
| Strict, but the setter is allowed | `ObjSetterSpec` | 24 of 24 same | 24 of 24 same |
| Strict, and all Nat and range calls count as exact | more than the contracts say | 24 of 24 same | 24 of 24 same |
| Build the removed objects just before such a call | `ObjSetterSpec` | 24 of 24 same | only `bit_count` differs |
| As delivered | both | 6 programs change | 7 programs change |

The third row is an upper bound. The real contracts hold only for numbers below 2^63, which the compiler cannot know.

What is lost, against 42f987d3 (thin LTO, medians, one fixed CPU):

| Program | Cells: 42f987d3 | `while`, no stage | Stage as delivered | Time: `while`, no stage | Time: as delivered |
|---|---|---|---|---|---|
| `bit_count` | 3621 M | 2014 M | 96 M | 0.707 | 0.098 |
| `union_find` | 6.31 M | 6.31 M | 4.21 M | 0.991 | 0.826 |
| `bst_insert` | 1.97 M | 1.97 M | 0.77 M | 0.986 | 0.955 |
| `graph_bfs` | 2.31 M | 2.31 M | 2.01 M | 0.992 | 0.962 |
| `edit_distance` | 1.74 M | 1.74 M | 1.63 M | not timed | not timed |
| `wordcount` | 3.05 M | 3.05 M | 2.95 M | not timed | not timed |
| `priority_queue` | 25.5 M | 19.7 M | 19.7 M | 0.898 | 0.899 |
| `rle` | 4.09 M | 4.09 M | 4.09 M | 0.894 | 0.912 |

- The gains of `priority_queue` and `rle` come from `while` alone. The stage adds nothing there.
- "Build before the call" gives `bit_count` 153 M cells and time 0.120. It avoids `ExtFrameOn` but still needs `ObjSetterSpec`.

## 2. Why nothing remains

- Lean keeps the tuple of a loop allocated through the whole body, to write the new values into it. The body calls outside
  functions in that time, for example `Array` functions, `Nat.add` or an allocating function.
- The range object lives through the whole loop, and every round calls `Nat.decLt` and `Nat.add`.
- The old laws cannot carry such a call. `count_laws` in the delivered proof shows it: a function that returns the number of
  objects in the heap obeys `ExtRenameOn` and `ExtDeadOn`, but gives another answer when one object is missing.

## 3. Task 2: the setter

- **Leaving alone loops that use the setter** loses every gain of the stage.
- **Other operations in our IR:** none has the meaning of this field write. `reuse` also releases the old fields, and
  here the program has already released them. A new instruction would change the semantics that locked statements use.
- **The assumption is less new than it looked.** On 42f987d3 the ingest theorem already assumes `ShimAgree`. Its field `oset` says
  that `lean_native_rt_ctor_set` does what `heapObjSet` defines. By reading, `ObjSetterSpec` goes further in two ways: it
  also covers a stored pointer to a freed object, and it says that the call has no other result. `ExternDet`, also on the
  base, may give the second. I have not proved either point.

## 4. A better idea: end the life of the tuple before the body

Lean's option `compiler.reuse false` removes the field writes. The tuple is freed before the body and built again after it.
With the strict rule, which needs **no** new assumption, and with the range kept as a real object, against 42f987d3:

| Program (with `while`) | Cells | Time | For comparison: `while` alone |
|---|---|---|---|
| `bit_count` | 612 M | **0.329** | 0.707 |
| `priority_queue` | 8.2 M | **0.817** | 0.898 |
| `rle` | 4.3 M | 0.918 | 0.894 |
| `json_parse` | 31.9 M | 1.195 | 1.046 |
| `utf8_decode` | 54.0 M | 1.233 | 1.003 |
| `merge_sort` | 24.6 M | 1.460 | 0.990 |

- As a setting for the whole program it is bad: `bst_insert` goes from 2.0 M to 27.5 M cells and `graph_bfs` from 2.3 M to 22.6 M.
- It could pay only as a choice per loop. The compiler would need both versions of a loop and would keep the
  new one only where it allocates less. That is new front-end work, and the second version comes from Lean's compiler
  with another option. **I have not built it.**
- Loops alone gain almost nothing this way: only `wordcount` changes, by 0.4 % of its cells against the same option without the stage.

## 5. The theorem

The statement I would prove for the strict rule. It is **not proved**, and it is only worth proving together with part 4:

```lean
theorem runModule_refines {A : String → Bool} {ext : ExtOracle}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (plan : Module → Plan) {m : Module}
    (hCalls : extCallsIn A m = true) (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => unpackAdm f ps r e h ∧ objAdm f ps r e h) m (runModule plan m)
```

It is the present theorem without `hset`, `hA` and `hF`. `optimizeAll_refinesUp_checked` would lose `hF`, `hstore` and `hA`.

## 6. Decision for the owner

I recommend **`while` alone on 42f987d3, without `UnpackLoops`**: no new law about C functions, and most of what `priority_queue`
and `rle` gained. It gives up the gains of `union_find`, `bst_insert` and `graph_bfs` and most of that of `bit_count`.

The other choices are part 4 as a separate project, or the stage with one or both assumptions as delivered before.

## 7. Next

- `json_parse` is 4.6 % slower with `while` alone, so the stage is not the cause. `utf8_decode` is not slower against
  42f987d3 in this run (1.003). I look for the cause now.
- Then the `while` commit goes on 42f987d3 and is tested there.

## Limits

- Cells are exact counts of Lean allocations, up to ±1. A few counts failed at random. For the numbers used here I have at
  least one successful count.
- Times are 7 to 11 runs per program, with one function order each. The order test comes with task 3.
- `while` changed in the front end only. Its times here are from the tree f42bfaf7 with the stage off, not yet from 42f987d3.
