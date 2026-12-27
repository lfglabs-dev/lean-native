# The law `ExtFrameOn A` and the contract `ObjSetterSpec`

Both are **assumptions about C code**, premises of the joined theorem `optimizeAll_refinesUp_checked`. They are not
axioms and nobody has proved them of the C runtime. They are the same at b33d19e7 (loops) and f42bfaf7 (loops + `while`).
`UnpackLoops` removes tuple and range objects from loops, so C functions are called on a heap with fewer objects.

**Recommendation: accept both, together with the test in part 4.** `ExtFrameOn` is a real addition to the trust.
`while` needs no further law, but it does have losses, see part 5. **New while I wrote this:** `get_stdout` does not fit the laws,
old or new, and all 24 benchmarks call it, see part 4. The user should know this before the decision.

## 1. The exact statements

`LeanNative/Proofs/Passes/UnpackExt.lean`; `hide` and `Same` are in `HiddenCells.lean`. `setter` is `lean_native_rt_ctor_set`.

```lean
def hide (G : Addr → Bool) (h : Heap) : Heap := { h with cells := h.cells.filter fun c => !G c.1 }
def Same (G : Addr → Bool) (h h' : Heap) : Prop := ∀ a, G a = true → h'.lookup? a = h.lookup? a

structure Apart (G : Addr → Bool) (vs : List Val) (h : Heap) : Prop where
  vals : ∀ a, .ptr a ∈ vs → G a = false
  cells : ∀ a o, h.lookup? a = some o → G a = false → ∀ b, .ptr b ∈ o.objs → G b = false
  old : ∀ a, G a = true → a < h.nextAddr
  pos : CellsPos h
  nodup : KeysNodup h

def ExtFrameOn (A : String → Bool) (ext : ExtOracle) : Prop :=
  ∀ (fn : String) (args : List Val) (h : Heap) (G : Addr → Bool) (Q : Val → Heap → Prop), A fn = true →
    ext fn args h Q → Apart G args h →
    ext fn args (hide G h) fun v h' => ∃ h₁, Q v h₁ ∧ h' = hide G h₁ ∧ Same G h h₁ ∧ Apart G [v] h₁

def ObjSetterSpec (ext : ExtOracle) : Prop :=
  ∀ (a : Addr) (w : BitVec 64) (v : Val) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop),
    h.lookup? a = some o → o.rc = 1 → w.toNat < o.objs.length →
    (ext setter [.ptr a, .word .i32 w, v] h Q → Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })) ∧
    (o.tag < 244 → o.objs.length < 256 → isObjVal v = true →
      Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }) → ext setter [.ptr a, .word .i32 w, v] h Q)
```

- **`ExtFrameOn`:** take away objects (`G`) that a function in `A` cannot reach from its arguments. It still works, gives a
  result that it could also give with them, does not change them, and returns and stores no pointer to them.
- **`ObjSetterSpec`:** on a live object with one reference and an index in range, the setter puts the value in that field and
  changes nothing else. It is only promised to work for an object value, a tag below 244 and at most 255 fields.

## 2. Why the old laws do not give them

- **`ExtRenameOn`, `ExtDeadOn`:** they compare two heaps whose live objects match one to one. They say nothing when one is missing.
  The witness `count_laws`: a function that returns the number of objects in the heap obeys both, because other addresses or
  freed objects do not change the number. Hide one unreachable object and the answer changes. So it breaks
  `ExtFrameOn`. This is proved in Lean, for these two laws together.
- **`ObjExt`:** it speaks about one heap at a time: results and fields declared as objects are objects. It never compares two heaps.
- **`SetterSpec`:** it speaks only about the setters of scalar fields.
- **`ObjSetterSpec`:** the general laws say that a function acts alike on related heaps, not what the setter stores. A setter
  that does nothing also acts alike on related heaps. The stage must know the value, because it replaces a later read of the field.

The last three points are reasons in words, not Lean theorems.

## 3. Could the stage do without `ExtFrameOn`?

| Way | Speed | Proof work | Result |
|---|---|---|---|
| a. Keep the cells as unreachable ones in the heap relation | no cost | already done (`Rel n₀ ρ G hR hO`) | enough inside the module, **not** at a C call |
| b. Restrict the calls while a removed object would still live | loops with other calls stay as they are; loss **not measured** | a new check in the stage, a proof that it covers the life of each hidden object, a new simulation at calls | possible, removes the law |
| c. One stronger law | no cost | a new relation, and changes where the old laws are used (`ExtRenameOn` is named in 21 files, `ExtDeadOn` in 5) | fewer names, not less trust |

- **a.** At a C call the real function runs on the new heap, where the objects are missing. Something must connect that call with the
  call on the old heap, and that is the law. Without it the theorem could only speak of "the C function with
  extra objects added", which is not the function that runs.
- **b.** Only functions with an exact contract (the Nat and range shims, the setters) could be called in that time.
  All 24 benchmark programs call closures (`lean_native_rt_apply_*`) somewhere; I did not count in how many of the improved loops.
- **c.** `ExtLocal` already is "rename + hide" in one statement, and `extLocal_extOn` proves it from `ExtRenameOn` and
  `ExtFrameOn`. Taking it as the assumption hides the new part in a longer law. To include `ExtDeadOn` as well, the relation
  must also allow freed objects that share an address.

I advise the separate law: it is short, it can be tested alone, and the Lean witnesses show what it adds. If it is not wanted, way b is
the one to take, after a measurement of what it loses.

`ObjSetterSpec` can only be avoided by leaving alone each loop that writes a tuple with this setter. That cost is not measured either.

## 4. Which real C functions could break it

By reasoning about the C code; not proved and not tested. "Table" is the closed list in `Backend/RuntimeAbi.lean`.

| Functions | `ExtFrameOn` | What to do |
|---|---|---|
| Heartbeats, allocator and process memory statistics | **broken**: fewer allocations give another number | not in the table today; must never be in `A` |
| `ptr_eq`, `st_ref_ptr_eq`, address as a number | holds, but they break `ExtDeadOn` or `ExtRenameOn` | already have to stay out of `A` |
| `get_stdout`, `get_stderr` | false if `G` holds the stream object, which C reaches through a global | **open point, see below** |
| `io_getenv`, `io_rename`, `io_mono_*_now` | they do not look at unrelated objects | the clock and the file system are not in the heap model |
| Closures, `apply_*` | as good as the code inside the closure | **the widest assumption**: it covers every closure that is called. All 24 benchmarks need it in `A`; the older laws ask the same |
| Tasks | other threads and the task manager are not in the model | no task function is in the table; keep them out of `A` |
| Out of memory, stack overflow | outside the model | none |

**Open point: `get_stdout`.** It returns the address of an object that a C global holds. Two laws do not fit that, taken literally:
- `ExtRenameOn A ext n₀` for every `n₀`, the premise that the base branch has too: after a renaming the function would have to
  return the renamed address, but it returns the same one.
- `ExtFrameOn`: `G` may hold the stream object, because no argument reaches it.

All 24 benchmark programs call `get_stdout` to print. My "24 of 24" in RESULT.md only says that the check `extCallsIn A` is
true when `A` holds every name but `unbox`, `ptr_eq` and `st_ref_ptr_eq`. For such an `A` the laws are not literally true of the C runtime.
So for whole programs the theorem is evidence about the stage, not a guarantee about the real run. I missed this before.
The new law did not start it, but it adds a second place. I know of no wrong output from it: the stage hides only objects that
it removed itself, never the stream.

Possible repair, **not done and not proved**: let the laws speak only about renamings that keep the objects from before the
start, and about `G` with objects made after it. The proof already knows both facts (`Fixes n₀ ρ`, `Rel.low`), but the laws must
then also say that the stream is older than the start, and the later stages use `ExtRenameOn` for every `n₀`.

`TRUSTED.md` in the bundle does not name this point. I left the harvested commits alone; proposed sentence for the paragraph on the
laws: "`lean_native_rt_get_stdout` and `lean_native_rt_get_stderr` return the address of an object held by a C global, so
taken literally they meet neither `ExtRenameOn` for every `n₀` nor `ExtFrameOn`."

**A test like #451** (I cannot see #451 from here; this follows your description). For each function of the table:

1. Build the arguments twice. In one run also allocate N objects that the arguments do not reach, for N = 1 and a large N.
2. Make the same call. Compare result, arguments and reference counts by structure, not by address.
3. Check that the extra objects have the same contents and reference counts, and that nothing reachable from the result or
   the arguments points to them.
4. Vary the size classes, and free some objects first, so that the allocator reuses addresses.
5. Positive controls that the test **must** report: a heartbeat reader, and a C function that returns the number of live objects.
6. For `lean_native_rt_ctor_set`: read the field back; all other fields, the tag and the extra objects are unchanged.
7. Closures: try some fixed ones. Clock: compare only the kind of the result.

Such a test samples. It can find a broken function; it cannot prove the law.

## 5. What it gains

Time is new / base, first with thin LTO and then without; cells are allocated objects; 24 programs. Details are in RESULT.md.

| | Loops alone (b33d19e7) | Loops + `while` (f42bfaf7) |
|---|---|---|
| Executable identical to the base | 18 of 24 | 10 of 24 |
| `bit_count` | identical | **0.098 / 0.100**, cells 3621003805 → 96010403 |
| `union_find` | **0.870 / 0.893**, cells −33 % | 0.867 / 0.881 |
| `rle` | identical | 0.875 / 0.850 |
| `priority_queue` | identical | 0.903 / 0.904, cells −23 % |
| `bst_insert` | 0.951 / 0.958, cells −61 % | same as loops alone |
| `graph_bfs` | 0.982 / 0.992, cells −13 % | about 1.00 |
| Slower | none found | `utf8_decode` **1.055 / 1.048**, `json_parse` **1.050 / 1.043**, `knapsack` 1.03 / 1.07 (near the noise) |
| Compile time | +1.9 %, at most +6 % | +5.7 %, at most +18 % (`bit_count`) |

**"No losses" is true for loops alone, not for loops + `while`.** The law is the same price for both: loops alone buy mainly
`union_find` and `bst_insert`; `while` adds the factor of ten in `bit_count`, and the three slower programs.
