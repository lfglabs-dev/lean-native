# From `K` to ARM64 bytes: design

One theorem for every program of the supported subset. Search is untrusted, a checker is proved.

```
K --comp--> Code VR --optimize--> Code VR --assign ρ--> Code Nat --emit--> List Instr  ==?  decode (bytes)
   (A) any CPU         (O) any CPU          (B) any CPU          (C) ARM64            (D) the model's own decoder
```

## Statements

* **(A)** `comp_runs`: if `k` is supported and `k.inBounds xs`, then from registers that hold the raw
  arguments and a flat memory that holds the inputs there is a run `Runs (comp k) s s'`, and `s'`
  holds `k.denote xs` in register `res` (or in the caller's buffer).
* **(O)** `optimize_runs`: a run of `c` gives a run of `optimize level c` with the same result register and memory.
* **(B)** `assign_runs`: if `assign ρ c out` accepts, a run of `c` over virtual registers gives a run
  of the assigned code over physical registers that agrees on all live registers.
* **(C)** `emit_reaches`: a run of assigned code is matched by the machine, from any place in memory
  where the emitted instructions sit, along every execution.
* **Final** `check_correct`: if `check k hint bytes = true` then for every machine state with `bytes`
  mapped r-x at a 4-aligned address, arguments per AAPCS64 and inputs readable, `StepReaches` a state
  with pc = old x30, the result in x0 (or in the buffer), memory unchanged outside the buffer, and sp,
  x18-x30, d8-d15 unchanged. `compile` = search, encode, `check`; so `compile_correct` is a corollary.
  `k.inBounds xs` stays a hypothesis, as in the LLVM theorem `lower_correct`: no bounds checks and no
  `while_` fuel are compiled.

## Structured code and its runs

`Code R` is generic in the register type `R`: `skip`, `ins`, `seq`, `ite cond`, `loop pre cond body`.
Conditions are fused comparisons, so no flags are visible. Words are 64 bits; a narrow value is kept
zero-extended. A state is `R -> BitVec 64`, `R -> BitVec 128` and a flat memory `BitVec 64 -> BitVec 8`.
`Runs rd wr c s s'` is an inductive big-step relation; loads need `rd`, stores need `wr`. Since it is
inductive, a run is finite, and (B) and (C) are inductions over it, with no termination argument.

## Fewer instructions

`optimize` gives every value a name of its own, so an equal value is computed once, a move is an entry in a table, and
values that do not change in a loop are computed before it. A mask that is only compared, counted or used by `compress`
stays in a predicate register: `test` is `CMPcc`, `count` is `CNTP`. The predicates for 128 bits are made once, at the
start of the function. Loads are not joined, because memory changes. The optimizer needs no check: its theorem holds for all code.

Before a loop, `wanted` also looks at a first result for the loop. A constant that still needs a register there is loaded
before the loop. An access to `b + (i + c)` becomes one to `(b + c) + i`, with `b + c` computed before the loop.

## An entry that writes a Lean array

`Entry/Boxed.lean` (package `entry`) has the entry of `xs.filter p` for a small language of tests `p` (`Compact.Pred`). The
buffer holds the size, the capacity and the word `2 * x + 1` for each kept `x`: what is behind the header of a Lean
`Array UInt32`. The caller writes the header. The input is an array of 32-bit words, not a Lean array.

The SVE version stores 4 words at a time and the base version one, so the words behind the last element differ and
`Rule.same` does not hold. `boxedTask p` is a `Task` of its own that says what is specified, and nothing about the words
behind. `base_kernel` and `sve_kernel` give the `Kernel` contract, and `call_correct` applies without change. The size must be
below 2^60 bytes. `boxed_correct` is the end-to-end theorem for every `p` whose inverses are right; `by3_filter` says that
one of them is `x % 3 == 0`. `BoxedExample` and `BoxedWitness` meet its hypotheses for a linked program.

Neither version clears the buffer (`body_any_kernel`): the contract holds for each content that the buffer can have at the
start. The SVE version has 4 copies of the body of its loop (`K.unroll`, `unroll_exec`). For fewer than 32 numbers it runs
the loop without copies. `test/count.sh` counts the instructions of one call under qemu for some sizes.

## Simulation relations

* **(A)** Each variable has a structured name `var level w i`. A `for_` body gets a new level for its
  counter variable, so shadowing and the restore at the end need no code. Relation: register
  `name (w, i)` is the zero-extended value of `(w, i)`; the bytes at each input pointer are the input,
  the bytes at `out` are private buffer 0. Frame: code writes only the current names, deeper levels and
  temporaries. A variable that is absent reads 0; the hint lists the ones to clear at entry.
* **(O)** `Map e s u`: the table `e` says where the value of each old register is among the new names. `Known e u`: the new
  names hold the values that the table lists for them.
* **(B)** `Agree ρ live s t`: every live `v` has `t (ρ v) = s v`; memories are equal. Liveness runs
  backwards; a loop needs a set that the checker verifies as a post-fixpoint. A definition of `d` may
  share its register with a live `v ≠ d` only if it is the move `d := v`. Dead definitions and moves
  within one register give no code.
* **(C)** Physical register `n` is `xn` (`n < 16`); x16 and x17 are scratch inside one operation; x18
  and up are never written. The machine's memory equals the flat one where `rd` or `wr` holds and the
  initial one elsewhere; permissions never change, so the code stays executable.

## Choices

* The encoder is untrusted: the checker decodes every word and compares, so a changed byte is rejected.
* (B) is separate from (C), so liveness and interference are proved once for ARM64 and x86-64.
* A linear IR was rejected: with structured code each proof is a plain induction, and branch offsets
  appear only in (C).
* No spills at first: a program that needs more than 16 live words is rejected with `none`.
* Clearing the caller's buffer is itself a `Stmt`, so it goes through the same theorem. It is left out if `Mach.fills k` holds:
  a check that every byte of the buffer is written before the end, that the program reads no buffer, and that it has no private one.
  It follows assignments, branches, and loops that write `a` times their step in each round, from a place `a * lower bound + b` on.
  `fills_sound`: then the start content cannot be seen in the result, so `comp_runs` still ends in `K.denote`. No program is
  named; one that the check does not understand is cleared as before.
* `Stmt.alloc`, `Out.buf`, words above 64 bits and more than 8 argument registers are rejected.
* Vectors have 128 bits, in `v16` to `v31`, by NEON. The one exception is `compress`, for 4 x u32 and 2 x u64: SVE
  `PTRUE` with a fixed count, `CMPcc`, `COMPACT`, `CNTP`. The predicate is active in the first 128 bits only and an SVE write
  clears the rest, so the proof holds for every vector length. The cost: a CPU with SVE. `test/` runs 4 vector lengths.
* `compress` with 16 lanes is for LLVM only: ARM vectors here have 128 bits, so `compile` gives `none`.
* Without SVE, compaction is a program of `K` that does not use `compress` (`Programs.compactK`): count the
  dropped lanes before each lane by additions of windows, then move the lanes by 1 and by 2 with `sel` and `shuffle`.
  NEON with a table needs a second mapped object in the theorem.

## Modules

In `LeanNative/Roadmap/Loop/Mach/`, for any CPU:

| Module | Content |
|---|---|
| `Code` | registers, operations, `Code`, `Runs` |
| `Comp` | `comp : K -> Code VR`, the supported subset `sup` |
| `ExpProof`, `VecBytes`, `VecProof`, `StmtProof`, `Main` | (A): words, vectors, statements, `comp_runs` |
| `Full`, `FullProof` | `fills`: the program writes all of the buffer; `fills_sound` |
| `Opt`, `OptValue`, `OptProof` | (O): the optimizer, its values, `optimize_runs` |
| `Assign`, `AssignProof` | (B): the checker for a register assignment, `assign_runs` |

In `verification/machine-code/arm64/lower/`:

| Module | Content |
|---|---|
| `ArmLower/Emit` | instruction selection, branches |
| `ArmLower/{Straight,Bits,OpProof}` | straight-line runs of the model, bit lemmas, scalar operations |
| `ArmLower/{Lanes,Sve,VecOp}` | NEON lanes, SVE `COMPACT`, vector operations |
| `ArmLower/{InsProof,EmitProof}` | (C): one instruction, then branches and loops |
| `ArmLower/Main` | `check`, `Before`, `After`, `check_correct` |
| `ArmLower/{Encode,Search}` | untrusted encoder and register search; `compile`, `compile_correct` |
| `ArmLower/{Programs,Instances,Witness}` | examples, their bytes and theorems, concrete calls, refused bytes |
| `ArmLower/Compress` | compaction with `compress`: programs, bytes, theorems, a concrete call, refused bytes |
| `test/` | random programs under qemu against `K.denote`; every changed byte of the examples |
