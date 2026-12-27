# F2 out/1: checking of moves and edges
**Verdict: FTLC's move check is a debug aid, not a guarantee: absent from release builds, x86-64 only, and it missed three of the four faults I planted. Ours is
proved and always on, but has no parallel moves and no general flow graph. `ParallelMove.lean` proves a checker for both. Wiring it pays only once we spill or split.**
FTLC at 2233c557, lean-native at cabc1177. **[run]** = checked by a run; everything else is by reading.
## What FTLC does
- `backend/moves.h:9-29` orders the moves: emit one whose destination nobody still reads, else call the target's `cycle` (exchange or scratch register).
- `arch/x64/codegen_check.h` runs the plan on symbols: each place starts with its own token (`ck_at` :54), moves and swaps carry tokens (:60, :65), a folded load needs its
  registers untouched (`ck_load` :70). At the end each wanted destination must hold its source's token (`ck_end` :82). `ck_edges` :31: no edge's moves twice or never.
- Callers in `arch/x64/codegen.cpp`: edges `resolve_parallel` :3540-3633, calls and others `parallel_move` :3926-3950, whole function :3264.
- **Release builds: off.** `FTL_CK` is empty without `FTL_CHECKED` (`codegen.cpp:315-324`). [run] The check's messages are in my checked binary, not in the ordinary one.
- **arm64: none.** `arch/a64/codegen.cpp:997-1005` uses the same `sequence_moves` without any check.
## What it does not establish
1. The frame: `ck_end_edge` :91 reads only the wanted destinations, so a scratch register that holds another live value is not noticed.
2. The instructions: `ck_*` calls stand beside the emitting calls and see the plan. Widths, slot overlap and memory contents are not modelled.
3. The plan: allocation, liveness and `split_moves` (`funcalloc.h:753-789`) are trusted; the wanted list is the list that is emitted.
4. Bypasses: arguments at function entry (`emit_args` :3958, `reg_moves` at :4004 without `ck_begin`, so every `ck_move` returns at once); saves around calls :2450-2469;
   promoted segments :2476-2489, :2689; `store_def_slot` :2112; stack arguments :7381-7393; single return value :7509.

**[run]** 300 random C programs (rotations in loops, calls; `raw/fuzz_moves.py`), `-O2`, against clang `-O0`; each fault in its own copy, with `FTL_CHECKED` on:

| compiler | stopped by a check | wrong result, no message | right result |
|---|---|---|---|
| ordinary; checked, no fault | 0; 0 | 0; 0 | 300; 300 |
| fault `order`: blocked moves are emitted anyway | **300** | 0 | 0 |
| fault `scratch`: edge scratch need not be free (limit 1) | 0 | **165** | 135 |
| fault `emitted`: exchange is noted but not emitted (limit 2) | 0 | **266** | 34 |
| fault `arguments`: entry moves in list order (limit 4) | 0 | **37** | 263 |

I found no real error in FTLC: the checked compiler also accepts its own source at -O1 and -O3 [run].
## What lean-native proves
- `Mach/AssignProof.lean:277` `assign_runs`: a run of the virtual code gives a run of the assigned code that agrees on **all** live registers and on memory: the frame that FTLC lacks.
- Down to bytes: `check` compares the encoding with the given bytes (`X86Lower/Main.lean:87-94`, `ArmLower/Main.lean:48-53`); `check_correct` :421 and :150 speak about the
  machine models. Search is not trusted (`X86Lower/Search.lean:153-179`). So limits 1 to 3 and the bypasses are closed for what it covers.
- **Not covered:** `ρ : R → Nat` is one place for a register's whole life (`Mach/Assign.lean:124`). Edges need no moves, nothing is split, a program that needs more than
  12 word or 15 vector registers is refused (`Search.lean:6-7`), and the code is structured (`Mach/Code.lean:257`), not a graph. Entry moves are a fixed proved list (`moves_do`, `Main.lean:283`).
## The theorem (`ParallelMove.lean`, 484 lines, Lean core only; `parallel-move.bundle` has it as one commit on cabc1177)
- `check_sound`: for every machine that obeys `Machine.law`, accepted code gives each destination its source's **old** value and keeps every other place not named as clobbered, and the rest
  of the state. Registers, slots, swaps, cycles, duplicates, recomputed values. `check_complete`: correct code of moves and swaps is never refused.
- `graph_sound`: if every edge passes, each run of the source graph has a run of the target graph with all live variables in place. Loops, critical edges and phis included.
- [run] Lean 4.37.1 accepts it in 3 s; axioms `propext`, `Quot.sound` (`check_complete` also `Classical.choice`); no sorry or native_decide. Seven accepted and eight refused move examples, among them all 256
  maps of four registers; one good graph and five bad edges. Five faults planted in the file each break proofs; the four in the checker also break examples (`raw/mutants.txt`).
- Assumed: `Machine.law` and the block bodies (`hb`) are hypotheses. No instance for our x86-64 or arm64 model exists yet. The bundle's module is not imported anywhere.
## Record
- **Name**: checked parallel moves. **Source**: idea `codegen_check.h:54-106`; LLVM's `MachineVerifier` and Cranelift's regalloc2 checker are the counterparts (from memory, not looked up).
- **Trigger**: a value that has different places at the two ends of an edge, or a call. **C rule used**: none. **In Lean**: a checked result plus `check_sound`; no guard at run time.
- **Requirements**: places do not overlap (part of `law`); slots mapped and private; expressions read only the places they name (`Local`).
- **Proof route**: `law` for `Mach` steps, then `assign_runs` with a place map per program point. **Stays assumed**: what the machine models assume today.
- **Negative tests**: the refused examples; the faults `order`, `scratch`, `arguments` replanted in our search must be refused by `check`; `emitted` by the byte comparison (`test/Tamper.lean`).
- **Effort** (estimate): 250-400 changed lines for register splits, 600-1000 more for stack slots. Risk low for the first, high for the second: `Before` must own stack memory below RSP.
- **Hypothesis**: 0 % on today's twelve x86 instances, since all fit; it matters if at least 10 % of the loops we want to lower are refused for registers. Refuted if a count of refusals in
  `colour` (place 99) stays under 10 %. **Compile time**: quadratic in the moves of one edge, usually few; not measured.
## Asked of P2 and X1 (I changed none of their files)
1. First count refusals for lack of registers. Under 10 %: do nothing more.
2. Else let the hint carry at each `seq` and loop head a new map `ρ'` and a list of operations; test `check reads ops (L.map fun r => (ρ' r, .loc (ρ r))) clob`; emit `ops` there.
   Needed lemma: `Agree ρ L s t` and an accepted `ops` give `Agree ρ' L s t'`, from `check_sound`. Word and vector registers are separate places.
3. Slots last, with the stack frame in `Before`. Keep the byte comparison: it is what catches `emitted`.

**Taken from FTLC**: nothing. Fault patches in `raw/*.diff` quote single lines of it (MIT, Copyright (c) 2026 Rysana, Inc.).

DONE
