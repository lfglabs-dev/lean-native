# Instruction forms and the hardware test

Rule: an instruction may be used only after the CPU model and real hardware gave the same results for it.

- `ArmLower/Forms.lean` computes the list of forms by running `emit` on examples, and adds with `Forms.more` the forms that a
  later lowering may use. `Forms.tested` is both, 229 forms, sorted by word, so the table stays valid when `emit` starts to use more of them. A form is an instruction without
  its register numbers and varying constants; the zero register, lane numbers, extension widths and conditions stay. Where
  a field decides what an instruction does, only the values that `emit` uses are merged.
- `ArmLower/FormsProof.lean`, `emit_forms`: for all code that `fit` accepts, every emitted instruction has a form
  in the list of `emit`.
- `ArmLower/FormsTested.lean` compares the words of the list with `test/forms-spark.tsv`, the table that ran on hardware.
  `lake build` of this package fails if they differ (**it fails now**, see "The new list"), if a line has no equal case, a difference or an error, if the file
  is not exactly the heading and one such line of eleven columns for each form, or if one of 26 instructions that `emit` does not give, such as
  `LDUR`, a load that changes its base register or a shift by the whole lane, gets a form of the list or that of its neighbour. The compiler evaluates this comparison; it is not a theorem, and no
  CI workflow builds this package yet.
- `test/Snippets.lean` makes 3060 snippets, up to 12 for a form, more where all constants are tested. They are single instructions
  of the list with random registers (equal ones too), after a comparison if they read the flags; branches run in whole
  programs, forwards and backwards. It exits with 1 if a form, or an end of a range of constants, has no snippet.
- `../difftest/emitted.py` runs them and writes `forms.tsv`: form, constants, the snippets of `cases.py` that contain it,
  the new ones, counts, and a verdict. **`BLOCKED` means: do not use this instruction, report it; do not adapt the
  model or the test.**

Inputs: 16 edge values (0, ±1, ±2, both sides of the sign bits, shift amounts 31 32 63 64 127). Each form that calculates
with two general registers gets all 256 pairs for the first two, a form that reads the flags gets them for the two compared registers (the script checks both); that
holds division by 0 and all 7 combinations of flags that a comparison can give. Other sources get single edge values or random ones;
all shift amounts and `EXT` positions; offsets and 12-bit and 16-bit constants at both ends; masks all, none, alternating,
random; lanes with edge values and equal lanes; unaligned addresses, loads over a page border, address sums that wrap.
Compared: x0 to x27, flags, FPSR, all P and Z registers, 7 KiB of memory.

## The new list: one run is open
The table `test/forms-spark.tsv` is the one of the old list of 188 forms. The list has 229 now: `BIC` of vectors is gone, 42 are
new: `BSL` `BIT` `BIF`; SVE `MUL` `UMAX` `UMIN` of 64-bit lanes with a predicate and `MUL` of SVE2 without one; `XTN` `XTN2`
`SHRN` `SHRN2`; the six SVE comparisons of 32-bit and 64-bit lanes and `CNTP`; `UMULL` `UMULL2` `UMLAL` `UMLAL2`; `UZP1` `UZP2`
`CMTST` of 32-bit and 64-bit lanes; `MLA` `UMAX` `UMIN` `UADDLP` `UADALP` of 32-bit lanes; `LDP` `STP` of two vectors.
Under qemu 8.2.2 all 229 agree with the CPU model (81908 cases, planted fault found). **No hardware has run them.** So the build of
`ArmLower/FormsTested.lean` stops, and it must: do not change that check and do not write lines by hand. Run the commands below, compare
the two files `forms.tsv` with each other, copy one to `test/forms-spark.tsv`, and `lake build` passes.

## Commands on an ARM64 Linux machine
Needs 128-bit SVE vectors, Python 3, Lean by elan, and `clang` and `ld.lld` in `PATH` (the ones of the Lean toolchain do).
On the DGX Spark core 19 is a Cortex-X925 and core 4 a Cortex-A725; both scripts print the MIDR (parts 0xd85 and 0xd87).

    git fetch origin mc/arm64-hw && git worktree add --detach ../arm64-hw FETCH_HEAD
    cd ../arm64-hw/verification/machine-code/arm64/lower
    T="$(ls ArmLower/*.lean | grep -v FormsTested | sed 's|/|.|;s|.lean$||')"   # all modules but the one that reads the new table
    export PATH="$(lean --print-prefix)/bin:$PATH" && lake build $T && mkdir -p ~/hw
    for c in 19 4; do
      QEMU=native CORE=$c sh test/run.sh 1 300 > ~/hw/run-$c.log 2>&1; echo "exit $?" >> ~/hw/run-$c.log
      CORE=$c python3 -I ../difftest/emitted.py native ~/hw/forms-$c 1 5 > ~/hw/forms-$c.log 2>&1; echo "exit $?" >> ~/hw/forms-$c.log
    done
    tail -n 3 ~/hw/*.log
    tar czf ~/hw.tgz -C ~/hw run-19.log run-4.log forms-19.log forms-4.log forms-19/forms.tsv forms-4/forms.tsv

Every log must end with `passed` and `exit 0`. The last argument, 5, multiplies the random states. If a form is `BLOCKED`, also
keep `~/hw/forms-*/parts`: it holds the cases, both answers and the report.
Under qemu: `sh test/run.sh` with `QEMU=path`, and `python3 -I ../difftest/emitted.py path WORKDIR`.

## Results on hardware (the old list of 188 forms and the old snippets)
Run by the native-benchmarks team on a DGX Spark (Linux 6.14.0-1015-nvidia) on 26 December 2026, with the commands above at commit
`11d35e7c` of this branch ([report with logs](https://github.com/Th0rgal/native-benchmarks/pull/7#issuecomment-8085345393)):

| Core | MIDR | Forms that agree | Cases of the forms | Whole programs (`run.sh 1 300`) | Differences |
|---|---|---|---|---|---|
| 19, Cortex-X925 | 0x410fd851 | 188 of 188 | 126620 | 1536 cases | 0 |
| 4, Cortex-A725 | 0x410fd871 | 188 of 188 | 126620 | 1536 cases | 0 |

The planted faults were found on both. The table was the same on both cores: `test/forms-spark.tsv`. No other ARM64 processor was tested.

`Forms.lean` changed after that run. `form` then gave one form to some instructions that do different things. None of these was a
word that `emit` gives. Two examples: loads with pre- or post-index, whether or not they load into their own base register, and
`MVNI` with different constants. An offset that the 12-bit field cannot hold was merged with the offsets that `emit` uses, but no word of that
instruction encodes one. So no form in the table stood for an instruction with another meaning. The list did not change, and the changed file
makes the same snippets, byte for byte (seed 1 with factor 5, as on the Spark, and seed 2); they agree under qemu too.

An earlier run, at `c8f75ec9` with 126471 cases on each core, had no difference either, but the snippets made for seven forms
lacked 94 pairs of edge values; whether other snippets of the run had them was not counted.

## Not covered
- Branch distances: up to about 500 instructions, not the ends of the encodable range.
- Other vector lengths than 128 bits: only `test/run.sh` under qemu runs `COMPACT` and the SVE `MUL` with them.
- The table counts a snippet for every form in its code, also for the comparison before a conditional select.
- Not every register number with every form; the initial flags are 0; x28 to x30 and SP are not compared.
- `emitted.py` compares single instructions. Timing, memory ordering between threads and self-modifying code are no part of it.
