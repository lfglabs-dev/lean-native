# Instruction forms and the hardware test

Rule: an instruction may be used only after the CPU model and real hardware gave the same results for it.

- `ArmLower/Forms.lean` computes the list of forms (188) by running `emit` on examples. A form is an instruction without
  its register numbers and varying constants; the zero register, lane numbers, extension widths and conditions stay. Where
  a field decides what an instruction does, only the values that `emit` uses are merged.
- `ArmLower/FormsProof.lean`, `emit_forms`: for all code that `fit` accepts, every emitted instruction has a form
  in the list.
- `ArmLower/FormsTested.lean` compares the words of the list with `test/forms-spark.tsv`, the table that ran on hardware.
  `lake build` of this package fails if they differ, if a line has no equal case, a difference or an error, if the file
  is not exactly the heading and one such line of eleven columns for each form, or if one of 21 instructions that `emit` does not give, such as
  `LDUR`, a load that changes its base register or a shift by the whole lane, gets a form of the list or that of its neighbour. The compiler evaluates this comparison; it is not a theorem, and no
  CI workflow builds this package yet.
- `test/Snippets.lean` makes 2528 snippets, up to 12 for a form, more where all constants are tested. They are single instructions
  that `emit` gives with random registers (equal ones too), after a comparison if they read the flags; branches run in whole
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

## Commands on an ARM64 Linux machine
Needs 128-bit SVE vectors, Python 3, Lean by elan, and `clang` and `ld.lld` in `PATH` (the ones of the Lean toolchain do).
On the DGX Spark core 19 is a Cortex-X925 and core 4 a Cortex-A725; both scripts print the MIDR (parts 0xd85 and 0xd87).

    git fetch origin mc/arm64-hw && git worktree add --detach ../arm64-hw FETCH_HEAD
    cd ../arm64-hw/verification/machine-code/arm64/lower
    export PATH="$(lean --print-prefix)/bin:$PATH" && lake build && mkdir -p ~/hw
    for c in 19 4; do
      QEMU=native CORE=$c sh test/run.sh 1 300 > ~/hw/run-$c.log 2>&1; echo "exit $?" >> ~/hw/run-$c.log
      CORE=$c python3 -I ../difftest/emitted.py native ~/hw/forms-$c 1 5 > ~/hw/forms-$c.log 2>&1; echo "exit $?" >> ~/hw/forms-$c.log
    done
    tail -n 3 ~/hw/*.log
    tar czf ~/hw.tgz -C ~/hw run-19.log run-4.log forms-19.log forms-4.log forms-19/forms.tsv forms-4/forms.tsv

Every log must end with `passed` and `exit 0`. The last argument, 5, multiplies the random states. If a form is `BLOCKED`, also
keep `~/hw/forms-*/parts`: it holds the cases, both answers and the report.
For a log that the manifest accepts (`../../MANIFEST.md`), run instead of `emitted.py`, one core after the other, on a clean commit:

    ../fetch.sh && git rm -q evidence/*.txt && mkdir -p evidence
    CORE=19 test/evidence.sh evidence/cortex-x925-seed1.txt 1 5
    CORE=4 test/evidence.sh evidence/cortex-a725-seed1.txt 1 5
    git status --short    # `test/forms-spark.tsv` changes only if the list of forms or the counts did

Under qemu: `sh test/run.sh` with `QEMU=path`, and `python3 -I ../difftest/emitted.py path WORKDIR`.

## Results on hardware
Run on a DGX Spark (Linux 6.14.0-1015-nvidia) on 26 December 2026 at commit `e47f3e37`, with `test/evidence.sh` and `manifest.py` of `2cac4c25`; 126620 cases
on each core. The logs are in `evidence/`, and with the output of the run in `refs/raw/dec27/x1-spark` (`86c4034b`):

| Core | MIDR | Forms that agree | Cases of the forms | Differences |
|---|---|---|---|---|
| 9, Cortex-X925 | 0x410fd851 | 188 of 188 | 126620 | 0 |
| 4, Cortex-A725 | 0x410fd871 | 188 of 188 | 126620 | 0 |

The planted faults were found on both. The table was the same on both cores: `test/forms-spark.tsv`. No other ARM64 processor was tested.

The run before it, on the same day at `1ad922c39aa82b2452357721c2672491d280c83c`
([report with logs](https://github.com/Th0rgal/native-benchmarks/pull/7#issuecomment-8094711510)), on core 19 and core 4, had as many cases, no difference
and the same table. `Lang.lean`, `Code.lean`, `Emit.lean` and `Snippets.lean` changed after it.

An earlier one, at `11d35e7c` ([report](https://github.com/Th0rgal/native-benchmarks/pull/7#issuecomment-8085345393)), gave the same table
on both cores, and `run.sh 1 300` ran whole programs there: 1536 cases on each core, no difference. `Forms.lean` changed after it: `form` had given
one form to some instructions that do different things, none of them a word that `emit` gives.

A still earlier run, at `c8f75ec9` with 126471 cases on each core, had no difference either, but the snippets made for seven forms
lacked 94 pairs of edge values; whether other snippets of the run had them was not counted.

## Not covered
- Every ARM64 processor but the Cortex-X925 and the Cortex-A725 of one DGX Spark.
- Branch distances: up to about 500 instructions, not the ends of the encodable range.
- Other vector lengths than 128 bits: only `test/run.sh` under qemu runs the three SVE instructions with them.
- The table counts a snippet for every form in its code, also for the comparison before a conditional select.
- Not every register number with every form; the initial flags are 0; x28 to x30 and SP are not compared.
- `emitted.py` compares single instructions. Timing, memory ordering between threads and self-modifying code are no part of it.
