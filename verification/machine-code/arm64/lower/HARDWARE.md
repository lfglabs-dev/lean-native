# Instruction forms and the hardware test

Rule: an instruction may be used only after the CPU model and real hardware gave the same results for it.

- `ArmLower/Forms.lean` computes the list of forms (188) by running `emit` on examples. A form is an instruction without
  its register numbers and varying constants; the zero register, lane numbers, extension widths and conditions stay. Where
  a field decides what an instruction does, only the values that `emit` uses are merged.
- `ArmLower/FormsProof.lean`, `emit_forms`: for all code that `fit` accepts, every emitted instruction has a form
  in the list.
- `ArmLower/FormsTested.lean` compares the words of the list with `test/forms-spark.tsv`, the table that ran on hardware.
  `lake build` of this package fails if they differ, or if one of 14 instructions that `emit` does not give, such as
  `LDUR` or a shift by the whole lane, gets a form of the list or that of its neighbour. The compiler evaluates this comparison; it is not a theorem, and no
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
Under qemu: `sh test/run.sh` with `QEMU=path`, and `python3 -I ../difftest/emitted.py path WORKDIR`.

## Results on hardware
Run by the native-benchmarks team on a DGX Spark on 25 December 2026, at commit `c8f75ec9` (branch `exp/mc-arm-1`), whose
`Forms.lean` and `test/Snippets.lean` made the list and the snippets
([report with logs](https://github.com/Th0rgal/native-benchmarks/pull/7#issuecomment-8079412624)):

| Core | MIDR | Forms that agree | Cases | Differences |
|---|---|---|---|---|
| 19, Cortex-X925 | 0x410fd851 | 188 of 188 | 126471 | 0 |
| 4, Cortex-A725 | 0x410fd871 | 188 of 188 | 126471 | 0 |

The planted fault was found on both. The table was the same on both cores: `test/forms-spark.tsv`. No other ARM64 processor was tested.

Both files changed later: for the vector width (merge with `mc/x86-lowering`), and because `form` merged instructions that `emit`
does not give with ones that it gives, for example loads with an unscaled offset, shifts by the whole lane and moves that read
the zero register. No emitted instruction was concerned and the list did not change: under qemu, seeds 1 and 2, its words, forms and constants
are those of the table, and the changed `form` makes the same snippets as before. The changed files did not run on hardware again.

The script of that run shared the 256 pairs over the snippets of a form, and snippets that read one register twice lost their share. So the snippets
of seven forms of 64 bits did not run 94 pairs together, at most 16 of 256 for one form: `ADD`, `MADD`, `UDIV`, `EOR`, `LSL`, `ASR` by a
register, and `CMP`. For `CMP` only its own snippets lacked pairs: every snippet of a conditional select, and the branch programs, run a `CMP`
of two registers too, with all 256. For the other six the pairs are missing in the run. The script now shares the pairs correctly
and fails if one is missing; this version ran under qemu only.

## Not covered
- Branch distances: up to about 500 instructions, not the ends of the encodable range.
- Other vector lengths than 128 bits: only `test/run.sh` under qemu runs the three SVE instructions with them.
- The table counts a snippet for every form in its code, also for the comparison before a conditional select.
- Not every register number with every form; the initial flags are 0; x28 to x30 and SP are not compared.
- The report from the DGX Spark names neither the seed, nor the factor for random states, nor the version of the Linux kernel. It has no log
  of `test/run.sh`, so the random programs of that script count as tested under qemu only.
- `emitted.py` compares single instructions. Timing, memory ordering between threads and self-modifying code are no part of it.
