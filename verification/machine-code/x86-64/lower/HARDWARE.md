# The emitted instructions on a real processor

The theorem is about the CPU model. This test compares the model with a processor, for every instruction that the compiler can emit.

## Which instructions
`X86Lower/Forms.lean` has a finite list, `forms`, of 276 forms. A form fixes the operation, the width, the condition and the kind of
operands; registers, constants and displacements vary within `Form.ok`. Proved in `X86Lower/FormsProof.lean`:
```lean
theorem compile_forms {k : K} {bytes : List Byte} (h : compile k = some bytes) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i
```
So the bytes of any compiled program are one listed instruction after the other. The test builds its cases from the same `Form.insn`, and
`emit_forms` says the same for any bytes that `check` accepts, and `compileFast_forms` for `compileFast`.

## How to run
It needs Linux on x86-64 with POPCNT and AVX-512 F, DQ and VL, clang (or `CC=gcc`), the right to trace a child process, and about one CPU:

    cd verification/machine-code/x86-64; ./fetch.sh; cd lower
    lake build                       # the proofs, `emit_forms` among them
    test/hardware.sh 1 512           # SEED, CASES PER FORM; 16 minutes on the author's machine, one thread
    test/hardware.sh 2 512           # other random cases

`test/evidence.sh OUT 1 512` runs the same test and writes its log to `OUT` with the date, the model's commit and patch, and the hashes of
all files of this repository on which the cases depend. `../../manifest.py` accepts a form only with such a log in `evidence/`, and only as long
as these files stay the same. After a change of one of them, run it again and replace the log ([MANIFEST.md](../../MANIFEST.md)).

Runs so far, all under a hypervisor, 512 cases for each form, all with 0 differences and all wrong cases reported:

| Processor | Forms | Seeds | Log |
|---|---|---|---|
| AMD Ryzen 9 9950X | 276 (141312 cases) | 1 | `evidence/ryzen-9950x-seed1.txt` |
| AMD EPYC 9575F | 276 | 1 | none |
| AMD Ryzen 9 9950X3D, on lean.ci | 275, before KMOVW | 1, 2 | none |
| "AMD EPYC", signature 0xb40f40 (family 26, model 68) | 275, before KMOVW | 1 | removed: it was for files that have changed since |

The hypervisor of the fourth machine hides the full name; its signature is the one of the Ryzen 9 9950X, so it may be the same chip.
All are Zen 5. **No Intel processor has been tested**, and no older AMD one.

The exit code is 0, and the last line `passed`, only if no case differs, every form has cases, and all 276 wrong cases (below) are
reported. Exit code 2: the test could not run. The output has one line for each form. A form with a difference is **blocked**. For
its first three differences the test prints the bytes and what differs: values for registers and flags, only the place for memory, MXCSR and
segments. Not compared: flags that the manuals leave undefined (the
output names them for each form), TF, RF, and memory outside the two areas described below.

## What is compared
`test/Hardware.lean` runs the model (`Instr.dispatch`, the function in the theorem) and writes start and end states; `test/hardware.c` runs
the same bytes, one instruction alone in a traced child process (`PTRACE_SINGLESTEP`). It has no assembly of its own.
- Set and compared in full: 16 general registers with RSP, RIP, CF PF AF ZF SF OF DF and the other bits of RFLAGS except TF and RF, 32
  registers of 512 bits, 8 mask registers. Compared as well: MXCSR, segment registers, FS and GS base, the signal.
- Memory: two areas of four pages. 192 bytes around the access are random and compared; the rest is compared with a fixed pattern.
- Addresses `base + displacement` and `base + index * 1, 2, 4, 8 + displacement`.
- Operands: all 225 pairs of the two operand registers (in an address: data and index register); the base register and the vector
  registers are sampled, and all registers after the first 225 cases. Immediate shift counts, VALIGND counts and the 128 values of the
  status flags and DF follow from the case number: all of them, then the same again. Values: 0, 1, -1, the ends of 8, 16, 32 and 64
  bits, single bits, random; lanes of two vectors are often equal or differ in one bit. Constants and displacements at the ends of 8 and 32 bits. Data unaligned, across cache lines and pages, at low and high addresses,
  with sums of base and index that wrap; code across a page end. DIV also with divisor 0 and too large a quotient (the model's fault is the
  processor's).
- Each case runs four times in the model with different answers to what it leaves open. Anything but flags that then varies is an error.

## Undefined flags
| instruction | undefined by Intel SDM 2 and AMD APM 3 |
|---|---|
| AND, OR, XOR, TEST | AF |
| IMUL r, r | PF AF ZF SF |
| SHL, SHR, SAR | none for count 0; AF for count 1; AF OF for other counts |
| DIV | CF PF AF ZF SF OF |

The table is written in `test/Hardware.lean` apart from the model. A case is an error unless the flags that the model leaves open are exactly
those of the table; just these are not compared. The last column of the output counts cases where the processor's undefined flags are not those
that the model has recorded for Zen 5. It is information, not part of the result, and says nothing on other processors.

No emitted instruction reads an undefined flag, proved in `X86Lower/FlagsProof.lean` (`flags_defined`): only CMOVcc and Jcc read flags, and
in the code of any program each of them comes after a CMP, which defines all flags, or is JE after TEST, which defines ZF, with nothing but MOVs
between. This is about the order of the instructions in the code; it does not speak of jumps into the gap. The correctness theorem needs neither
statement: the model lets an undefined flag have any value, and `compile_correct` holds for all of them.

## Wrong cases
`test/Hardware.lean SEED 1 wrong` makes one wrong case for each form: another value in a register, RSP, RIP, a flag, a mask register, each part of
a vector, memory, the signal, or, for the memory forms, the bytes at another place, where the first byte is another one by construction. The harness has
to report all 276; the script fails otherwise.

## Not covered
- Processors other than AMD Zen 5: no Intel processor has been tested.
- Accesses that fault, page tables, other cores, interrupts, self-modifying code, and the order of memory accesses; one instruction at a time.
- Whether the processor under a hypervisor behaves as without; the instructions here do not exit to one.
- A finite sample: evidence for the model, not a proof about the processor.
