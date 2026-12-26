# Task: `build-exe` puts the proved x86-64 entry image into an ordinary program

Repository https://github.com/lfglabs-dev/lean-native (public; you have no push rights: deliver git bundles). Lean 4.37.1.

## Goal
`lean-native build-exe --backend=hybrid prog.lean`, with an unchanged source that contains `xs.filter (fun x => x % 3 == 0)` on `Array UInt32` in a function of its own,
gives a program in which this function runs the bytes of `x86-64/entry`, chosen automatically, checked after the link, with LLVM or stock code as fallback.
Today the entry is linked by test scripts only.

## Base
- `origin/mc/x86-entry` (9d4c4e539af69c71fdca57af23b63649544b42e4): entry image, `call_correct`, `multiplesOf3_correct`, `Image.check`.
- `feat/first-kernel` (another worker's; I publish it soon, look with `git fetch`): the gate (`Driver/ReplaceGate.lean`), `KernelOffer`, `KernelRoute`, the removal of the old C body, the receipt
  field `kernel`. Until it is there use `origin/exp/first-kernel` for reading. It proves `f = K.denote k` for functions on words only; no arrays yet.
- `verification/machine-code/image/BUILD-EXE.md`: the seven missing steps. Read it first; correct it where your work shows it wrong.
- Reference only, not to be imported: `origin/exp/int-16` recognises array functions (`Algorithm.lean`, `BorrowedView.lean`, `LoopABI.lean`, `RuleEngine`). `RuleEngine.lean` sets `debug.skipKernelTC`: nothing that relies on this
  may enter your work.

## Steps (after each: bundle and RESULT of at most 60 lines in `out/buildexe/N/`)
0. **Design, at most 60 lines, before code.** Answer: (a) The root package cannot import `verification/machine-code/**` (they depend on it, and the CPU model is not part of the product build). Where do `compile`, the object writer and `check` run?
   Compare a helper program of the entry package that the driver calls, with moving the parts that do not need the CPU model into the root package. (b) What exactly does the gate check for an array function, and which statement joins it to `multiplesOf3_correct`?
   (c) The wrapper: from the Lean object to registers, allocation of the result, reference counts, exactly what is trusted there. (d) Where the feature word is made. (e) What enters TRUSTED.md if this becomes production (limit: 6 entries; three are used, the gate is the
   fourth, each CPU model would be one; the user has not yet agreed to the last point, so nothing of this goes to main before they do). I answer or let you go on; do not wait for me, start step 1 with your own choice.
1. **By hand from the command line**: the smallest path through the driver for this one shape, on an experimental branch `exp/mc-build-exe`. The build must stop if `check` refuses the final file.
2. **Automatic**: recognised by the shape of the definition, not by a name; equation proved for each program and checked by the kernel (`f xs = xs.filter p` with `p` from a rule that `Entry` has). Anything else is built as before, with the reason in the receipt.
3. **Receipt and tamper test**: name, SHA-256 and address of the bytes, call addresses, the checker's answer, SHA-256 of the file. A script that changes each byte of the image in the built program and expects refusal.
4. **Behaviour**: sizes 0, 1, 15, 16, 17, 1003, 1000003 and random against stock Lean; shared and unshared arrays; the version without AVX-512; memory (no leak, no write to a shared input).
5. **Author's timing** against stock Lean and against the LLVM path of `exp/int-16`, one core, medians, machine named. If it is slower somewhere, say where and why.

## Rules
No sorry, admit, native_decide, bv_decide, new axiom, `debug.skipKernelTC`. No weaker test, gate, lint or statement. No handwritten C, LLVM or assembly kernel; the wrapper must be generated from our syntax trees.
No benchmark names, no special case for one program. Do not change TRUSTED.md limits; list what would have to be added. Comments short, plain, exact: say only what a theorem or a test shows.
Commit messages end with `Co-Authored-By: Claude Code <noreply@anthropic.com>`, author `Thomas Marchand (agent) <agent@thomas.md>`, no em dashes. Report real failures as failures. Work until done.
