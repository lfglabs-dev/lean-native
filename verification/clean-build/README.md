# clean-build

A feasibility study, not part of the compiler: a new process gets only `Main.olean` and compiles the whole program again.
No code of the user runs in it. What it cannot check it refuses.

```
lake build ordinary-dump clean-build check-decode forge
LEAN_ABORT_ON_PANIC=1 .lake/build/bin/clean-build <Main.olean> <out> [name of the source]
.lake/build/bin/ordinary-dump <file.lean> <out> [--rewrites]    # runs the elaborator, for comparison
.lake/build/bin/forge <honest Main.olean> <out>                 # false .olean files
python3 same_up_to_jp.py [--rc] <a.json> <b.json>               # modules up to the order of join-point parameters
```

- **What is claimed**, and only this: for a run that ends, a function that is listed in `<out>/claimed` returns the value of its kernel term, for arguments
  that are values of their types. About the rest of the program, and about who calls such a function, nothing is claimed beyond what stock Lean
  gives. Time and effects are not claimed, nor that a run ends: `LEAN_ABORT_ON_PANIC`
  makes a panic end it, and `LEAN_ABORT_ON_NONLINEAR` a shared object that is marked as not to be shared.
- Listed are functions from `UInt64` to `UInt64`, with any number of arguments, that reach only what `beyond?` in `Clean.lean` allows: safe definitions, 22
  functions of the runtime by name, 11 types by name, classes, propositions and theorems. So no `ST`, no `IO`, no cell, no task, no effect that a type does not show. A function
  that is not listed is compiled as before, and a line `note` of the output says what it reaches. `programs/claimed` has a function for each case.
- All other checks are asked of the whole file, and refuse it. They are no claim about it. What an honest program loses by them: each file with an `unsafe` definition or
  a `partial def`, with a reference or a promise taken apart, and with `@[scoped csimp]`, as the file does not tell where its scope was open.
  The check for hidden effects (`shown?`) reads no theorem, neither its proof nor its statement.
- `Decode.lean` reads the bytes, `Claims.lean` the extension entries, `Clean.lean` holds the policy, `Main.lean` the program.
- `Base.lean` holds the list and the digests of the toolchain's modules, taken when this program is built, and compares them before the import.
- `features/`: one small program for each language feature. `programs/kernel`: the 16 programs that have a native kernel today.
  `programs/everyday`: honest programs outside the corpus that show what the lists of extensions cost, `programs/recursion` what the equation of recursive functions costs,
  `programs/claimed` which functions are claimed. `attacks/`: programs and forged files that
  try to get other code compiled.
- **Expected outcomes**: every directory has an `expected.txt`, one line for each file: `name | outcome # why`. `scripts/expect.py` compares; a file
  that is missing on one side is a difference too. `programs/open.expected.txt` and `programs/native.expected.txt` stand for programs that are elsewhere:
  16 open programs of `benchmarks/ordinary` (the eight held-out ones are never run) and the 13 of Th0rgal/native-benchmarks.
- `scripts/all.sh <lean-native> <new directory> [checkout of native-benchmarks]` runs all of it and exits with 1 on any difference. CI runs none.
  Its parts: `units.lean`, `decode_toolchain.sh` (the decoder and the contents of the entries against Lean's reader, on every `.olean` of the
  toolchain), `step1.sh`, `forged.sh vote3`, `forged.sh gaps`, `forged.sh claims`, `forged.sh effects`, `forged.sh apart`,
  `around.py` (a hostile environment, a full disk, a kill, an input that changes),
  `forge.sh`, `claimed.sh`, and `programs.sh` for each set of sources.
- `scripts/without.py` takes the checks out one at a time, in a copy of this directory, and fails if a check of the stage 1 repairs has no test
  that notices. `scripts/fuzz.py` makes random changes. `scripts/ends.lean` measures which recursions Lean shows to end again without a hint.

The exit code decides: 0 with `OK`, 1 with `REFUSED <code> <reason>`. The output files are written one after another.
