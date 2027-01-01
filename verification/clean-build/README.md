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

- What is claimed is about values, for runs that end: not whether a run ends, not when it panics, and not its effects.
- `Decode.lean` reads the bytes, `Claims.lean` the extension entries, `Clean.lean` holds the policy, `Main.lean` the program.
- `Base.lean` holds the list and the digests of the toolchain's modules, taken when this program is built, and compares them before the import.
- `features/`: one small program for each language feature. `programs/kernel`: the 16 programs that have a native kernel today.
  `programs/everyday`: honest programs outside the corpus that show what the lists of extensions cost, `programs/recursion` what the equation of recursive functions costs. `attacks/`: programs and forged files that
  try to get other code compiled.
- **Expected outcomes**: every directory has an `expected.txt`, one line for each file: `name | outcome # why`. `scripts/expect.py` compares; a file
  that is missing on one side is a difference too. `programs/open.expected.txt` and `programs/native.expected.txt` stand for programs that are elsewhere:
  16 open programs of `benchmarks/ordinary` (the eight held-out ones are never run) and the 13 of Th0rgal/native-benchmarks.
- `scripts/all.sh <lean-native> <new directory> [checkout of native-benchmarks]` runs all of it and exits with 1 on any difference. CI runs none.
  Its parts: `units.lean`, `decode_toolchain.sh` (the decoder and the contents of the entries against Lean's reader, on every `.olean` of the
  toolchain), `step1.sh`, `forged.sh vote3`, `forged.sh gaps`, `forged.sh claims`, `forged.sh effects`, `forged.sh apart`,
  `around.py` (a hostile environment, a full disk, a kill, an input that changes),
  `forge.sh`, and `programs.sh` for each set of sources.
- `scripts/without.py` takes the checks out one at a time, in a copy of this directory, and fails if a check of the stage 1 repairs has no test
  that notices. `scripts/fuzz.py` makes random changes. `scripts/ends.lean` measures which recursions Lean shows to end again without a hint.

The exit code decides: 0 with `OK`, 1 with `REFUSED <code> <reason>`. The output files are written one after another.
