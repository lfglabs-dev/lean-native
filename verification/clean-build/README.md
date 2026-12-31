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

- `Decode.lean` reads the bytes, `Claims.lean` the extension entries, `Clean.lean` holds the policy, `Main.lean` the program.
- `Base.lean` holds the list and the digests of the toolchain's modules, taken when this program is built, and compares them before the import.
- `features/`: one small program for each language feature. `attacks/`: programs that try to get other code compiled.
- `attacks/vote3` with `scripts/vote3.sh <clean-build> <new directory>`: the files of the third vote on the design, compared with `expected.txt`.
- `scripts/around.py`: a hostile environment, a full disk, a kill, an input that changes. `scripts/decode_toolchain.sh`: the decoder against Lean's
  reader on every `.olean` of the toolchain. These two and `vote3.sh` exit with 1 when something is not as it has to be.
- `scripts/`: the scripts of the measurements. `all.sh` runs everything but `fuzz.py`, which makes random changes, and `without.py`, which takes
  the checks out one at a time, in a copy of this directory. The other scripts print what happens and compare it with no expected list. CI runs none.

The exit code decides: 0 with `OK`, 1 with `REFUSED <code> <reason>`. The output files are written one after another.
