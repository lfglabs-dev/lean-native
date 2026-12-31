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
- `features/`: one small program for each language feature. `attacks/`: programs that try to get other code compiled.
- `scripts/`: the scripts of the measurements, with the paths of the machine they ran on.

The exit code decides: 0 with `OK`, 1 with `REFUSED <code> <reason>`. The output files are written one after another.
