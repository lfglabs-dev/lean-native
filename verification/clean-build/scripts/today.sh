#!/bin/bash
# today.sh <lean-native> <new work directory> <file.lean>...: for each program what `build-exe` does today (kernel or the reason why
# not), and what the clean process says to its `Main.olean`. Needs the toolchain on PATH, not the one of elan.
D=$(cd "$(dirname "$0")/.." && pwd); B=$(realpath "$1"); mkdir "$2" || exit 1; W=$(realpath "$2"); shift 2
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
for f in "$@"; do
  p=$(basename "$f" .lean); o=$W/$p; mkdir "$o"; cp "$f" "$o/$p.lean"
  today=$(cd "$o"; timeout 300 "$B" build-exe "$p.lean" --backend=hybrid --backend-receipt=receipt.json -o exe > build.log 2>&1 &&
    python3 -I -c 'import json; k = json.load(open("receipt.json"))["kernel"]; print(k["path"] + (": " + str(k["reason"]) if "reason" in k else ""))' || echo "build failed")
  "$D/.lake/build/bin/ordinary-dump" "$o/$p.lean" "$o/dump" --rewrites > "$o/dump.log" 2>&1
  clean=$("$D/.lake/build/bin/clean-build" "$o/dump/Main.olean" "$o/clean" "$p.lean" 2> "$o/clean.err" | grep -m1 "^OK\|^REFUSED" || echo "rc=${PIPESTATUS[0]}")
  echo "$p | $today | $clean" | tr '\n' ' ' | cut -c1-300; echo
done
