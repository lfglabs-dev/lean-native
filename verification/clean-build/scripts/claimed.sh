#!/bin/bash
# claimed.sh <clean-build binary> <new work directory> <file.lean>...: each function of the file from words to a word, and whether the clean process claims it. Needs `lean` of the toolchain on PATH.
B=$(realpath "$1"); mkdir "$2" || exit 1; W=$(realpath "$2"); shift 2
export LEAN_ABORT_ON_PANIC=1
for f in "$@"; do
  p=$(basename "$f" .lean); mkdir "$W/$p"; lean -o "$W/$p/Main.olean" "$f" > "$W/$p/lean.log" 2>&1
  "$B" "$W/$p/Main.olean" "$W/$p/out" > "$W/$p/log" 2> "$W/$p/err" || { echo "$p | $(grep -m1 REFUSED "$W/$p/log")"; continue; }
  python3 -I -c 'import json, sys; print(*(f"{n} | claimed" for n in json.load(open(sys.argv[1]))), sep="\n")' "$W/$p/out/claimed"
  sed -nE 's/^note\t(not claimed.*)\t(.*)$/\2 | \1/p' "$W/$p/log"
done
