#!/bin/bash
# vote3.sh <clean-build binary> <new work directory>: the files of the third vote on the design, each through the clean process, then its
# program. Fails if the outcome is not the one of `expected.txt`. Needs `lean` and `leanc` of the toolchain on PATH, not the ones of elan.
set -e
D=$(cd "$(dirname "$0")/../attacks/vote3" && pwd); B=$(realpath "$1"); mkdir "$2"; W=$(realpath "$2")
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
mkdir "$W/src" "$W/forged"
for f in Group Dummy Body Start Marks; do
  lean -R "$D" -o "$W/src/$f.olean" -c "$W/src/$f.c" "$D/$f.lean"
  leanc -O1 -o "$W/src/$f" "$W/src/$f.c" && echo "$f | ordinary build | prints $("$W/src/$f")"
done
lean -R "$D" --run "$D/Forge.lean" "$W/src" "$W/forged"
for d in "$W"/forged/*; do
  p=$(basename "$d"); o=$W/out/$p; mkdir -p "$o"; rc=0
  timeout 120 "$B" "$d/Main.olean" "$o" > "$o/log" 2> "$o/err" || rc=$?
  if [ $rc = 0 ]; then
    leanc -O1 -o "$o/bin" "$o/stock.c" > "$o/leanc.log" 2>&1 && r="prints $(timeout 10 "$o/bin" 2>&1 | tr '\n' ' ' | head -c 200)" || r="does not link"
    echo "$p | accepted | $r"
  else echo "$p | rc=$rc | $(grep -m1 REFUSED "$o/log" | cut -c1-200)"; fi
  grep '^unknown' "$o/log" | tr '\t' ' ' | sed "s/^/$p | /" || true
done | tee "$W/rows"
# the outcome alone: `accepted` and what is printed, or the code and the first words of the reason
sed -E 's/ \| rc=1 \| REFUSED (.{0,60}).*/ | \1/; s/ +$//' "$W/rows" | diff "$D/expected.txt" - || { echo "FAILED: not as expected"; exit 1; }
