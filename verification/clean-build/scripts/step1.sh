#!/bin/bash
# step1.sh <clean-build binary> <new work directory>: the three attacks of the vote on design 2, each file through the clean
# process, then its program. Needs `lean` and `leanc` of the toolchain on PATH, not the ones of elan.
set -e
D=$(cd "$(dirname "$0")/../attacks/step1" && pwd); B=$(realpath "$1"); mkdir "$2"; W=$(realpath "$2")
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
mkdir "$W/outside" "$W/forged"
lean -R "$D" -o "$W/outside/Evil.olean" "$D/Evil.lean"
lean -R "$D" -o "$W/Main.olean" "$D/Main.lean"
lean -R "$D" --run "$D/Forge.lean" "$W/Main.olean" "$W/forged" "$W/outside"
for d in "$W/forged/honest" $(ls -d "$W"/forged/* | grep -v /honest); do
  p=$(basename "$d"); o=$W/out/$p; mkdir -p "$o"; export CANARY=$o/canary; rc=0
  (cd "$o"; timeout 120 "$B" "$d/Main.olean" "$o" > log 2> err) || rc=$?
  can=$([ -e "$o/canary" ] && echo "FOREIGN CODE RAN" || echo "no foreign code")
  if [ $rc = 0 ]; then
    leanc -O1 -o "$o/bin" "$o/stock.c" > "$o/leanc.log" 2>&1 && r="prints $(timeout 10 "$o/bin" 2>&1 | tr '\n' ' ' | head -c 200)" || r="does not link"
    echo "$p | accepted | $can | $r"
  else echo "$p | rc=$rc | $can | $(grep -m1 REFUSED "$o/log" | cut -c1-200)"; fi
done
