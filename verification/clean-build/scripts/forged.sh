#!/bin/bash
# forged.sh <directory in attacks/> <clean-build binary> <new work directory>: the sources of the directory, the files that its `Forge.lean`
# makes of them, each through the clean process, then its program. Fails if the outcome is not the one of `expected.txt`. Needs `lean` and `leanc` of the toolchain on PATH, not the ones of elan.
set -e
D=$(cd "$(dirname "$0")/../attacks/$1" && pwd); B=$(realpath "$2"); mkdir "$3"; W=$(realpath "$3")
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1 LEAN_BACKTRACE=0
mkdir "$W/src" "$W/forged"
for f in $(cd "$D"; ls *.lean | grep -v Forge | sed 's/.lean$//'); do
  lean -R "$D" -o "$W/src/$f.olean" -c "$W/src/$f.c" "$D/$f.lean"
  leanc -O1 -o "$W/src/$f" "$W/src/$f.c" && echo "$f | ordinary build | prints $(env -u LEAN_ABORT_ON_PANIC "$W/src/$f")"
done
lean -R "$D" --run "$D/Forge.lean" "$W/src" "$W/forged"
for d in "$W"/forged/*; do
  p=$(basename "$d"); o=$W/out/$p; mkdir -p "$o"; rc=0
  timeout 120 "$B" "$d/Main.olean" "$o" > "$o/log" 2> "$o/err" || rc=$?
  if [ $rc = 0 ]; then
    leanc -O1 -o "$o/bin" "$o/stock.c" > "$o/leanc.log" 2>&1 && r="prints $(timeout 10 env -u LEAN_ABORT_ON_PANIC "$o/bin" 2>&1 | tr '\n' ' ' | head -c 200)" || r="does not link"
    # with this variable a panic ends the process, and the value is not printed
    [ ! -e "$o/bin" ] || { (ulimit -c 0; timeout 10 "$o/bin") > /dev/null 2>&1 || [ $? != 134 ] || r="$r, and a panic ends it with LEAN_ABORT_ON_PANIC"; }
    # the lines with `lean_inc` show in which way the compiler read a remark `borrowed`; the output is the same in both
    echo "$p | accepted | $r | $(grep -c lean_inc "$o/stock.c") lean_inc"
  else echo "$p | rc=$rc | $(grep -m1 REFUSED "$o/log" | cut -c1-200)"; fi
  # functions of the C text whose names are not the ones that Lean gives
  [ ! -e "$o/stock.c" ] || grep -oE '^(LEAN_EXPORT|static)[^(=;]* \*?[A-Za-z_0-9]+ *\([^;]*\) *\{' "$o/stock.c" | sed -E 's/ *\(.*//; s/.*[ *]//' |
    grep -vE '^(l_|_init_l_|_lean_main$|initialize_Main$|runtime_initialize_Main$|meta_initialize_Main$|main$|lean_initialize|_G_)' | sort -u | sed "s/^/$p | in C: /" || true
done | tee "$W/rows"
exec python3 -I "$D/../../scripts/expect.py" "$W/rows" "$D/expected.txt"
