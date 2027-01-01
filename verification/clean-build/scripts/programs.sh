#!/bin/bash
# programs.sh <new work directory> <file.lean>...: each program by the ordinary build and by the clean process on its `Main.olean`; then
# both C texts are compiled and run. One line for each: name | what the ordinary program prints | the outcome of the clean process.
# LEAN_NATIVE=<binary>: also what `build-exe` does with the source today (kernel, or the reason why not). ARGS: arguments of the
# programs. The harness of native-benchmarks prints a time as the last of four numbers; it is left out. Needs `lean` and `leanc` of the toolchain on PATH, not the ones of elan.
D=$(cd "$(dirname "$0")/.." && pwd); mkdir "$1" || exit 1; W=$(realpath "$1"); shift
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
run() { # <directory>: the program of its C text
  [ -f "$1/stock.c" ] || { echo "no C text"; return; }
  leanc -O1 -o "$1/bin" "$1/stock.c" > "$1/leanc.log" 2>&1 || { echo "does not link"; return; }
  { timeout 20 "$1/bin" ${ARGS-a b} 2>&1; echo "rc=$?"; } | sed -E 's/^([0-9]+ 0 [0-9]+) [0-9]+$/\1 (time)/' > "$1/printed"; tr '\n|#' '   ' < "$1/printed" | cut -c1-70
}
for f in "$@"; do
  p=$(basename "$f" .lean); o=$W/$p; mkdir -p "$o/ordinary" "$o/clean"; cp "$f" "$o/$p.lean"; today=
  if [ -n "$LEAN_NATIVE" ]; then
    today=$(cd "$o"; timeout 300 "$LEAN_NATIVE" build-exe "$p.lean" --backend=hybrid --backend-receipt=receipt.json -o exe > build.log 2>&1 &&
      python3 -I -c 'import json; k = json.load(open("receipt.json"))["kernel"]; print(k["path"] + (": " + str(k["reason"]) if "reason" in k else ""))' || echo "build failed")
    today="today $today | "
  fi
  ATTACK_DIR=$o/ordinary timeout 200 "$D/.lake/build/bin/ordinary-dump" "$o/$p.lean" "$o/ordinary" ${LEAN_NATIVE:+--rewrites} > "$o/ordinary/log" 2>&1
  # these attack after the build has ended
  case $p in src_eval*) for i in $(seq 50); do [ -f "$o/ordinary/attacked" ] && break; sleep 0.1; done;; esac
  if [ ! -f "$o/ordinary/Main.olean" ]; then clean="no Main.olean"
  else
    rc=0; timeout 250 "$D/.lake/build/bin/clean-build" "$o/ordinary/Main.olean" "$o/clean" "$o/$p.lean" > "$o/clean/log" 2> "$o/clean/err" || rc=$?
    if [ $rc = 0 ]; then
      clean=accepted
      cmp -s "$o/ordinary/stock.c" "$o/clean/stock.c" || clean="$clean, other C text"
      cmp -s "$o/ordinary/fallbacks.json" "$o/clean/fallbacks.json" || clean="$clean, other fallbacks"
      cmp -s "$o/ordinary/module.json" "$o/clean/module.json" ||
        if python3 -I "$D/same_up_to_jp.py" --rc "$o/ordinary/module.json" "$o/clean/module.json" > "$o/jp" 2>&1
        then clean="$clean, module the same up to the order of parameters"; else clean="$clean, other module"; fi
      c=$(run "$o/clean"); a=$(run "$o/ordinary")
      cmp -s "$o/ordinary/printed" "$o/clean/printed" && clean="$clean, runs the same" || clean="$clean, prints $c"
      # the function that the kernel of today replaces has to be one that the claim is about
      [ -z "$LEAN_NATIVE" ] || clean="$clean, the replaced function is $(python3 -I -c 'import json, sys
r, c = (json.load(open(f)) for f in sys.argv[1:])
print("claimed" if r["kernel"].get("decl") in ["l_" + n.replace("_", "__").replace(".", "_") for n in c] else "NOT CLAIMED")' "$o/receipt.json" "$o/clean/claimed")"
    else clean="$(grep -m1 '^REFUSED' "$o/clean/log" || echo "rc=$rc")"; a=$(run "$o/ordinary"); fi
  fi
  echo "$p | $today${a:-no program} | $clean" | tr '\n' ' ' | cut -c1-400; a=
done
