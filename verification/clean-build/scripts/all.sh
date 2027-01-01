#!/bin/bash
# all.sh <lean-native> <new work directory> [checkout of Th0rgal/native-benchmarks]: the whole corpus. Beside each file stands its expected
# outcome and why (`expected.txt`), and this script fails if one is different or missing. Deletes nothing.
D=$(cd "$(dirname "$0")/.." && pwd); N=$(realpath "$1"); mkdir "$2" || exit 1; W=$(realpath "$2"); NB=$3
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
B=$D/.lake/build/bin/clean-build; failed=
part() { # <name> <expected.txt or nothing> <command>...: the lines of the command, compared; without a list its exit code counts
  local name=$1 want=$2 r; shift 2; "$@" > "$W/$name.txt" 2> "$W/$name.err"; r=$?
  if [ -n "$want" ]; then python3 -I "$D/scripts/expect.py" "$W/$name.txt" "$want" > "$W/$name.diff" 2>&1; r=$?; said=$(tail -1 "$W/$name.diff"); else said=$(tail -1 "$W/$name.txt"); fi
  [ $r = 0 ] && echo "$name: as expected: $said" || { echo "$name: FAILED: $said"; [ -z "$want" ] || cat "$W/$name.diff"; failed="$failed $name"; }
}
open=$(sed -n 's/ | .*//p' "$D/programs/open.expected.txt" | sed "s,.*,$D/../../benchmarks/ordinary/programs/&.lean,") # never a pattern: eight are held out
part units "" bash -c 'cd "$1" && lake env lean scripts/units.lean' - "$D"
part decoder "" "$D/scripts/decode_toolchain.sh"
part step1 "$D/attacks/step1/expected.txt" "$D/scripts/step1.sh" "$B" "$W/step1"
part vote3 "" "$D/scripts/vote3.sh" "$B" "$W/vote3"
part gaps "" "$D/scripts/forged.sh" gaps "$B" "$W/gaps"
part claims "" "$D/scripts/forged.sh" claims "$B" "$W/claims"
part effects "" "$D/scripts/forged.sh" effects "$B" "$W/effects"
part apart "" "$D/scripts/forged.sh" apart "$B" "$W/apart"
part around "" python3 -I "$D/scripts/around.py" "$B" "$W/vote3" "$W/around"
part forge "$D/attacks/victim.expected.txt" bash "$D/scripts/forge.sh" "$W/forge"
part source "$D/attacks/expected.txt" "$D/scripts/programs.sh" "$W/source" "$D"/attacks/src_*.lean
part features "$D/features/expected.txt" "$D/scripts/programs.sh" "$W/features" "$D"/features/*.lean
part everyday "$D/programs/everyday/expected.txt" "$D/scripts/programs.sh" "$W/everyday" "$D"/programs/everyday/*.lean
part recursion "$D/programs/recursion/expected.txt" "$D/scripts/programs.sh" "$W/recursion" "$D"/programs/recursion/*.lean
part kernel "$D/programs/kernel/expected.txt" env ARGS="40 2" LEAN_NATIVE="$N" "$D/scripts/programs.sh" "$W/kernel" "$D"/programs/kernel/*.lean
part claimed "$D/programs/claimed/expected.txt" "$D/scripts/claimed.sh" "$B" "$W/claimed" "$D"/programs/claimed/*.lean
part open "$D/programs/open.expected.txt" env ARGS="40 2" "$D/scripts/programs.sh" "$W/open" $open
if [ -n "$NB" ]; then
  mkdir "$W/native-src"
  for p in $(sed -n 's/ | .*//p' "$D/programs/native.expected.txt"); do
    cat "$NB/common/harness.lean.head" "$NB/programs/$p/naive.lean" "$NB/common/harness.lean.tail" > "$W/native-src/$p.lean"
  done
  part native "$D/programs/native.expected.txt" env ARGS="8 2" "$D/scripts/programs.sh" "$W/native" "$W"/native-src/*.lean
else echo "native: NOT RUN, no checkout of native-benchmarks given"; fi
[ -z "$failed" ] && echo "all as expected" || { echo "FAILED:$failed"; exit 1; }
