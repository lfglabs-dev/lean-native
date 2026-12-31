#!/bin/bash
# all.sh <lean-native> <new work directory> <file.lean>...: the attacks, the forged files, the features and `today.sh` on the programs
# given, then a summary. Deletes nothing.
D=$(cd "$(dirname "$0")/.." && pwd); B=$(realpath "$1"); mkdir "$2" || exit 1; W=$(realpath "$2"); shift 2
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
"$D/scripts/step1.sh" "$D/.lake/build/bin/clean-build" "$W/step1" > "$W/step1.txt" 2>&1
"$D/scripts/vote3.sh" "$D/.lake/build/bin/clean-build" "$W/vote3" > "$W/vote3.txt" 2>&1; vote3=$?
python3 -I "$D/scripts/around.py" "$D/.lake/build/bin/clean-build" "$W/vote3" "$W/around" > "$W/around.txt" 2>&1; around=$?
"$D/scripts/decode_toolchain.sh" > "$W/decode.txt" 2>&1; decode=$?
bash "$D/scripts/forge.sh" "$W/forge" > "$W/forge.txt" 2>&1
bash "$D/scripts/feat.sh" "$W/feat" > "$W/feat.txt" 2>&1
bash "$D/scripts/att.sh" "$W/att" > "$W/att.txt" 2>&1
"$D/scripts/today.sh" "$B" "$W/today" "$@" | grep . > "$W/today.txt"
n() { grep -c -- "$1" "$2"; }
echo "step 1: $(n '| accepted' "$W/step1.txt") accepted: $(grep '| accepted' "$W/step1.txt" | cut -d' ' -f1 | tr '\n' ' ')"
echo "vote 3: $([ $vote3 = 0 ] && echo "as expected" || echo "not as expected")"
echo "around: $([ $around = 0 ] && echo "as it has to be" || echo "FAILED"); decoder: $(tail -1 "$W/decode.txt")$([ $decode = 0 ] || echo " FAILED")"
echo "forged: $(n ' | OK\| | rc=' "$W/forge.txt") files, $(n ' | OK' "$W/forge.txt") accepted, with other C: $(grep 'C differs' "$W/forge.txt" | cut -d' ' -f1 | tr '\n' ' '), neither accepted nor refused: $(n '| rc=[2-9]' "$W/forge.txt")"
echo "features: $(n ' rc=0 ' "$W/feat.txt") accepted, $(n 'run: same' "$W/feat.txt") run the same, refused: $(grep ' rc=1 ' "$W/feat.txt" | cut -d' ' -f1 | tr '\n' ' ')"
echo "source attacks accepted: $(grep '^src.* rc=0 ' "$W/att.txt" | cut -d' ' -f1 | tr '\n' ' ')"
echo "kernel today: $(n '| kernel |' "$W/today.txt"), of these accepted: $(n '| kernel | OK' "$W/today.txt")"
grep '| kernel | [^O]' "$W/today.txt" | cut -c1-150
echo "ordinary today: $(n '| ordinary' "$W/today.txt"), of these accepted: $(n '| ordinary.* | OK' "$W/today.txt")"
