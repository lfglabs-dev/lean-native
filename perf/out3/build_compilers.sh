#!/bin/bash
# Builds the four lean-native revisions, one at a time, under a memory cap.
# Usage: build_compilers.sh <work folder>   (work folder holds lean-native/, gets revs/ and logs/)
set -euo pipefail
# default memory cap: 80 % of the machine, at most 22 GiB
CAP=$(awk '/^MemTotal/ {g = int($2 * 0.8 / 1048576); print (g < 22 ? g : 22)}' /proc/meminfo)
W=$(realpath -m "$1"); HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$W/revs" "$W/logs"
[ -d "$W/lean-native" ] || git clone -q https://github.com/lfglabs-dev/lean-native "$W/lean-native"
for p in d918:d918b0120405281d218a20fafde21a0037234847 r8954:8954f5bd48bd1502c85a725e532c5a48ba10a8e4 \
         main:9d91d4a3ccfbee0b15dda9d55bc1cd2968b090ea feat:f37749a18ec66ce7fb275d8d2f110d61b309a5a2; do
  n=${p%:*}; [ -d "$W/revs/$n" ] || git -C "$W/lean-native" worktree add -q --detach "$W/revs/$n" "${p#*:}"
  case " ${SKIP_REVS:-} " in *" $n "*) echo "$n: checked out, not built (SKIP_REVS)"; continue ;; esac
  build() {  # <log suffix> <lake target>
    (cd "$W/revs/$n" && SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NATIVE_TELEMETRY=off LEAN_NUM_THREADS=${BUILD_THREADS:-4} \
       python3 "$HERE/memguard.py" "${BUILD_MEM_GB:-$CAP}" lake build "$2") > "$W/logs/build-$n$1.log" 2>&1
  }
  start=$(date +%s)
  # only main is required: a revision that does not build here is reported and the run goes on
  if build "" lean-native; then
    case $n in main|feat) build -proofs LeanNativeProofs || echo "!! $n: proofs did not build (logs/build-$n-proofs.log)" ;; esac
    echo "built $n in $(( $(date +%s) - start )) s"
  else
    echo "!! $n: lean-native did not build (logs/build-$n.log)"
    [ $n != main ] || exit 1
  fi
done
