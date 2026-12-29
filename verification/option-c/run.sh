#!/bin/bash
# run.sh FN THM MEANING [PROOF]: the reader on the built prototype, with time and peak memory
cd "$(dirname "$0")"; O=$PWD/.lake/build; export LEAN_NUM_THREADS=4 LEAN_ABORT_ON_PANIC=1
/usr/bin/time -f "wall %e s, user %U s, sys %S s, peak %M kB" $O/bin/accept-bytes "$(cd ../..; pwd)/.lake/build/lib/lean" OptionC.Program \
  "${5:-$O/lib/lean/OptionC/Program.olean}" "${4:-$PWD/.lake/Proof.olean}" "$1" "$2" "$3"
