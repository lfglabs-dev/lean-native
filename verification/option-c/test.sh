#!/bin/bash
# What the reader refuses. One line for each case.
cd "$(dirname "$0")"; O=$PWD/.lake/build; W=$PWD/.lake/forged; mkdir -p $W; M=$(cat meaning.txt)
export SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NATIVE_TELEMETRY=off LEAN_NUM_THREADS=4
say() { echo "== $1"; shift; "$@" 2>&1 | cut -c1-330; }
say "the true theorem" ./run.sh f f_bytes $M
for h in byte axiom meaning trivial model; do
  mkdir -p $W/$h; lake env $O/bin/forge $h .lake/Proof.olean $W/$h/Proof.olean || echo "forge failed"
  say "forged: $h" ./run.sh f f_bytes $M $W/$h/Proof.olean
done
mkdir -p $W/five
# another program: x % 5, compiled under the same module name
cp OptionC/Program.lean $W/Program.lean
sed -i 's/x % 3/x % 5/' OptionC/Program.lean; lake build OptionC.Program >/dev/null 2>&1; cp $O/lib/lean/OptionC/Program.olean $W/five/Program.olean
cp $W/Program.lean OptionC/Program.lean; lake build OptionC.Program >/dev/null 2>&1
say "another function f" ./run.sh f f_bytes $M $PWD/.lake/Proof.olean $W/five/Program.olean
