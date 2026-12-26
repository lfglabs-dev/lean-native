#!/bin/bash
# usage: run.sh LEAN_NATIVE_REPO(built) FTLC_BINARY EMPTY_SCRATCH_DIR [CPU]      repeats R25 to R35
set -u; H=$(cd "$(dirname "$0")" && pwd); R=$1; F=$2; S=$3; CPU=${4:-3}
mkdir -p "$S/tmp"; cp "$H"/*.lean "$H"/*.c "$S"; cp "$R/lean-toolchain" "$S"; cd "$S" || exit 1   # without lean-toolchain another Lean is taken
export LEAN_NATIVE_CACHE_DISABLE=1 TMPDIR=$S/tmp; ulimit -v 40000000; LN=$R/.lake/build/bin/lean-native
echo "lean-native $(git -C "$R" rev-parse HEAD), $(lean --version)"; grep -m1 'model name' /proc/cpuinfo; "$(lean --print-prefix)"/bin/clang --version | head -1
for p in T B C D E; do rm -rf "$S/wd$p"
  LEAN_NATIVE_KEEP_WORK_DIR=$S/wd$p $LN build-exe $p.lean -o $p.bin --backend=hybrid </dev/null >$p.json 2>$p.err || { echo "BUILD FAILED $p"; cat $p.err; }
  lean -c $p.c $p.lean >/dev/null && leanc -O3 -DNDEBUG $p.c -o $p.st || echo "STOCK FAILED $p"; done
bash "$H/optll.sh" "$S/wdT" T.ll; bash "$H/optll.sh" "$S/wdB" B.ll
echo "== T: values, lean-native then stock"; ./T.bin; ./T.st
echo "== R25/R26: calls that stay in the optimised loops (count per function)"
for f in l_bytesSum l_bytesSumBang l_modLoop l_pops l_usePair l_lenRec l_setAll l_twoReads; do echo "$f: $(python3 -I "$H/fn.py" T.ll $f | grep -oE 'call [^@]*@[A-Za-z0-9_.]+' | sed 's/.*@//' | sort | uniq -c | tr -s ' \n' ' ')"; done
echo "== lt3 and usePair as optimised"; python3 -I "$H/fn.py" T.ll l_lt3 l_usePair
echo "== R27: remainder by an unchanging divisor (ns)"; clang-18 -w -O3 div.c -o div && taskset -c $CPU ./div
echo "== R28 to R32, R34: name, best of 11 in ns, value; every program twice"
for p in B C D E; do for k in bin st; do for r in 1 2; do echo "-- $p $k round $r"; taskset -c $CPU ./$p.$k; done; done; done
echo "== R33: FTLC, unused argument and known callee"; "$F" -O2 --emit-ir callargs.c </dev/null | sed -n '/^func main/,/^}/p'
echo "== proofs in E.lean"; lean E.lean 2>&1 | grep axioms
echo "== R35: places where P1, P2, P6 have their shape; 16 ordinary programs (the 8 held-out ones left out)"
mkdir -p "$S/ord"; cp "$R/lean-toolchain" "$S/ord"; cd "$S/ord" || exit 1
for p in bignum_fib bit_count bst_insert exceptions graph_bfs json_parse kmeans knapsack merge_sort order_report poly_eval prefix_sums state_monad string_builder utf8_decode wordcount; do
  git -C "$R" show origin/bench/ordinary-suite:benchmarks/ordinary/programs/$p.lean > $p.lean; $LN emit-llvm $p.lean -o $p.ll </dev/null >/dev/null 2>&1 || echo "FAILED $p"; done
python3 -I "$H/census.py" *.ll | column -t
