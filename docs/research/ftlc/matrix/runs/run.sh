#!/bin/bash
# usage: run.sh LEAN_NATIVE_REPO(built) FTLC_BINARY EMPTY_SCRATCH_DIR [CPU]      repeats R25 to R35
# The programs come from programs.sh. A build, run or analysis that fails, or gives no output where one is needed, stops the script.
# Printing is not checked: compare the output with output.txt.
set -u -o pipefail; D=$(dirname "$0") && H=$(cd "$D" && pwd) || exit 1; R=$1; F=$2; S=$3; CPU=${4:-3}
mkdir -p "$S/tmp" && S=$(cd "$S" && pwd) && R=$(cd "$R" && pwd) || exit 1; bash "$H/../../programs.sh" matrix "$S" || exit 1
cp "$R/lean-toolchain" "$S" && cd "$S" || exit 1   # without lean-toolchain another Lean is taken
stop(){ echo "STOPPED: $*" >&2; exit 1; }
export LEAN_NATIVE_TELEMETRY=off LEAN_NATIVE_CACHE_DISABLE=1 TMPDIR=$S/tmp; ulimit -v 40000000 || stop "limit of memory"; LN=$R/.lake/build/bin/lean-native
rev=$(git -C "$R" rev-parse HEAD) && lv=$(lean --version) && px=$(lean --print-prefix) && cv=$("$px/bin/clang" --version) || stop "lean, clang or the revision of $R"
echo "lean-native $rev, $lv" && grep -m1 'model name' /proc/cpuinfo || stop "name of the processor"; echo "${cv%%$'\n'*}"
for p in T B C D E; do rm -rf "$S/wd$p" || stop "old $S/wd$p"
  LEAN_NATIVE_KEEP_WORK_DIR=$S/wd$p $LN build-exe $p.lean -o $p.bin --backend=hybrid </dev/null >$p.json 2>$p.err || { cat $p.err; stop "build of $p"; }
  lean -c $p.c $p.lean >/dev/null && leanc -O3 -DNDEBUG $p.c -o $p.st || stop "stock build of $p"; done
bash "$H/optll.sh" "$S/wdT" T.ll && [ -s T.ll ] || stop T.ll; bash "$H/optll.sh" "$S/wdB" B.ll && [ -s B.ll ] || stop B.ll
echo "== T: values, lean-native then stock"; ./T.bin || stop T.bin; ./T.st || stop T.st
echo "== R25/R26: calls that stay in the optimised loops (count per function)"
for f in l_bytesSum l_bytesSumBang l_modLoop l_pops l_usePair l_lenRec l_setAll l_twoReads; do b=$(python3 -I "$H/fn.py" T.ll $f) && [ -n "$b" ] || stop "$f is not in T.ll"
  # grep gives 1 when a loop has no call: that is a result, not a failure
  c=$(echo "$b" | { grep -oE 'call [^@]*@[A-Za-z0-9_.]+' || [ $? = 1 ]; } | sed 's/.*@//' | sort | uniq -c | tr -s ' \n' ' ') || stop "count of calls in $f"; echo "$f: $c"; done
echo "== lt3 and usePair as optimised"; for f in l_lt3 l_usePair; do b=$(python3 -I "$H/fn.py" T.ll $f) && [ -n "$b" ] || stop "$f is not in T.ll"; echo "$b"; done
echo "== R27: remainder by an unchanging divisor (ns)"; clang-18 -w -O3 div.c -o div && taskset -c $CPU ./div || stop div.c
echo "== R28 to R32, R34: name, best of 11 in ns, value; every program twice"
for p in B C D E; do for k in bin st; do for r in 1 2; do echo "-- $p $k round $r"; taskset -c $CPU ./$p.$k || stop "run of $p.$k"; done; done; done
echo "== R33: FTLC, unused argument and known callee"; "$F" -O2 --emit-ir callargs.c </dev/null >callargs.ir && [ -s callargs.ir ] || stop "FTLC on callargs.c"
m=$(sed -n '/^func main(/,/^}/p' callargs.ir) && [ -n "$m" ] || stop "no main in callargs.ir"; echo "$m"
echo "== proofs in E.lean"; lean E.lean >E.out 2>&1 || { cat E.out; stop E.lean; }; grep axioms E.out || stop 'no axiom lines from E.lean'
echo "== R35: places where P1, P2, P6 have their shape; 16 ordinary programs (the 8 held-out ones left out)"
mkdir -p "$S/ord" && cp "$R/lean-toolchain" "$S/ord" && cd "$S/ord" || stop "folder $S/ord"
ORD=b6fae0f6d48654d3c2d1b88cef87f9b8d4e81ddf   # head of pull request 398; the same files are on main since then
git -C "$R" cat-file -e $ORD 2>/dev/null || git -C "$R" fetch -q origin $ORD || stop "git fetch origin $ORD"
for p in bignum_fib bit_count bst_insert exceptions graph_bfs json_parse kmeans knapsack merge_sort order_report poly_eval prefix_sums state_monad string_builder utf8_decode wordcount; do
  git -C "$R" show $ORD:benchmarks/ordinary/programs/$p.lean > $p.lean && [ -s $p.lean ] || stop "$p.lean is not at $ORD"
  $LN emit-llvm $p.lean -o $p.ll </dev/null >/dev/null 2>$p.err && [ -s $p.ll ] || { cat $p.err; stop "emit-llvm $p"; }; done
python3 -I "$H/census.py" *.ll >census.txt && [ -s census.txt ] || stop census.py; column -t census.txt
