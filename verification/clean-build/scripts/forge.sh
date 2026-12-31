# forge.sh: false .olean files made from attacks/victim.lean; the clean process on each, then its program is run
S=/var/lib/orb-node/work/scratch
D=/var/lib/orb-node/work/b174628d-cbf0-47ff-95a5-83f3791cf4ca/lean-native/verification/clean-build
T=/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.37.1/bin
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off LEAN_ABORT_ON_PANIC=1
cd $D
rm -rf $S/victim $S/forged $S/fout; mkdir -p $S/victim $S/forged $S/fout
timeout 200 $D/.lake/build/bin/ordinary-dump $D/attacks/victim.lean $S/victim > $S/victim/log 2>&1 || { echo "victim failed"; head -20 $S/victim/log; exit 1; }
$T/leanc -O1 -o $S/victim/bin $S/victim/stock.c && echo "ordinary prints: $($S/victim/bin)"
$D/.lake/build/bin/forge $S/victim/Main.olean $S/forged > $S/forged/log 2>&1 || { echo "forge failed"; head -20 $S/forged/log; exit 1; }
for d in $S/forged/honest/ $(ls -d $S/forged/*/ | grep -v /honest/); do
  p=$(basename $d); o=$S/fout/$p; mkdir -p $o
  timeout 120 $D/.lake/build/bin/clean-build $d/Main.olean $o > $o/log 2> $o/err; rc=$?
  if [ $rc = 0 ]; then
    same=$(cmp -s $o/stock.c $S/fout/honest/stock.c && echo "C same as honest" || echo "C differs")
    if $T/leanc -O1 -o $o/bin $o/stock.c > $o/leanc.log 2>&1; then r=$(ulimit -s 8192; timeout 10 $o/bin 2>&1 | head -c 200; echo " rc=${PIPESTATUS[0]}"); else r="leanc failed"; fi
    echo "$p | OK | $same | $r"
  else echo "$p | rc=$rc | $(grep REFUSED $o/log | head -1 | cut -c1-230)$([ $rc -gt 1 ] && tail -2 $o/err | cut -c1-200)"; fi
done
