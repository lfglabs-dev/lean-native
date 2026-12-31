# feat.sh [names]: ordinary build and clean process of each feature program, compared; then both C texts compiled and run
S=/var/lib/orb-node/work/scratch
D=/var/lib/orb-node/work/b174628d-cbf0-47ff-95a5-83f3791cf4ca/lean-native/verification/clean-build
T=/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.37.1/bin
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off
mkdir -p $S/ford $S/fclean
for p in ${@:-$(cd $D/features; ls *.lean | sed 's/.lean$//')}; do
  rm -rf $S/ford/$p; mkdir -p $S/ford/$p
  if ! timeout 200 $D/.lake/build/bin/ordinary-dump $D/features/$p.lean $S/ford/$p > $S/ford/$p/log 2>&1; then echo "$p ORDINARY FAILED: $(grep -v '^$' $S/ford/$p/log | head -3 | cut -c1-300)"; [ -f $S/ford/$p/Main.olean ] || continue; fi
  LABEL=$D/features bash $S/cmp.sh $S/ford $S/fclean $p
  out=
  for d in $S/ford/$p $S/fclean/$p; do
    [ -f $d/stock.c ] || continue
    $T/leanc -O1 -o $d/bin $d/stock.c > $d/leanc.log 2>&1 || { out="$out|leanc failed"; continue; }
    out="$out|$(timeout 20 $d/bin a b 2>&1; echo rc=$?)"
  done
  python3 -I - "$out" <<'E'
import sys
r=sys.argv[1].split('|',1)[1].split('|') if '|' in sys.argv[1] else []
print('   ', 'run: same' if len(r)==2 and r[0]==r[1] else 'run: '+repr(r)[:300])
E
done
