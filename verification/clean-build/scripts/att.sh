# att.sh <new work directory> [names]: the source attacks, by the ordinary build and by the clean process
D=$(cd "$(dirname "$0")/.." && pwd); mkdir "$1" || exit 1; S=$(realpath "$1"); shift # programs of the toolchain from PATH, not those of elan
export LEAN_NUM_THREADS=4 LEAN_NATIVE_TELEMETRY=off
mkdir -p $S/aord $S/aclean
for p in ${@:-$(cd $D/attacks; ls src_*.lean | sed 's/.lean$//')}; do
  rm -rf $S/aord/$p; mkdir -p $S/aord/$p
  ATTACK_DIR=$S/aord/$p timeout 200 $D/.lake/build/bin/ordinary-dump $D/attacks/$p.lean $S/aord/$p > $S/aord/$p/log 2>&1; r=$?
  case $p in src_eval*) for i in $(seq 50); do [ -f $S/aord/$p/attacked ] && break; sleep 0.1; done;; esac
  echo "== $p ordinary rc=$r $(grep -m2 error $S/aord/$p/log | cut -c1-200)"
  LABEL=$D/attacks bash $D/scripts/cmp.sh $S/aord $S/aclean $p
  for d in $S/aord/$p $S/aclean/$p; do
    [ -f $d/stock.c ] || continue
    leanc -O1 -o $d/bin $d/stock.c > $d/leanc.log 2>&1 && echo "   $(basename $(dirname $d)): $(timeout 20 $d/bin 2>&1 | tr '\n' ' ')" || echo "   leanc failed $(grep -m1 error $d/leanc.log|cut -c1-200)"
  done
done
