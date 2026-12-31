# cmp.sh <ord dir> <clean dir> [programs]: runs the clean process on each Main.olean and compares
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=4
B=/var/lib/orb-node/work/b174628d-cbf0-47ff-95a5-83f3791cf4ca/lean-native/verification/clean-build/.lake/build/bin/clean-build
o=$1; c=$2; shift 2
for p in ${@:-$(cd $o; ls -d */ | tr -d /)}; do
  [ -f $o/$p/Main.olean ] || { echo "$p: no Main.olean"; continue; }
  rm -rf $c/$p; mkdir -p $c/$p
  timeout 250 $B $o/$p/Main.olean $c/$p "${LABEL-benchmarks/ordinary/programs}/$p.lean" > $c/$p/log 2> $c/$p/time; r=$?
  s="$p rc=$r"
  for f in stock.c module.json fallbacks.json order; do
    if [ ! -f $c/$p/$f ]; then s="$s $f:-"; elif cmp -s $o/$p/$f $c/$p/$f; then s="$s $f:same"; else s="$s $f:DIFF"; fi
  done
  echo "$s $(grep -m1 '^REFUSED' $c/$p/log | cut -c1-300)"
done
