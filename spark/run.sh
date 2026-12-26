#!/bin/sh
# Build and time the kernels on one core of an ARM64 Linux machine.
#   CORE=19 sh run.sh OUTDIR          needs clang (CC), ld.lld, python3, taskset and libc headers
# Optional: SAMPLES (25), MICROS (2000, shortest sample), SIZES. RUN replaces `taskset -c CORE`, to try the script under QEMU.
set -eu
here=$(cd "$(dirname "$0")" && pwd); out=${1:?OUTDIR}; mkdir -p "$out"; out=$(cd "$out" && pwd)
cc="${CC:-clang} ${CFLAGS:-}"; run=${RUN:-taskset -c ${CORE:?set CORE, the core to run on}}
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || { echo "the files are not the delivered ones"; exit 1; }
obj=$out/obj; mkdir -p "$obj"; : > "$obj/variants.h"; : > "$obj/code.s"
names="compaction pipeline max sum xor map bytes squares tenths thirds odd"
entry() { # program number, name, variant, directory, SVE
  s="entry_$1_$4"
  grep -q "^$s:" "$obj/code.s" || printf '.globl %s\n.type %s, %%function\n.balign 64\n%s: .incbin "%s"\n.size %s, . - %s\n' "$s" "$s" "$s" "$here/code/$4/$2.bin" "$s" "$s" >> "$obj/code.s"
  echo "V($1, \"$3\", ENTRY, 8, $5, $s)" >> "$obj/variants.h"
}
cfun() { # program number, form, variant, flags name, flags
  s="c_$1_$2_$4"; w=8; [ "$2" -lt 2 ] || w=4; [ "$2" -lt 2 ] || [ "$1" != 6 ] || w=1
  if $cc -O3 $5 -DPROGRAM="$1" -DFORM="$2" -Dkernel="$s" -w -c "$here/kernels.c" -o "$obj/$s.o" 2> "$obj/log"; then
    echo "V($1, \"$3 $4\", C, $w, 1, $s)" >> "$obj/variants.h"
  else grep -q '#error none' "$obj/log" || grep -q 'error: none' "$obj/log" || { cat "$obj/log"; exit 1; }; fi
}
i=0
for n in $names; do
  entry $i $n "plan step 6" before 1
  entry $i $n "plan step 7" now 1
  [ $n != odd ] || entry $i $n "plan step 7 without SVE" now 0
  for f in "0 C on slots" "1 by hand on slots" "2 C on own width" "3 by hand on own width"; do
    cfun $i "${f%% *}" "${f#* }" neon -march=armv8-a
    cfun $i "${f%% *}" "${f#* }" sve -march=armv9-a
    [ -n "${NONATIVE:-}" ] || cfun $i "${f%% *}" "${f#* }" native -mcpu=native
  done
  i=$((i + 1))
done
$cc -c "$obj/code.s" -o "$obj/code.o"
$cc -O2 -Wall -I"$obj" "$here/time.c" "$obj/code.o" "$obj"/c_*.o -fuse-ld=lld ${LDFLAGS:-} -o "$out/time"
{ date -u; uname -a; $cc --version; [ -z "${CORE:-}" ] || { c=/sys/devices/system/cpu/cpu$CORE; echo "core $CORE"; for f in regs/identification/midr_el1 cpufreq/scaling_governor cpufreq/scaling_cur_freq cpufreq/cpuinfo_max_freq; do echo "$f $(cat $c/$f 2>/dev/null || echo unknown)"; done; }
  for f in /proc/sys/abi/sve_default_vector_length /proc/sys/kernel/perf_event_paranoid /sys/kernel/mm/transparent_hugepage/enabled /proc/loadavg; do echo "$f $(cat $f 2>/dev/null || echo unknown)"; done; } > "$out/machine.txt"
$run "$out/time" "${SAMPLES:-25}" "${MICROS:-2000}" ${SIZES:-1000 4096 100000 1000000 10000000} > "$out/times.csv"
{ echo "after: $(cat /proc/loadavg)"; [ -z "${CORE:-}" ] || cat "/sys/devices/system/cpu/cpu$CORE/cpufreq/scaling_cur_freq" 2>/dev/null || true; } >> "$out/machine.txt"
python3 -I "$here/table.py" "$out/times.csv" > "$out/TABLE.md"
echo "done: $out/TABLE.md, times.csv, machine.txt"
