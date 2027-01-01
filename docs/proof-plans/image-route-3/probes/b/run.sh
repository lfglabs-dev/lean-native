#!/bin/bash
# Usage: run.sh CLONE WORK. CLONE has its packages built (root and verification/machine-code/x86-64/plans).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); clone=$1; work=$2
mkdir -p "$work"; cp "$here"/*.lean "$work/"; cp -r "$here/user" "$here/other" "$work/"
sed "s|CLONE|$clone|" "$here/lakefile.toml" > "$work/lakefile.toml"
cp "$clone/lean-toolchain" "$work/"; cd "$work"
lake build merge gate base-gate files 2>&1 | tail -3
export LEAN_PATH="$(lake env printenv LEAN_PATH):$work/user"
lean -R user -o user/Main.olean user/Main.lean
lean -R other -o other/Main.olean other/Main.lean
lean -o "$work/user/Cases.olean" Cases.lean
bin=.lake/build/bin; export LEAN_ABORT_ON_PANIC=1
$bin/merge --record | tee record.txt
$bin/files > files.tsv
want=$(awk '$1 == "Entry.ComputesArray" {print $2}' record.txt); check=$(awk '$1 == "Image.check" {print $2}' record.txt)
# case NAME THEOREM PREFIX PROGRAM FUNCTION [MERGE OPTION]
# `timeout` is not part of the gate. Its exit code is 124.
case_() {
  local name=$1 thm=$2 pre=$3 prog=$4 fn=$5; shift 5
  local d="$work/cases/$name"; rm -rf "$d"; mkdir -p "$d/gate"
  echo "== $name"
  $bin/merge Cases "$thm" "$pre" "$d/Proof.olean" "$@"
  cp "$prog/Main.olean" "$d/Main.olean"
  for m in Main Proof; do printf '%s\t%s\t%s\n' $m "$d/$m.olean" "$(sha256sum < "$d/$m.olean" | cut -c1-64)"; done > "$d/table.tsv"
  local t=$thm; [ "$pre" = - ] || t=${thm#"$pre".}
  timeout 180 $bin/gate "$clone/.lake/build/lib/lean" "$d/table.tsv" "$fn" "$t" "$want" "$check" "$d/gate" || echo "  exit $?"
}
case_ good              Good.installed    -       user  keep
case_ forged-computes   Trivial.installed Trivial user  keep
case_ forged-bytesOf    Bytes.installed   Bytes   user  keep
case_ forged-check      Check.installed   Check   user  keep
case_ f-another         Other.installed   -       user  keep
case_ f-beside          Beside.installed  -       user  Beside.mine
case_ f-again           Again.installed   Again   user  keep
case_ f-other-program   Good.installed    -       other keep
case_ one-bit           Good.installed    -       user  keep flip
case_ one-bit-type      Good.installed    -       user  keep flip-type
case_ dropped-constant  Good.installed    -       user  keep drop=Image.check
case_ mask              Mask.installed    -       user  keep
case_ number-by-name    Named.installed   -       user  keep
case_ axiom             Axiom.installed   -       user  keep

# The second form: the library is in the base of the gate.
second() {
  local name=$1 thm=$2 pre=$3 prog=$4 fn=$5; shift 5
  local d="$work/cases/$name"; rm -rf "$d"; mkdir -p "$d/gate" "$d/lib"
  echo "== $name"
  ln -s "$clone/.lake/build/lib/lean/LeanNative" "$d/lib/LeanNative"
  $bin/merge Cases "$thm" "$pre" "$d/Proof.olean" "library=$d/lib/ImageLibrary.olean"
  cp "$prog/Main.olean" "$d/Main.olean"
  for m in Main Proof; do printf '%s\t%s\t%s\n' $m "$d/$m.olean" "$(sha256sum < "$d/$m.olean" | cut -c1-64)"; done > "$d/table.tsv"
  local t=$thm; [ "$pre" = - ] || t=${thm#"$pre".}
  $bin/base-gate "$d/lib" "$d/table.tsv" "$fn" "$t" "$(sha256sum < "$d/lib/ImageLibrary.olean" | cut -c1-64)" "$d/gate" || true
}
second base-good            Good.installed    -       user  keep
second base-forged-computes Trivial.installed Trivial user  keep
second base-f-other-program Good.installed    -       other keep
