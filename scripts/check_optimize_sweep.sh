#!/usr/bin/env bash
# Run one `lean-native optimize` sweep and check its decision and emitted files.
#
#   check_optimize_sweep.sh <require-gain|follow-gain> <source.lean> <out-dir> <cone>[:dag]...
#
# <cone> is the Lean name of a top-level function. `:dag` also requires that its DAG candidate is
# proposed, and landed when the gate passes.
# require-gain: the gate must pass, and every <cone> must be certified.
# follow-gain:  the gate may pass or refuse, but must agree with the measured medians: a pass
#               certifies every <cone>, a refusal writes no certificate.
# Env: LEAN_NATIVE (binary), TL_BIN, TL_FLAGS, TL_TRUST_DOMAIN.
set -euo pipefail

mode=$1 src=$2 out=$3
shift 3
[[ $mode == require-gain || $mode == follow-gain ]] || { echo "unknown mode $mode" >&2; exit 2; }
(($#)) || { echo "no cones named" >&2; exit 2; }
lean_native=${LEAN_NATIVE:-./.lake/build/bin/lean-native}
read -ra tl_flags <<<"${TL_FLAGS---no-daemon --no-telemetry --json}"
stem=$(basename "$src" .lean)
receipts=$out/certs/receipts.json
stage1=$out/${stem}Optimized.lean
stage2=$out/certs/Certs/${stem}Cert.lean

fail() { echo "::error::$stem: $*" >&2; exit 1; }
check() { jq -e --arg src "$src" "$1" "$receipts" >/dev/null || fail "receipt check failed: $1"; }

rm -f "$receipts"
status=0
"$lean_native" optimize "$src" --out-dir "$out" --runs 11 || status=$?
[[ -f $receipts ]] || fail "no receipt (optimize exited $status)"
# `jq` runs each check once per value in the file and reports the last result.
jq -se 'length == 1 and (.[0] | type == "object")' "$receipts" >/dev/null || fail "receipt is not one JSON object"
jq -c 'del(.cones)' "$receipts"
check '.source_file == $src'

# `== true` and `== false` throughout: in jq every other value except null counts as true.
check '.runs == 11 and .gate_runs_ok == true and .error_count == 0 and .work_units_matched == true and .digests_matched == true'
check '[.aa_ref1_median_ns, .aa_ref2_median_ns, .ab_ref_median_ns, .ab_opt_median_ns]
  | all(.[]; type == "number" and . == floor and . > 0)'
check '(.cones | type == "array") and all(.cones[]; .certified | type == "boolean")
  and .certified_cone_count == ([.cones[] | select(.certified)] | length)'
for arg in "$@"; do
  cone=${arg%:dag}
  check "[.cones[] | select(.decl == \"l_$cone\")]
    | length == 1 and .[0].fast_check_passed == true and .[0].cert_candidate == true"
  [[ $arg == "$cone" ]] || check "[.cones[] | select(.decl == \"l_$cone\")][0].dag_proposed == true"
done

# The gate's rule, recomputed from the medians.
check 'def gain: if .ab_ref_median_ns > .ab_opt_median_ns
    then ((.ab_ref_median_ns - .ab_opt_median_ns) * 1000 / .ab_ref_median_ns | floor) else 0 end;
  def spread: ([.aa_ref1_median_ns, .aa_ref2_median_ns] | (max - min) * 1000 / min | floor);
  .ab_gain_permille == gain and .aa_spread_permille == spread
    and .gate_passed == (gain > 0 and gain >= 2 * spread)'

passed=$(jq -r .gate_passed "$receipts")
if [[ $passed == true ]]; then
  [[ $status == 0 ]] || fail "gate passed but optimize exited $status"
  check '.certs_emitted == true and .gate_reason == "ok"'
  check ".certified_cone_count >= $#"
  for arg in "$@"; do
    cone=${arg%:dag}
    check "[.cones[] | select(.decl == \"l_$cone\")][0].certified == true"
    [[ $arg == "$cone" ]] || check "[.cones[] | select(.decl == \"l_$cone\")][0].dag_landed == true"
    grep -q "@\[csimp\] theorem ${cone}_csimp" "$stage1" || fail "no ${cone}_csimp"
    grep -q "private theorem ${cone}_lnir_veir_cert" "$stage2" || fail "no ${cone}_lnir_veir_cert"
  done
  lean "$stage1"
  "$TL_BIN" "${tl_flags[@]}" build --project-dir "$out/certs" --trust-domain "$TL_TRUST_DOMAIN"
  echo "$stem: certified"
else
  [[ $mode == follow-gain ]] || fail "gate refused: $(jq -r .gate_reason "$receipts")"
  [[ $status == 1 ]] || fail "gate refused but optimize exited $status"
  check '.certified_cone_count == 0 and .certs_emitted == false and .dag_landed_count == 0
    and all(.cones[]; .dag_landed == false)
    and .gate_reason == (if .ab_gain_permille == 0 then "ab_gain_permille = 0"
      else "ab_gain_permille \(.ab_gain_permille) < 2 * aa_spread_permille \(.aa_spread_permille)" end)'
  # Everything `optimizeArtifactPaths` names except the receipt.
  for file in "$stage1" "$stage2" "$out/certs/Certs.lean" "$out/certs/lakefile.lean" "$out/certs/lean-toolchain"; do
    [[ ! -e $file && ! -L $file ]] || fail "refused but wrote $file"
  done
  echo "$stem: refused, no certificates ($(jq -r .gate_reason "$receipts"))"
fi
