#!/usr/bin/env bash
# Run one `lean-native optimize` sweep and check its decision and emitted files.
#
#   check_optimize_sweep.sh <require-gain|follow-gain> <source.lean> <out-dir> <cone>[:dag]...
#
# <cone> is the Lean name of a top-level function of two `UInt64`. `:dag` also requires that its DAG candidate is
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
check() {
  jq -e --arg src "$src" --arg stage1 "$stage1" --arg stage2 "$stage2" "$1" "$receipts" >/dev/null ||
    fail "receipt check failed: $1"
}

# Everything `optimizeArtifactPaths` names besides the receipt.
emitted=("$stage1" "$stage2" "$out/certs/Certs.lean" "$out/certs/lakefile.lean" "$out/certs/lean-toolchain")
rm -f "$receipts" "${emitted[@]}"
status=0
"$lean_native" optimize "$src" --out-dir "$out" --runs 11 || status=$?
[[ -f $receipts ]] || fail "no receipt (optimize exited $status)"
# `jq` keeps the last of two equal keys and runs each check once per value in the file, so this comes first.
python3 -I - "$receipts" <<'PY' || fail "receipt is not one JSON object with distinct keys"
import json, sys
def distinct(pairs):
    if len(dict(pairs)) != len(pairs):
        sys.exit('repeated key')
    return dict(pairs)
with open(sys.argv[1], encoding='utf-8') as file:
    sys.exit(not isinstance(json.load(file, object_pairs_hook=distinct), dict))
PY
jq -c 'del(.cones)' "$receipts"
check '.source_file == $src'
# Exactly the fields that `receiptToJson` writes, so a new field needs a decision here.
check 'keys == (["source_file", "runs", "aa_ref1_median_ns", "aa_ref2_median_ns", "aa_spread_permille",
  "ab_ref_median_ns", "ab_opt_median_ns", "ab_gain_permille", "work_units", "digest", "error_count",
  "work_units_matched", "digests_matched", "certified_cone_count", "beats_control_2x", "gate_runs_ok",
  "gate_beats_control_2x", "gate_passed", "cert_candidate_count", "certs_emitted", "gate_reason",
  "dag_proposed_count", "dag_landed_count", "cones"] | sort)'
check '.cones | type == "array" and all(.[]; keys == (["decl", "call_free", "fast_check_status",
  "fast_check_passed", "fast_check_samples", "certified", "input_hash", "output_hash", "changed_by_passes",
  "stage1_module", "stage2_cert", "cert_candidate", "dag_proposed", "dag_landed"] | sort))'

# `== true` and `== false` throughout: in jq every other value except null counts as true.
check '.runs == 11 and .gate_runs_ok == true and .error_count == 0 and .work_units_matched == true and .digests_matched == true'
check '[.aa_ref1_median_ns, .aa_ref2_median_ns, .ab_ref_median_ns, .ab_opt_median_ns]
  | all(.[]; type == "number" and . == floor and . > 0 and . < 1e12)'
check '[.cones[].decl] | all(.[]; type == "string" and test("\\A[A-Za-z0-9_.]+\\z")) and length == (unique | length)'
# FastCheck takes 25 boundary words (all pairs for two parameters) and 256 random samples, or 256 samples for
# more parameters. A sampled cone is a candidate exactly if the passes changed it; one landed only in part is not
# sampled as a whole.
# A refuted cone stops `optimize` before the benchmark, so no cone here has failed.
check 'all(.cones[];
  all(.call_free, .fast_check_passed, .changed_by_passes, .cert_candidate, .certified, .dag_proposed, .dag_landed;
    type == "boolean")
  and (.fast_check_samples | . == 0 or . == 256 or . == 25 + 256 or . == 25 * 25 + 256)
  and .fast_check_passed == (.fast_check_samples > 0)
  and .fast_check_status == (if .fast_check_passed then "passed" else "skipped" end)
  and (.changed_by_passes or .input_hash == .output_hash)
  and .cert_candidate == (.fast_check_passed and .changed_by_passes)
  and ((.certified | not) or .cert_candidate) and ((.dag_landed | not) or .dag_proposed)
  and ((.dag_landed and .fast_check_passed | not) or .changed_by_passes)
  and .stage1_module == (if .certified then $stage1 else "" end)
  and .stage2_cert == (if .certified then $stage2 else "" end))'
check 'def count(f): [.cones[] | select(f)] | length;
  .certified_cone_count == count(.certified) and .cert_candidate_count == count(.cert_candidate)
  and .dag_proposed_count == count(.dag_proposed) and .dag_landed_count == count(.dag_landed)'
# Every function of the source file is reported, and each one of the form `(x y : UInt64) : UInt64` got all 881 samples.
defs=$(sed -nE 's/^(@\[noinline\] )?def ([A-Za-z0-9_]+)( .*)$/\2\3/p' "$src")
[[ $(grep -cE '(^|[^[:alnum:]_])def ' "$src") == $(wc -l <<<"$defs") ]] || fail "a definition in $src has another form"
while read -r name rest; do
  decl=l_$name
  [[ $name != main ]] || decl=_lean_main
  check "[.cones[].decl] | index(\"$decl\") != null"
  [[ ! $rest =~ ^\([a-z]\ [a-z]\ :\ UInt64\)\ :\ UInt64\ := ]] ||
    check ".cones[] | select(.decl == \"$decl\") | .fast_check_samples == 25 * 25 + 256"
done <<<"$defs"
for arg in "$@"; do
  cone=${arg%:dag}
  check "[.cones[] | select(.decl == \"l_$cone\")]
    | length == 1 and .[0].fast_check_samples == 25 * 25 + 256 and .[0].cert_candidate == true"
  [[ $arg == "$cone" ]] || check "[.cones[] | select(.decl == \"l_$cone\")][0].dag_proposed == true"
done

# The gate's rule, recomputed from the medians.
check 'def gain: if .ab_ref_median_ns > .ab_opt_median_ns
    then ((.ab_ref_median_ns - .ab_opt_median_ns) * 1000 / .ab_ref_median_ns | floor) else 0 end;
  def spread: ([.aa_ref1_median_ns, .aa_ref2_median_ns] | (max - min) * 1000 / min | floor);
  (gain > 0 and gain >= 2 * spread) as $wins
  | .ab_gain_permille == gain and .aa_spread_permille == spread
    and .gate_passed == $wins and .gate_beats_control_2x == $wins and .beats_control_2x == $wins'

passed=$(jq -r .gate_passed "$receipts")
if [[ $passed == true ]]; then
  [[ $status == 0 ]] || fail "gate passed but optimize exited $status"
  check '.certs_emitted == true and .gate_reason == "ok"'
  check ".certified_cone_count >= $#"
  for arg in "$@"; do
    cone=${arg%:dag}
    check "[.cones[] | select(.decl == \"l_$cone\")][0].certified == true"
    [[ $arg == "$cone" ]] || check "[.cones[] | select(.decl == \"l_$cone\")][0].dag_landed == true"
  done
  for file in "${emitted[@]}"; do
    [[ -f $file ]] || fail "gate passed but $file is missing"
  done
  # The two files state one theorem for each certified cone, named or not (`cleanNameOf`), in the expected form.
  certified=$(jq -r '.cones[] | select(.certified) | .decl | ltrimstr("l_") | gsub("\\."; "_")' "$receipts" | sort)
  [[ $(sed -n 's/^@\[csimp\] theorem \([^ ]*\)_csimp :.*/\1/p' "$stage1" | sort) == "$certified" ]] ||
    fail "the _csimp theorems are not those of the certified cones"
  [[ $(sed -n 's/^private theorem \([^ ]*\)_lnir_veir_cert (.*/\1/p' "$stage2" | sort) == "$certified" ]] ||
    fail "the _lnir_veir_cert theorems are not those of the certified cones"
  # And no others, however they are written: besides these only the emitter's `lnir_` helper lemmas (`certHelperLemmas`).
  theorems() {
    tr -s '[:space:]' ' ' <"$1" | grep -oE '(^|[^[:alnum:]_])(theorem|lemma) [^ ]+' | sed -E 's/.*(theorem|lemma) //' |
      grep -vxE 'lnir_(add_lit_assoc|sub_lit|and_lit_assoc|and_ones|ones_and|or_ones|ones_or|xor_left_comm|xor_cancel_left|shiftLeft_lit|ushiftRight_lit|umod_pow2)' | sort
  }
  [[ $(theorems "$stage1") == "$(sed 's/$/_csimp/' <<<"$certified")" ]] || fail "$stage1 states another theorem"
  [[ $(theorems "$stage2") == "$(sed 's/$/_lnir_veir_cert/' <<<"$certified")" ]] || fail "$stage2 states another theorem"
  [[ $(<"$out/certs/Certs.lean") == "import Certs.${stem}Cert" ]] || fail "Certs.lean does not import the certificate"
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
  for file in "${emitted[@]}"; do
    [[ ! -e $file && ! -L $file ]] || fail "refused but wrote $file"
  done
  echo "$stem: refused, no certificates ($(jq -r .gate_reason "$receipts"))"
fi
