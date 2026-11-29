#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

git diff --exit-code 987b087 -- lean/CaccettaHaggkvist/Defs.lean lean/CaccettaHaggkvist/Targets.lean
git diff --exit-code 43f2ae3 -- 'lean/CaccettaHaggkvist/Canon6*.lean' lean/CaccettaHaggkvist/OutRegularBlowup.lean
python3 - <<'CHECK'
from pathlib import Path
import re
banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|LC\.sorryAx")
files = [*Path("lean").glob("*.lean"), *Path("lean/CaccettaHaggkvist").rglob("*.lean")]
hits = [(str(path), n, m.group()) for path in files
        for n, line in enumerate(path.read_text().splitlines(), 1)
        for m in banned.finditer(line)]
# The frozen target's instruction comment has contained this word since the baseline.
if hits != [("lean/CaccettaHaggkvist/Targets.lean", 6, "sorry")]:
    raise SystemExit(f"Unexpected Lean source tokens: {hits}")
CHECK
python3 experiments/ch_check.py experiments/ind3419.json
python3 experiments/ch6_verify_exact.py experiments/ch6_record_338775.json --interval
python3 -S experiments/ch6_mul_verify.py experiments/ch6_record_alltime.json --interval
python3 -S experiments/ch6_mul_verify.py experiments/ch6_single_record.json --interval
python3 -S experiments/ch6_check.py experiments/ch6_regular_33875.json --reduced-psd
square=$(python3 -S experiments/ch6_witness_square.py experiments/ch6_regular_33875.json)
[[ "$square" == "-7515768735464006093787136000000" ]]
echo "Witnessed-square score on the earlier obstruction: $square"
python3 -S experiments/ch6_check.py experiments/ch6_products_obstruction.json --reduced-psd
python3 -S experiments/ch6_mul_primal.py experiments/ch6_products_obstruction.json --union
python3 -S experiments/ch6_check.py experiments/ch6_single_obstruction.json --reduced-psd
python3 -S experiments/ch6_mul_primal.py experiments/ch6_single_obstruction.json --single
experiments/ch6_build_lean.sh
cd lean
audit=$(lake env lean CaccettaHaggkvist/Verify.lean)
printf '%s\n' "$audit"
for name in ch_oriented_record beat_hkn2017 ch_digraph_record ch_oriented_record_6 beat_volec2014 ch_digraph_record_6 ch_oriented_record_alltime beat_volec_unpublished ch_digraph_record_alltime; do
  expected="'CaccettaHaggkvist.Solution.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fxq "$expected" <<< "$audit" || { echo "Unexpected axiom report for $name." >&2; exit 1; }
done
grep -Fxq "'CaccettaHaggkvist.Canon6.weighted_six' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$audit"
lake env leanchecker CaccettaHaggkvist.Solution
../experiments/ch6_build_lean.sh --replay
echo 'The public theorem checks and standalone kernel replays passed.'
