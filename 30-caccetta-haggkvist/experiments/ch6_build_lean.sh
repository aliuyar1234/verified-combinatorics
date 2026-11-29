#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
export PATH="$HOME/.elan/bin:$PATH"

# Batches keep several memory-intensive proof reductions from starting at once.
jobs="${CH6_JOBS:-4}"
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo 'CH6_JOBS must be a positive integer.' >&2
  exit 2
fi
case "${1:-build}" in
  build) runner=(lake build) ;;
  --replay)
    lake build CaccettaHaggkvist.Verify
    lake env python3 ../experiments/ch6_replay.py "$jobs"
    exit
    ;;
  *) echo 'Use build or --replay.' >&2; exit 2 ;;
esac

# An already complete build only needs Lake's normal dependency check.
if lake --quiet --no-build build >/dev/null 2>&1; then
  lake build
  exit
fi

run_parts() {
  local src name
  local -a modules=()
  for src in "$@"; do
    name="${src##*/}"
    modules+=("CaccettaHaggkvist.${name%.lean}")
    if (( ${#modules[@]} == jobs )); then
      "${runner[@]}" "${modules[@]}"
      modules=()
    fi
  done
  if (( ${#modules[@]} )); then
    "${runner[@]}" "${modules[@]}"
  fi
}

run_parts CaccettaHaggkvist/Canon6Check[0-5]_*.lean
run_parts CaccettaHaggkvist/Flag6B[024]_*.lean
run_parts CaccettaHaggkvist/LinearLanes6_*.lean
run_parts CaccettaHaggkvist/BatchWeightRow[0-5].lean
run_parts CaccettaHaggkvist/LinearCacheCheck6_*.lean
run_parts CaccettaHaggkvist/ProductRows6_*.lean
lake build CaccettaHaggkvist.ProductStemChecked6 CaccettaHaggkvist.ProductKernel6
run_parts CaccettaHaggkvist/ClassCheck6_*.lean
lake build
