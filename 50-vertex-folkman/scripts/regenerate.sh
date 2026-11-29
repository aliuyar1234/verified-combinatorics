#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .work
"${CXX:-c++}" -std=c++20 -O3 scripts/certificate.cpp -o .work/certificate
for n in 14 23 51 61; do
    .work/certificate "data/graph$n.txt" > ".work/$n.cert"
    if [[ $n == 23 ]]; then
        python3 scripts/render23.py .work/23.cert
    else
        python3 scripts/render.py "$n" ".work/$n.cert"
    fi
done
