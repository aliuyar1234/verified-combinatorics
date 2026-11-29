#!/usr/bin/env bash
# Reproduce the finite discovery runs described in RESULTS.md.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .work
for name in search445 extension445 bicirculants blocks7 cayley333 validate_colors; do
    "${CXX:-c++}" -std=c++20 -O3 "scripts/$name.cpp" -o ".work/$name"
done
for n in {4..65}; do .work/cayley333 "$n" > ".work/cyclic$n.log"; done
for n in 50 52 54 56 58 60 62; do .work/cayley333 "$n" dihedral 10000 14; done
.work/bicirculants 10
.work/bicirculants 11
.work/blocks7 data/graph23.txt
.work/blocks7 0 2
.work/blocks7 1 2
.work/search445 20 40000 19 > .work/20.log
.work/search445 21 60000 18 > .work/21.log
.work/search445 22 125000 17 > .work/22.log
.work/extension445 1 1700 data/search22-seed.txt > .work/e1.log
.work/extension445 2 1700 data/search22-seed.txt > .work/e2.log
awk '/^step/{getline; last=$0} END{print last}' .work/e1.log > .work/elite22.txt
for seed in 3 4; do
    .work/extension445 "$seed" 30000 .work/elite22.txt > ".work/e$seed.log"
done
solver="$(cd lean && lake env which cadical)"
python3 scripts/search333.py "$solver" 2100 51
py=.work/venv/bin/python
"$py" scripts/cover_cyclic.py .work/cayley333 .work/validate_colors
"$py" scripts/prune333.py .work/cyclic61.log 2 .work/cayley333
"$py" scripts/supercores.py
"$py" scripts/two_vertex.py 23 0 1 77 1200
"$py" scripts/two_vertex.py 22 0 1 231 1000 --conflicts 30000
"$py" scripts/two_vertex.py 51 0 1 60 250 --conflicts 3000
"$py" scripts/two_vertex.py 23 0 1 385 300 --fresh 3 --conflicts 2000
