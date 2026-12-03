# List Edge-Coloring of Complete Graphs

Lean 4 sources for Section 5 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- The Alon–Tarsi coefficient criterion for K_n (`alon_tarsi_kn`, `alon_tarsi_mod`).
- K4 and K6 are (n−1)-edge-choosable (`lec_k4`, `lec_k6`); for K6 the kernel evaluates the signed coloring sum −720 · 24^15.
- Sieve, fixed-vertex and subloop-doubling lemmas used by the paper proof that p^p divides Jafari's signed count S_{p²+1} (the divisibility itself is argued on paper, not machine-checked).

**Open.** K50, K56, K64, K76, K92 and the even-order conjecture remain open.

## Check

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker ListEdgeKn.Solution
```

The frozen statements are `lean/ListEdgeKn/Defs.lean` and `lean/ListEdgeKn/Targets.lean` (baseline commit `a7373ec` of the original project repository). Search scripts and project notes are not mirrored here.
