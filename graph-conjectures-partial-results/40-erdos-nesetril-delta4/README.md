# Erdős–Nešetřil Strong Edge-Coloring Conjecture at Δ = 4

Lean 4 sources for Section 4 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- 20 colors under a four-cycle condition (`square_incident_coloring`, `square_cover_20`).
- The Huang–Santana–Yu bound of 21 is equivalent to its connected triangle-free 4-regular case (`hsy_iff_triangleFree_regular`).
- Exact strong chromatic indices of the C5 blowup (20), K4,4 (16) and the double C8 blowup (16), plus obstructions to factor and local-extension strategies.

**Open.** The bound 20 at Δ = 4 and the Brualdi–Quinn Massey bound 16 remain open.

## Check

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker ErdosNesetril.Solution
```

The frozen statements are `lean/ErdosNesetril/Defs.lean` and `lean/ErdosNesetril/Targets.lean` (baseline commit `b1c3961` of the original project repository). Search scripts and project notes are not mirrored here.
