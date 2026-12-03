# Gallai's Path Decomposition Conjecture

Lean 4 sources for Section 7 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- Every union of three edge-disjoint Hamilton cycles has path number exactly 4 (`three_hamilton_cycles_four_paths`, `six_regular_needs_four`).
- Triangle absorption: a connected union of t ≥ 2 edge-disjoint triangles has path number at most t (`connected_triangle_partition`).
- A 22-vertex 6-regular obstruction to peeling, and exact path numbers of K6,6 and the octahedron.

**Open.** Δ = 6, the bipartite, triangle-free and 4-degenerate cases, and the full conjecture remain open.

## Check

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker GallaiPath.Solution
```

The frozen statements are `lean/GallaiPath/Defs.lean` and `lean/GallaiPath/Targets.lean` (baseline commit `b068130` of the original project repository). Search scripts and project notes are not mirrored here.
