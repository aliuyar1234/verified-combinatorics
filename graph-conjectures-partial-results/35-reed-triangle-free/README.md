# Reed's Conjecture for Triangle-Free Graphs, Δ ∈ {5, 6}

Lean 4 sources for Section 2 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- Brooks' theorem for every k ≥ 3 (`FinGraph.brooks`), closing the Δ ≤ 3 and Δ ≤ 4 calibrations.
- Lovász's degree-partition lemma with vertex-dependent budgets (`FinGraph.lovasz_partition`).
- A counterexample at Δ = 5 contains two adjacent degree-5 vertices; at Δ = 6 the degree-6 vertices induce a non-bipartite graph (`delta5_of_independent_degree5`, `delta6_of_bipartite_degree6`).
- Minimal-counterexample reductions, regular completion, and two barriers to specific proof strategies.

**Open.** Both headline targets (Δ ≤ 5 ⇒ 4 colors, Δ ≤ 6 ⇒ 5 colors) remain open.

## Check

```
cd lean
lake build
lake env lean ReedTriangleFree/Verify.lean
lake env leanchecker ReedTriangleFree.Solution
```

The frozen statements are `lean/ReedTriangleFree/Defs.lean` and `lean/ReedTriangleFree/Targets.lean` (baseline commit `28c12b0` of the original project repository). Search scripts and project notes are not mirrored here.
