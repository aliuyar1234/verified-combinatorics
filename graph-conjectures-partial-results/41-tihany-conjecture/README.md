# Erdős–Lovász Tihany Conjecture

Lean 4 sources for Section 3 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- Formalized known cases (3,3) and (3,5) and the high-clique milestones for (4,4) and (3,6).
- General odd-wheel splitting (`generalized_odd_wheel_split`) and antihole splitting (`split_of_seven_antihole`, `clique_antihole_split`).
- (4,4) reduced to exactly 7-chromatic locally bipartite graphs with no induced complement of C7 (`tihany_44_local_reduction`).
- A (3,6) counterexample with ω = 4 has at least 25 vertices (`order_at_least_twenty_five_36`).

**Open.** (4,4), (3,6), (2,5) and the full conjecture remain open.

## Check

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker Tihany.Solution
```

The frozen statements are `lean/Tihany/Defs.lean` and `lean/Tihany/Targets.lean` (baseline commit `84566dc` of the original project repository). Search scripts and project notes are not mirrored here.
