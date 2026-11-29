# Aharoni–Berger Rainbow Matching Conjecture (2009)

## Statement
Every bipartite multigraph that is the union of $n$ matchings $M_1, \dots, M_n$, each of size at least $n + 1$, contains a **rainbow matching of size $n$** (one edge from each $M_i$, pairwise vertex-disjoint).

Proposed by Ron Aharoni and Eli Berger (*Rainbow matchings in $r$-partite $r$-graphs*, Electronic J. Combinatorics 2009), this conjecture generalizes the 59-year-old **Ryser–Brualdi–Stein Conjecture (1967)** on transversals of Latin squares (since an $n \times n$ Latin square is a proper $n$-edge-coloring of $K_{n,n}$ into $n$ matchings of size $n$, so adding any $(n+1)$-st edge to each color class forces a full transversal — in fact removing one color gives $n-1$ matchings of size $n$, forcing a partial transversal of size $n-1$ in every $n \times n$ Latin square!).

## Frozen Targets (`lean/AharoniBerger/Targets.lean`)
- Calibrations: `Target_AB_n2`, `Target_AB_n3`, `Target_Drisko_Bipartite`
- Exact small-$n$ multigraph & simple-graph milestones: `Target_AB_n4`, `Target_AB_n5`, `Target_AB_n6`, `Target_AB_Simple_n4`, `Target_AB_Simple_n5`, `Target_AB_Simple_n6`
- Global non-asymptotic bound beating $\frac{3}{2}n + 1$: `Target_AB_Beat_3Half`
- Full conjecture / disproof: `Target_AB_Full`, `Target_AB_Simple_Full`, `Target_AB_Counterexample`, `Target_AB_Simple_Counterexample`

## Verification Protocol
- Pure Lean 4.34.0 stdlib only (no Mathlib), strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `csimp`.
- `Defs.lean` and `Targets.lean` are frozen at the baseline commit.
- Verified with `lake build`, `lake env lean Verify.lean`, and `lake env leanchecker AharoniBerger.Solution`.
