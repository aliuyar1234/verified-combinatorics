# Linear Arboricity Conjecture at Δ = 7 (1981)

## Statement
Every finite simple graph $G$ with maximum degree $\Delta$ can have its edge set partitioned into at most $\lceil (\Delta + 1) / 2 \rceil$ **linear forests** (acyclic graphs of maximum degree $\le 2$, i.e. vertex-disjoint unions of paths).

Proposed by Jin Akiyama, Geoffrey Exoo, and Frank Harary (1981), the conjecture was proved for $\Delta \in \{1, 2, 3, 4\}$ (Akiyama–Exoo–Harary 1981), $\Delta \in \{5, 6, 8\}$ (Enomoto–Péroche 1984), and $\Delta = 10$ (Guldan 1986), as well as for all bipartite graphs and all planar graphs (Wu–Wu 2008).

**$\Delta = 7$ ($\operatorname{la}(G) \le 4$) has been the smallest open maximum degree in the entire world for 45 years.**

Because $\Delta = 8$ gives $\operatorname{la}(G) \le 5$, the open gap at $\Delta = 7$ is literally **one single linear forest** (`4` vs `5`). Moreover, in any 7-regular graph on $n$ vertices (necessarily even), a 4-linear-forest partition exists if and only if the edges can be 4-colored into acyclic graphs whose degree-1 endpoint sets partition $V(G) = V_0 \sqcup V_1 \sqcup V_2 \sqcup V_3$ into four even-sized classes.

## Frozen Targets (`lean/LinearArboricity/Targets.lean`)
- Calibrations: `Target_LAC_Delta3`, `Target_LAC_Delta4`, `Target_LAC_Delta7_Five`, `Target_LAC_Delta7_Bipartite`
- Major open-subclass milestones: `Target_LAC_Delta7_Class1`, `Target_LAC_Delta7_Girth5`, `Target_LAC_Delta7_TriangleFree`, `Target_LAC_Delta7_K4Free`
- Full 45-year-open conjecture / disproof: `Target_LAC_Delta7`, `Target_LAC_7Regular`, `Target_LAC_Delta7_Counterexample`

## Verification Protocol
- Pure Lean 4.34.0 stdlib only (no Mathlib), strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `csimp`.
- `Defs.lean` and `Targets.lean` are frozen at the baseline commit.
- Verified with `lake build`, `lake env lean Verify.lean`, and `lake env leanchecker LinearArboricity.Solution`.
