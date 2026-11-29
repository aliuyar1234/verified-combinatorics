# Erdős–Gyárfás verified results

The two frozen Round 2 targets are proved in Lean 4 for every positive finite graph order. With minimum degree at least three, diameter at most three forces a cycle of length four or eight. Forbidding an induced path on 14 vertices also forces a power-of-two cycle. The exact public declarations are `ErdosGyarfas.Solution.diam3` and `ErdosGyarfas.Solution.p14_free`.

## Round 1. Checkpoint 1

Lean 4.34.0 proves both frozen targets at every positive finite order.

| Declaration in ErdosGyarfas.Solution | Conclusion |
| --- | --- |
| diam2_four_or_eight | Minimum degree at least three and diameter at most two imply a simple 4-cycle or a simple 8-cycle. |
| diam2 | The frozen diameter-two target. |
| claw_free_min_deg4 | The frozen claw-free minimum-degree-four target. |
| claw_free_max_degree | Every claw-free graph without a 4-cycle has maximum degree at most four. |

The diameter proof starts at a vertex with three neighbors. A finite case tree repeatedly chooses another neighbor outside a list of at most two, or joins two vertices by a path of length at most two. Each branch records which named vertex a new witness might equal. Every leaf constructs an injective 4-cycle or 8-cycle. The generated Lean proof has no bound on the order of the graph. Python only discovers and prints the proof. Carr proved the diameter-two result. [Carr, Theorem 1.1](https://arxiv.org/pdf/2508.19302)

For minimum degree four, two distinct vertices have at most one common neighbor in the absence of a 4-cycle. Inside a neighborhood, edges therefore form a matching. Claw-freeness forces an edge among every three neighbors. Starting with one triangle, the proof grows a path of triangles with distinct base and spare vertices. At the free end it chooses a second triangle. If its other two vertices are fresh, the path grows. Otherwise the proof stops at the first triangle it meets and closes the path. The common-neighbor lemma ensures distinct spare vertices at closure. Choosing which spare vertices to visit realizes every length from the number of triangles to twice that number, including a power of two. The formal proof uses no contraction assumption.

### Reproduction

From the repository root, rebuild and audit with the following commands.

```sh
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean ErdosGyarfas/Verify.lean
lake env leanchecker ErdosGyarfas.Solution
```

The build passed. All four public solution theorems reported exactly `[propext, Classical.choice, Quot.sound]`. The frozen specification files retain their baseline contents.

The diameter tree can be reproduced from the repository root.

```sh
python3 experiments/diameter_search.py | diff - lean/ErdosGyarfas/Diameter.lean
```

The independent `leanchecker ErdosGyarfas.Solution` run exited successfully. Regenerating the diameter proof produced a byte-for-byte match.

## Round 1. Checkpoint 2

The cubic reduction uses an incidence representation. Each vertex of the original graph is a port. Three ports form one triangle and therefore one vertex of the contracted graph. Every port has one external mate, and applying the mate operation twice returns to the starting port. Two different ports of the same triangle lead to different triangles. These statements give a simple cubic core in every cubic claw-free graph without a 4-cycle. The module `Cubic` formalizes the incidence data and `ContractedCycle` expresses a simple core cycle by its entry and exit ports.

- `contracted_cycle_interval` proves that each core cycle of length `m` lifts to every length from `2*m` through `3*m`. Each visited triangle contributes either two or three distinct vertices.
- `Projection.project` proves the converse for **every** original cycle of length at least four. Rotate the cycle to begin just after an external edge. Each visit then uses two or three vertices of a triangle. No triangle can appear twice, since two visits would use four distinct vertices in it.
- `cubic_clawfree_iff_contracted_gaps` proves that the original graph is a counterexample exactly when every core cycle of length `m` misses all powers of two in `[2*m, 3*m]`. The assumptions are positive order, cubicity, claw-freeness and absence of a 4-cycle.
- `cubic_successor_cycle` gives an unconditional implication for this class at every exponent `k ≥ 2`. A cycle of length `2^k + 1` forces one of length exactly `2^k`. Its projection has even lower endpoint `2*m`, so that endpoint is already at most `2^k`.
- `claw_free_partial_subdivision` proves the incidence specification for general claw-free minimum-degree-three graphs without a 4-cycle. A vertex of the underlying graph H is a maximal triangle or an edge outside all triangles. Each vertex of G belongs to exactly two such sets and is the edge of H joining them. H is simple, has degrees two or three, and no two degree-two vertices are adjacent. Incidence recovers G's adjacency. Suppressing the degree-two vertices describes the cubic multigraph in the partial-subdivision formulation.

The cubic contraction and forward interval were already in the literature. Proposition 6 and Corollary 7 give the correspondence and lifting, and Theorem 9 gives the 114-vertex lower bound for a cubic claw-free counterexample. These are relevant benchmarks for the probe. [Nowbandegani et al.](https://arxiv.org/pdf/1109.5398)

### Computational probe

Run from the repository root.

```sh
python3 experiments/cubic_clawfree_probe.py --seed 64 --samples 20
```

The configuration-model experiment accepted 20 simple cubic graphs of girth at least five at each even order from 30 through 60. Among 320 accepted samples, 318 had a 6-cycle and the other two had a 7-cycle. The script constructs and checks the actual 16 distinct ports in each inflated cycle.

A second experiment tests all 144 pairs of translation-invariant cyclic orders in the implemented pentagonal construction on 60 vertices. The starting graph is the bipartite graph on two sets of six vertices with the six diagonal edges omitted. Replace each degree-five vertex by a pentagon and join the corresponding ports. Of the 144 configurations, 128 have an 8-cycle. The other 16 avoid core lengths 3, 4, 6, 7 and 8, but have an 11-cycle. All sixteen give explicit 32-cycles after triangle inflation. The 144 configurations can include isomorphic graphs.

The cycle finder explores simple paths and, for any proposed survivor, checks all qualifying lengths up to the core order. The experiment covers the specified samples and construction. An exhaustive claim for all cubic graphs at these orders would require a separate enumeration.

### Why the mixed-degree detour formula needs a hypothesis

In a partial subdivision H, a spare edge at one core vertex can also be the spare edge at another vertex of the same cycle. The unrestricted assertion about every cycle of H is false. On a 14-cycle numbered from 0 through 13, add an edge from each even vertex i to i+5 modulo 14. The result is cubic and has 21 edges. Its line graph is 4-regular, claw-free and has no 4-cycle. With L = 14 and fourteen degree-three vertices on the cycle, the proposed formula would demand a 28-cycle on 21 vertices. Each of the seven matching edges was counted twice. `Lifting.interval` proves the full interval when the listed base and spare vertices are all distinct.

Lean checked the example in `mixed_detour_counterexample`. At Checkpoint 2 the build passed, all nine declarations in `Solution` reported exactly the three standard axioms, and the independent checker exited successfully.

## Round 1. Checkpoint 3

| Hypotheses in addition to positive order and minimum degree at least three | Conclusion |
| --- | --- |
| Diameter at most three | A simple cycle of length 4, 5, 6 or 7 |
| Claw-free, with a cycle of any length from 4 through 8 | A simple 4-cycle or 8-cycle |
| Claw-free and diameter at most three | A simple 4-cycle or 8-cycle |
| Bipartite and diameter at most three | A simple 4-cycle or 8-cycle |

For unrestricted diameter three, assume there is no square. Starting from an edge, minimum degree allows a four-edge path whose consecutive turns avoid triangles. Otherwise two neighbors would complete a square. The endpoints are connected by a path of length at most three. Checking where the two paths can intersect gives a cycle of length 4 through 7.

For a claw-free graph, start with such a cycle. At a cycle vertex, pick a neighbor other than its predecessor and successor. Claw-freeness forces an edge among the three. A chord shortens the cycle or gives a square. A triangle supplies a detour. The finite cases track coincident spare vertices explicitly until a simple 4-cycle or 8-cycle occurs. This argument also applies to any claw-free graph of minimum degree three with a 4-, 5-, 6-, 7- or 8-cycle, regardless of its order or diameter. The local case proofs can be regenerated with the following command.

```sh
python3 experiments/short_cycle_proofs.py | diff - lean/ErdosGyarfas/ShortCycles.lean
```

For the bipartite case, vertices on the same side share a neighbor because all paths between them have even length and the diameter is at most three. In the absence of a square the common neighbor is unique. Choose three neighbors of a starting vertex. Use their other neighbors to construct four vertices on the starting side and four distinct connectors on the opposite side. These eight vertices give the cycle. In the cubic claw-free case the stronger structural statement `diameter_three_core_complete` shows that every two distinct contracted vertices share an edge.

### Targets open at the end of Round 1

This round proves the frozen diameter-two and claw-free minimum-degree-four targets. It leaves the unrestricted cubic claw-free, claw-free minimum-degree-three, diameter-three, induced-path-14-free and full conjecture targets open. In particular, the cubic equivalence leaves a specific existence question. Must every cubic core contain a cycle with a power of two between twice and three times its length? The 60-vertex examples illustrate how a core can avoid the first qualifying lengths. The sample gives no proof for arbitrary cores. For the unrestricted diameter-three problem, the short-cycle theorem still permits lengths 5, 6 and 7.

No claim of priority for a Lean formalization or new published graph-theoretic bound was established in this round.

### Final verification

The final `lake build`, `lake env lean ErdosGyarfas/Verify.lean`, and `lake env leanchecker ErdosGyarfas.Solution` all exited successfully. The audit covers all 14 public declarations in `ErdosGyarfas.Solution`. Each reports only `propext`, `Classical.choice`, and `Quot.sound`. Both frozen files match commit `898bbda`. Both generated proof modules reproduce byte-for-byte.

## Round 2. Diameter at most three

`ErdosGyarfas.Solution.diam3_four_or_eight` states that every nonempty finite simple graph of minimum degree at least three and diameter at most three has a simple 4-cycle or a simple 8-cycle. Its immediate corollary `ErdosGyarfas.Solution.diam3` has the frozen type `Target_Diam3`. Both quantify over every finite order. Carr established the diameter-two case at minimum degree three. Temeller subsequently posted the diameter-three case at minimum degree four. Publication priority for the exact minimum-degree-three, diameter-three statement is a separate question. [Carr](https://arxiv.org/abs/2508.19302) · [Temeller](https://github.com/zey9310/zey9310-math/issues/1)

Suppose there is no square. If there is a triangle, its certificate forces an octagon. Otherwise the short-cycle theorem from Round 1 supplies a cycle of length 5, 6 or 7. Use the first available length in that order. Every leaf either gives an octagon or constructs a shorter cycle already excluded in that case.

| Seed length | Search states visited | Degree or diameter moves in the certificate | Leaves | Witness lengths |
| ---: | ---: | ---: | ---: | --- |
| 3 | 16,690 | 97 | 5,639 | 4, 8 |
| 5 | 328 | 14 | 862 | 3, 4, 8 |
| 6 | 172 | 6 | 223 | 3, 4, 5, 8 |
| 7 | 2 | 2 | 55 | 3, 4, 5, 6, 8 |

The C++ search works with a partial graph of distinct names. The Lean checker proves that choosing a neighbor outside two names covers every possibility. A diameter move covers a direct edge, one midpoint and two midpoints, including previously named and fresh vertices. A repeated endpoint in a length-three walk supplies the direct edge. The checker verifies the coverage of every move, bounds and distinctness of every cycle witness, and all of its edges. The search's color hash only skips candidate moves during discovery. Lean verifies each returned certificate without using the hash.

Reproduce both certificate modules from the repository root.

```sh
mkdir -p lean/.lake/forcing
clang++ -std=c++17 -O3 experiments/diam3_search.cpp -o lean/.lake/forcing/diam
python3 experiments/diam3_certificates.py lean/.lake/forcing/diam | diff - lean/ErdosGyarfas/DiameterCertificates.lean
python3 experiments/diam3_certificates.py lean/.lake/forcing/diam triangle | diff - lean/ErdosGyarfas/TriangleCertificates.lean
git diff --exit-code 898bbda -- lean/ErdosGyarfas/Defs.lean lean/ErdosGyarfas/Targets.lean
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean ErdosGyarfas/Verify.lean
lake env leanchecker ErdosGyarfas.Solution
```

A separate named-graph check found explicit squares or octagons in all eight examples that met the diameter bound, including Petersen, Heawood and Hoffman–Singleton. The budgeted SAT probes at orders 24 through 36 all returned UNKNOWN. The unrestricted theorem comes from the certificates.

```sh
python3 experiments/diam3_probe.py
# This command uses Python with python-sat installed.
python3 experiments/diam3_probe.py --sat 24 36 --rounds 8 --conflicts 500
```

At the diameter checkpoint, the build, the axiom audit of all 18 public solution theorems and the independent check of `ErdosGyarfas.Solution` all exited successfully. Every audited declaration used exactly `propext`, `Classical.choice` and `Quot.sound`. The frozen files matched `898bbda`. Separate independent replays of `ForcingTree`, `DiameterForcing`, `DiameterCertificates` and `TriangleCertificates` also exited successfully.

## Round 2. Induced paths and the first verified rungs

`p8_free` and `p10_free` prove the power-of-two cycle conclusion at every positive finite order, under minimum degree three and the indicated forbidden induced path. The induction starts with one vertex. At rung $k$, either the graph is already free of the induced path on $k-1$ vertices, or that path supplies a named initial configuration. Gao–Shan and Hu–Shen prove the specific 4-or-8 conclusion for 8 and 10 vertices, respectively. Hegde–Sandeep–Shashank prove the power-of-two conclusion for 13 vertices. [Gao–Shan](https://arxiv.org/abs/2109.01277), [Hu–Shen](https://arxiv.org/abs/2308.05675), [Hegde–Sandeep–Shashank](https://arxiv.org/html/2410.22842v2)

| Rung | Nodes in the proof data used for that rung | Reused configurations proved separately |
| ---: | ---: | ---: |
| 8 | 4,242 | 0 |
| 9 | 1,907 | 54 |
| 10 | 3,974 | 96 |

The sparse search splits unknown chords of a prospective induced path. The second C++ search records proved configurations around an induced path and recognizes them again under a new numbering. Lean checks the embedding, including distinct names, positive edges and negative edges. Each application points to an earlier proved configuration.

Two further theorems give girth bounds. `pk_free_short_cycle` proves that a nonempty $P_k$-free graph of minimum degree at least two has a cycle of length at most $k$. Otherwise a simple path of at most $k$ vertices has no chord, and a fresh neighbor extends it until it is a forbidden induced path. `p14_free_short_cycle` strengthens the bound to eight under minimum degree three. For shortest-cycle lengths 9 through 14 the certificates have respectively 1,403, 564, 241, 171, 54 and 26 nodes. Each leaf constructs either a shorter cycle or an induced path on 14 vertices.

Reproduce the certificates from the repository root.

```sh
mkdir -p lean/.lake/forcing
clang++ -std=c++17 -O3 experiments/pk_free_search.cpp -o lean/.lake/forcing/pk
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
python3 experiments/path_certificates.py lean/.lake/forcing/pk 2 8 250000 | diff - lean/ErdosGyarfas/Path8.lean
for k in 9 10; do
  python3 experiments/reproduce_path_rung.py lean/.lake/forcing/patterns "$k" "lean/.lake/forcing/log$k.txt"
  python3 experiments/pattern_certificates.py "$k" "lean/.lake/forcing/log$k.txt" | diff - "lean/ErdosGyarfas/Path$k.lean"
done
python3 experiments/girth_certificates.py lean/.lake/forcing/pk | diff - lean/ErdosGyarfas/GirthCertificates.lean
```

At this checkpoint the build, the axiom audit of all 22 public solution theorems and the independent checker passed. Each theorem reports exactly the three standard axioms.

## Round 2. The published path frontier

`ErdosGyarfas.Solution.p13_free` proves that a nonempty finite simple graph with minimum degree three or greater and no induced path on 13 vertices has a simple cycle of power-of-two length at least four. The proof discharges the intermediate 11- and 12-vertex rungs as well. The published theorem for 13 vertices is due to Hegde, Sandeep and Shashank. [Paper and algorithm](https://arxiv.org/html/2410.22842v2)

| Forbidden induced path | Distinct previously proved configurations used by the root | Rule nodes across the used proofs | Largest stored configuration |
| ---: | ---: | ---: | ---: |
| 11 | 227 | 9,494 | 27 vertices |
| 12 | 698 | 25,622 | 32 vertices |
| 13 | 1,767 | 67,594 | 31 vertices |

The largest stored configuration describes the certificate data. The theorems quantify over every positive finite order. A fresh vertex is available whenever minimum degree forces a neighbor outside the named induced subgraph. Splitting on its possible adjacencies gives a cycle, a forbidden path or an embedding of an earlier obstruction. Lean checks each embedding and every branch. Some reused obstructions constrain only part of the new vertex's neighborhood.

The reproduction driver first discovers reusable configurations, then closes the remaining cases. A bounded warm search can report unresolved masks. Its completed lemmas become inputs to the subsequent search. The final search must produce a root proof. The generator follows its dependencies and emits only the proofs the root uses.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
for k in 11 12 13; do
  python3 experiments/reproduce_path_rung.py lean/.lake/forcing/patterns "$k" "lean/.lake/forcing/repro/log$k.txt"
  python3 experiments/pattern_batches.py "$k" "lean/.lake/forcing/repro/log$k.txt" lean/.lake/forcing/repro
  diff -u "lean/ErdosGyarfas/Path$k.lean" "lean/.lake/forcing/repro/Path$k.lean"
done
diff -rq lean/ErdosGyarfas/Patterns lean/.lake/forcing/repro/Patterns
```

The build and the axiom audit passed for all 23 public solution theorems. Each used exactly the three standard axioms. Independent replays of the solution module and the 13-vertex rung passed. Both frozen specification files matched the baseline.

## Round 2. The frozen induced-path target

`ErdosGyarfas.Solution.p14_free : Target_P14Free` proves the power-of-two cycle conclusion for every nonempty finite simple graph of minimum degree at least three with no induced path on 14 vertices. If an induced path on 13 vertices exists, minimum degree supplies an additional neighbor of an endpoint. Given the absence of an immediate forbidden path or power-of-two cycle, there are 143 possible sets of contacts with the path before applying the learned obstructions. If there is no induced path on 13 vertices, the previous rung applies.

The 14-vertex rung uses 6,219 earlier configurations and 281,106 rule nodes across the proof graph. Including the root and splitting long branches for checking produces 6,232 Lean proof segments. The 281,106 nodes comprise 6,188 degree steps, 134,349 edge splits, 120,224 cycle witnesses, 7,248 forbidden-path witnesses and 13,097 references to proved configurations. The cycle witnesses have length 4, 8 or 16. The largest stored configuration in the extracted proof has 38 vertices.

The row checker stores all adjacencies among the old vertices and a partially known neighborhood for the newest vertex. An embedding must preserve every required edge and nonedge, and all its vertex names must be distinct. A growth step includes the concrete rows for the enlarged graph. The checker proves that these rows equal the result of its own update. The certificate has 24 validation batches, organized into four build chains. The proof batches apply the soundness theorem to those validations and to previously established configurations. All 24 validation files and all 24 proof files regenerated byte-for-byte.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
python3 experiments/reproduce_path_rung.py lean/.lake/forcing/patterns 14 lean/.lake/forcing/repro/log14.txt
python3 experiments/row_batches.py 14 lean/.lake/forcing/repro/log14.txt lean/.lake/forcing/repro
diff -u lean/ErdosGyarfas/Path14.lean lean/.lake/forcing/repro/Path14.lean
for f in lean/.lake/forcing/repro/Rows/K14*.lean; do
  cmp "$f" "lean/ErdosGyarfas/Rows/$(basename "$f")"
done
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean ErdosGyarfas/Verify.lean
lake env leanchecker ErdosGyarfas.Solution
```

At this checkpoint, the 96-job build passed. The audit covered all 24 public solution theorems. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. Independent replays of the solution module and the 14-vertex rung passed. Both specification files matched `898bbda`.

A separate `leanchecker` replay also passed for each of the 48 certificate modules. Run those additional checks from the repository root.

```sh
cd lean
export PATH="$HOME/.elan/bin:$PATH"
for i in $(seq 1 24); do
  lake env leanchecker "ErdosGyarfas.Rows.K14Data$i" || exit 1
  lake env leanchecker "ErdosGyarfas.Rows.K14Proof$i" || exit 1
done
```

## Optional searches for 15 and 16 vertices

The first pass had 224 possible endpoint neighborhoods for each path length after excluding immediate cycle and induced-path witnesses. The compiled search left seven unresolved cases for 15 vertices and 19 for 16 vertices. Reusing the discovered configurations at higher budgets reduced those counts to two and three, respectively. The table records C++ search outcomes. A complete Lean proof would require the remaining branches to close.

| Forbidden path | Unresolved masks | Contacts of the fresh neighbor with the numbered path |
| --- | --- | --- |
| 15 vertices | 3, 9 | {0, 1} or {0, 3} |
| 16 vertices | 3, 9, 129 | {0, 1}, {0, 3} or {0, 7} |

Vertex 0 is the endpoint requesting a new neighbor. Bit $i$ of a mask records adjacency to path vertex $i$. The surviving masks describe local cases where the search stopped. Whether those cases can occur in a counterexample remains open in this project.

To repeat the attempts, run the following commands from the repository root in a shell that continues after an unsuccessful search. For these runs the prover reports the unresolved masks on standard error and exits with status 1. Each file still contains the reusable configurations discovered in that pass.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
for k in 15 16; do
  base="lean/.lake/forcing/repro/attempt$k"
  lean/.lake/forcing/patterns "$k" 0 400000 full > "$base.1"
  lean/.lake/forcing/patterns "$k" 0 1200000 full "$base.1" > "$base.2"
  lean/.lake/forcing/patterns "$k" 0 2400000 full "$base.2" > "$base.3"
done
```

## Round 3. The 15-vertex path

For a longest induced path on 14 vertices, the endpoint has two distinct neighbors outside the path. If both touch the same second vertex of the path, those four vertices form a 4-cycle. The unequal contact masks still require a proof. In the search, extending degree-deficient vertices farthest from the opposite endpoint closed the remaining cases. Every growth step and cycle, path, or embedding witness is checked in Lean.

The certificate for `ErdosGyarfas.Solution.p15_free` has 1,313,889 rule nodes across 23,844 reachable configurations including the root. Splitting long branches produces 23,858 validation segments in 110 batches. The theorem applies at every positive finite order.

To regenerate the discovery log and Lean sources from the repository root, use the following commands. The three warm passes can report unresolved cases. The last pass must produce a closed root.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
python3 experiments/reproduce_path_rung.py lean/.lake/forcing/patterns 15 lean/.lake/forcing/repro/log15.txt
python3 experiments/row_batches.py 15 lean/.lake/forcing/repro/log15.txt lean/.lake/forcing/repro
```

The default build and axiom audit passed for all 25 public solution theorems. The independent checker replayed the solution, the 15-vertex rung and all 220 of its data and proof modules. The frozen specification files matched `898bbda`.

## Round 3. The 16-vertex path

`ErdosGyarfas.Solution.p16_free` proves the conclusion for every nonempty finite graph of minimum degree at least three with no induced path on 16 vertices. Starting with an induced path on 15 vertices, the search requests both outside neighbors of the first endpoint. It ranks subsequent degree steps by the longest induced path to the selected vertex from the opposite endpoint. Among the candidates of greatest length, it prefers a step with fewer unresolved branches.

The checked proof uses 44,183 configurations including the root. The largest stored configuration has 62 named vertices. The 2,522,250 rule nodes comprise 44,147 degree steps, 1,216,960 edge splits, 1,147,356 cycle witnesses, 36,790 forbidden-path witnesses and 76,997 applications of earlier configurations. The 44,208 Lean segments are organized into 126 batches. The checker stores the old adjacency matrix as a natural number and each witness as a sequence of six-bit vertex names. Its soundness theorem checks these encodings against the graph definitions. The graph in the theorem can have arbitrarily many vertices.

The reproduction commands for the 15-vertex result apply with 16 in place of 15. Fresh runs reproduced both complete discovery logs byte-for-byte. Each generated data and proof module has a separate independent kernel replay.

The default build and axiom audit passed for all 26 public solution theorems. The independent checker replayed the solution, the 16-vertex rung and all 252 of its data and proof modules. The frozen specification files matched `898bbda`.

## Round 3. The 17-vertex path

`ErdosGyarfas.Solution.p17_free` proves the power-of-two cycle conclusion for every nonempty finite graph of minimum degree at least three with no induced path on 17 vertices. The final single-neighbor mask was 129. If the counterexample contains an induced path on 16 vertices, both outside neighbors of its first endpoint would therefore have to meet vertex 7 as well. These two common neighbors give a 4-cycle.

The certificate includes the work needed to force that final mask. It uses 93,175 configurations including the root, 5,573,810 rules and at most 62 named vertices in any stored configuration. The rules comprise 93,089 degree steps, 2,693,773 edge splits, 2,556,270 cycle witnesses, 74,126 forbidden-path witnesses and 156,552 applications of earlier configurations. Lean checks 93,207 proof segments in 279 batches. A fresh run of the published driver regenerated the complete discovery log and all 559 Lean source files byte-for-byte.

The checker packs the adjacency matrix of the old names into a natural number. Six bits encode each name in a witness or embedding. A scan checks bounds, distinctness and every edge or nonedge required by the rule. A fresh-neighbor step checks the supplied enlarged matrix. The proofs in `PackedSound.lean` establish the meaning of every successful check for graphs of arbitrary order.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/pk_patterns.cpp -o lean/.lake/forcing/patterns
python3 experiments/reproduce_path_rung.py lean/.lake/forcing/patterns 17 lean/.lake/forcing/repro/log17.txt
python3 experiments/row_batches.py 17 lean/.lake/forcing/repro/log17.txt lean/.lake/forcing/repro
```

## Round 3. Diameter four

The following four theorems use walks of at most four edges to express the diameter hypothesis. The three power-of-two results assume minimum degree at least three.

| Public theorem | Additional hypothesis | Conclusion |
| --- | --- | --- |
| `diam4_short_cycle` | Minimum degree at least two | A simple cycle of length at most nine |
| `diam4_girth_ge_7` | No cycles shorter than seven | A power-of-two cycle |
| `bipartite_diam4` | A bipartition | A power-of-two cycle |
| `claw_free_diam4` | No induced claw | A power-of-two cycle |

For the short-cycle bound, suppose all cycles have length at least ten. The minimum-degree-two path lemma then gives an induced six-vertex path. A walk of at most four edges returns from one end to the other. Each step can undo one path edge, extend the path to a fresh vertex, or form a cycle of length at most nine. Undoing at most four edges cannot erase the original five. `Diameter4.shortCycleWithoutFourEight` proves that if 4- and 8-cycles are absent, one of the lengths 3, 5, 6, 7 or 9 occurs.

With girth at least seven, the short cycle has length seven, eight or nine. A 7-cycle or 9-cycle starts a degree-and-diameter certificate giving a shorter cycle or a power-of-two cycle. The proof handles the 7-cycle first and the 9-cycle after excluding lengths seven and eight. For bipartite graphs a separate 6-cycle certificate gives an odd cycle or a power-of-two cycle. A two-coloring excludes the odd outcome.

For claw-free graphs, the previously checked path theorem settles the case without an induced 12-vertex path. Starting with such a path, 25 diameter steps force a cycle of length four through eight or a power-of-two cycle. The earlier claw-free short-cycle theorem settles every length in that interval.

The diameter checker names each vertex on a walk as an existing vertex or a fresh one. Every possible step is covered, including walks that revisit a vertex. Lean checks the lengths, distinct vertices and edges of each simple cycle witness.

```sh
mkdir -p lean/.lake/forcing/repro
clang++ -std=c++17 -O3 experiments/diam4_search.cpp -o lean/.lake/forcing/repro/diam4_search
lean/.lake/forcing/repro/diam4_search 12 12 500 10 claw | diff - experiments/diam4_path_policy.txt
python3 experiments/diam4_certificates.py | diff - lean/ErdosGyarfas/Diameter4Certificates.lean
```

The unrestricted diameter-four problem remains open in this repository. Searches starting with a 3-, 5- or 6-cycle exhausted a 10,000-state budget at depth ten. Exhausting a search budget gives no counterexample.

To repeat the build, public axiom audit, and independent replays for the three new path rungs:

```sh
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean ErdosGyarfas/Verify.lean
for module in Solution PackedForcing PackedSound; do
  lake env leanchecker "ErdosGyarfas.$module" || exit 1
done
for k in 15 16 17; do
  lake env leanchecker "ErdosGyarfas.Path$k" || exit 1
  for f in ErdosGyarfas/Rows/K"$k"*.lean; do
    module=$(basename "$f" .lean)
    lake env leanchecker "ErdosGyarfas.Rows.$module" || exit 1
  done
done
for module in Diameter4 Diameter4Forcing Diameter4Certificates Diameter4Results; do
  lake env leanchecker "ErdosGyarfas.$module" || exit 1
done
```

The final default build passed. All 31 public theorems reported exactly `propext`, `Classical.choice` and `Quot.sound`. Independent replay passed for the solution, the 17-vertex rung, its 558 data and proof modules, both packed checker modules and the diameter-four modules. The two frozen specification files matched `898bbda`.
