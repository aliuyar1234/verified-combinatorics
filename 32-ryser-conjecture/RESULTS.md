# The intersecting six-part case of Ryser's conjecture

## Status of the frozen targets

Lean 4.34.0 proves both frozen six-part targets. In every finite intersecting six-partite, six-uniform hypergraph, at most five vertices meet every edge. In every six-coloring of the edges of a finite complete graph, at most five monochromatic connected components cover all vertices. [Ryser theorem](lean/RyserConjecture/Terminal4/Theorem.lean) · [Gyárfás theorem](lean/RyserConjecture/Solution.lean)

All 844 starting patterns left open in round one are excluded. Lean verifies the classification of all 5,919 possible starting patterns and a forcing proof for each representative. The proof allows arbitrary vertex labels and any finite number of edges. [Exact classification](lean/RyserConjecture/SeedClassification.lean) · [Independent computational certificate](search/six_cover_certificate.gz)

The frozen `Target_Ryser_General` is false. Its quantifier starts at one. Take one part, one vertex and the single edge containing that vertex. The matching and cover numbers are both one, while the asserted upper bound is zero. `not_target_Ryser_General` proves the exact negation in Lean. This counterexample concerns the rank-one boundary of the specification. The classical problem starts with the bipartite case at rank two. See [Haxell and Scott, introduction](https://people.maths.ox.ac.uk/~scott/Papers/ryser.pdf).

There are also published Lean counterexamples to the classical bound at large ranks. One construction gives an intersecting hypergraph with covering number $q+1$ at rank $q+1$ for every sufficiently large prime $q$. Its threshold is existential. The fixed rank examined here is six. [OpenAI's formalization and exact statements](https://github.com/openai/math/blob/main/lean/docs/162.md)

The baseline is `4ec15a1`. The frozen definitions and targets are unchanged.

## Final verification

With the pinned Lean 4.34.0 toolchain, `lake build`, `lake env lean RyserConjecture/Verify.lean`, and `lake env leanchecker RyserConjecture.Solution` all exited successfully. The audit covers all 170 exported theorems. Both named targets and the exact classification with arbitrary vertex labels use precisely `propext`, `Classical.choice` and `Quot.sound`. The module defining the Ryser theorem and the module containing the exact classification also passed separate `leanchecker` runs. The source scan found zero prohibited proof mechanisms.

The unrestricted forcing replay took 113 minutes of wall time on the shared machine, including one restart to limit compiler threads. The final library build with those checked files available took 116 seconds, the axiom audit 42 seconds and the requested `leanchecker` run 47 seconds. The full library build reused previously verified calibration modules.

## Why checking 5,919 cases covers every size

1. Suppose there were a six-part counterexample. In any two parts, the projection lemma gives six edges that use six different vertices in each part. Write those edges as six rows. In the other four parts, only the pattern of equal entries matters. Renaming rows, parts and vertices leaves exactly 5,919 possible starting patterns.
2. At each stage, choose five vertices that meet every row seen so far. A counterexample must contain a further edge that avoids all five. That edge must still meet every old row. A label never used in a part can be renamed to one standard fresh label, so there are finitely many different replies to check.
3. The certificate accounts for every reply and the same argument continues from each one. Every branch ends with a choice of five vertices that no possible further edge can avoid. The assumed counterexample therefore has no possible starting pattern. The argument allows any finite number of edges.

For the six-color statement, represent a vertex of the complete graph by the six monochromatic components containing it, one per color. Any two such rows share the component of the color of their joining edge. Five vertices covering this hypergraph select five components covering the original graph.

## Proofs and reductions

- `ryser_iff_gyarfas` proves the equivalence for every positive number of parts. Each graph vertex becomes a hyperedge listing its monochromatic components. In the reverse direction, color each pair of hyperedges by one part where they intersect. Every path of a single color then preserves its endpoint's selected vertex in that part.
- `privateWitness` shows that each vertex in an edge has a witness meeting that edge only there. Two witnesses for different vertices must meet outside the base edge. `secondDifference` rules out two unequal edge rows differing in just one part. The frozen representation permits duplicate edge indices with identical rows.
- `crossedWitness` forces both opposite orientations when a pair differs in two parts, by applying the lemma once for each part. A four-vertex intersection alone does not settle the six-part case.
- `projectedMatching_of_noCover` proves the two-part projection reduction for all ranks and cover budgets. If no set of (t) vertices covers the hypergraph, any chosen two parts have (t+1) rows with all entries distinct in each part. The proof reroutes a projected matching until it can add a row. In the six-part case this forces a six-row starting configuration.
- `ryser_r4_nu1` re-establishes the rank-four calibration by a 22-node forcing tree. The certificate consists of ordinary Lean proof terms. `ryser_r5_nu1` uses the same forcing principle and a bit-mask checker.
- `bounded_six_iff` reduces the unrestricted rank-six theorem to hypergraphs with at most 9,331 rows. If a five-vertex cover fails, take a row and branch on the six possible vertices a cover could use to hit it. After five levels this produces a subfamily witnessing the failure, with at most (1+6+36+216+1296+7776) rows. `bounded_matching_iff` gives the same branching reduction for arbitrary matching bounds. The computation here did not exhaust this size range.
- `disjointProjection` applies each smaller-rank theorem after removing every edge hit by a chosen set. In a six-part counterexample, avoiding any one vertex must still leave a disjoint pair after projection onto any five selected parts. Avoiding two vertices gives the corresponding condition for any four selected parts. These are theorems about every finite hypergraph, independently of the search budgets.
- `six_linear_cover` gives a five-vertex cover when different rows share at most one vertex. Its certificate starts from the forced six-row projected matching, considers every one of the 3,364 first-occurrence-labelled six-row patterns and checks the closing queries. The mathematical result for linear rank six was already known. See [Francetić, Herke, McKay and Wanless](https://arxiv.org/abs/1508.00951).
- `six_cover_of_seed` gives a five-vertex cover for every intersecting six-partite hypergraph containing any board in `eliminatedCap4`, with arbitrary additional edges and no restriction on their number. The other eliminated-board lists have explicit smaller overlap assumptions in `Model`.

The projected matching approach also appears in §3 of [DeBiasio, Kamel, McCourt and Sheats](https://arxiv.org/pdf/2009.07239). Their signature groups record sizes of components. The search here keeps the full partition of the six named rows in each part. Counts from the two classifications have different meanings.

For comparison with the formal branching bound, the classical Bollobás set-pairs inequality gives a sharper paper bound of 462 rows. In an inclusion-minimal counterexample, deleting row (e_i) leaves a cover (S_i) of at most five vertices. This cover misses (e_i) and meets every other row. Applying the inequality to the pairs ((e_i,S_i)) gives at most (11 choose 5 = 462) of them. The kernel-checked cutoff delivered here is 9,331. See [the set-pairs theorem in Haxell and Scott, Theorem 4.1](https://people.maths.ox.ac.uk/~scott/Papers/ryser.pdf).

## What the Lean checker verifies

At a node, a query of at most (r-1) vertices forces an edge avoiding the query. Each coordinate of the new edge can take a previously seen label or one fresh label. An injective relabeling swaps a fresh value into range while preserving every old row, all intersections and the absence of a cover. This handles arbitrary natural-number labels in the frozen definition.

The checker uses one bit per possible next row. It computes the rows allowed by the query and the intersections with old rows. It verifies that the listed child boards include every allowed row and recursively checks every child. Each `known` node refers to an independently proved identical board. Neither the query heuristic nor the external search program participates in the soundness proof.

The stratified Python calibration at rank five closed the three possible maximum overlaps in 126, 1,127 and 1,580 nodes, respectively. The Lean certificate starts from the empty board with only the general bound of three on overlaps of unequal rows. This avoids assuming that a maximal pair has already been placed in canonical order. Its 39,117 nodes are split into 496 independently checked segments.

## Round-one six-part frontier

Fix the last two parts and extract six rows using the projection lemma. These two columns are all distinct. In each of the first four columns, the equal entries define a set partition of the six rows. Every pair must belong to a common block in at least one of those four partitions. The enumeration identifies patterns under permutations of rows and permutations of the four columns. Labels within each part carry no information beyond equality.

| Maximum overlap allowed between unequal rows | Projected seed orbits | After the four-column cover test | After the six-column cover test | After two forcing steps | Unresolved after round one |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 2 | 1 | 0 | 0 |
| 2 | 418 | 98 | 98 | 91 | 75 |
| 3 | 3,699 | 629 | 629 | 563 | 519 |
| 4 | 5,919 | 983 | 983 | 891 | 844 |

Round one used C++ to enumerate the seed orbits at caps two through four. Lean checked the individual two-step and additional forcing certificates. The linear theorem had a separate end-to-end Lean proof, including the selection and classification of its six projected rows.

The rows in the table use nested upper bounds. Their counts must not be added. The cap of four includes every possible six-part counterexample by `secondDifference`.

The four-column test uses the fact that an additional edge can meet at most two of the six rows in the last two parts. The six-column test enumerates full edge patterns. The exchange test replaces each seed row in turn with the new edge and rejects a replacement if it produces a forbidden projected seed. This exchange alone caused no further eliminations at its fixed point. The two-step test then checks whether a five-vertex query can force every surviving witness into a board admitting an immediate five-vertex cover. At cap four it closes 92 more seed orbits.

[frontier.json](search/frontier.json) lists **all** remaining labelled representatives after the two-step test, grouped by overlap cap. Each entry has six rows in a fixed order, with the two all-distinct parts last. These are partial boards compatible with the checks to that depth. Any one of them would still need a full intersecting extension with no five-vertex cover to constitute a counterexample.

For example, cap-four seed 0 survived the two-step test with rows `000000`, `111011`, `222022`, `322033`, `433044`, `433055`. Testing at greater depth can eliminate boards on this list. The two-step counts and artifact refer to the stated depth only.

Further forcing from the two-step frontier used up to 80 nodes per board, with an additional 48-node query strategy on the first 32 unrestricted boards and targeted searches on individual boards. The resulting Lean certificates close **47 more unrestricted boards**, leaving **844**. With the overlap bound of two, 75 boards remain. With the overlap bound of three, 519 remain. [remaining.json](search/remaining.json) indexes these boards by their IDs in [frontier.json](search/frontier.json). The 844 surviving boards are necessary starting configurations. No one of them establishes existence of a counterexample.

For cap-four seed 0, the three-step certificate has just 11 nodes. Its first query consists of the four labels in the second part and label zero in the fourth part. Two witness rows survive, and each then branches four ways. All eight leaves close. `six_cover_of_further_seed` verifies this and the other additional cap-four eliminations with no global linearity assumption.

A specific obstruction persists even when every pair is allowed to share at most two vertices. Cap-two seed 0 consists of `002100`, `112111`, `220122`, `322033`, `421144`, `422255`. The exact three-step lookahead still reported open after 53,046 recursive calls. In this search model every query uses vertices already observed. For each such initial query there is a response that survives two more steps. To reproduce this diagnostic, run `lean/.lake/lookahead 6 2 3 0 1 < lean/.lake/projection-cap-2.txt`. The first remaining board at unrestricted cap four is ID 2, with rows `001100`, `111111`, `220122`, `321033`, `422144`, `422155`.

## Counterexample hunt

The bounded SAT model uses an equivalence relation on the row indices for each part. Every group of (ν+1) rows must contain an intersecting pair. Each part must have at least (t+1) different labels if no (t)-cover exists. The model places a projected matching in two parts using the proved projection lemma. A candidate model is checked by exact set cover. Each discovered cover adds a constraint requiring a row outside those particular components.

For an extra degree bound, remove the rows through one vertex and repeatedly pair intersecting remaining rows. At most (ν) unpaired rows remain. Thus a block of (d) rows gives a cover of size at most (1+⌊(m-d+ν)/2⌋). The script rejects a vertex degree violating this necessary condition.

With 4,096 model iterations and a conflict budget of 15,000 per SAT call, the runs were:

| Parts | Matching bound | Rows | Solver outcome | Cover cuts |
|---:|---:|---:|---|---:|
| 6 | 1 | 12 | Conflict limit | 0 |
| 6 | 1 | 13 | Conflict limit | 0 |
| 6 | 1 | 16 | Conflict limit | 191 |
| 7 | 1 | 15 | Conflict limit | 0 |
| 7 | 1 | 18 | Conflict limit | 8 |
| 4 | 3 | 17 | UNSAT | 0 |
| 4 | 3 | 20 | Conflict limit | 0 |

`four_three_small` independently proves the 17-row exclusion in Lean for **all** hypergraphs with at most 17 rows. Pair intersecting rows, paying one cover vertex per pair, until the remaining rows are disjoint. There are at most three such rows. This handles up to 16 rows. With 17 rows, a vertex on three rows leaves 14 to cover and gives the same nine-vertex bound. If every vertex lies on at most two rows, one row meets at most five rows including itself. Three disjoint rows can then block at most 15, so a fourth disjoint row can be selected, contradicting the matching bound.

Adding the private-witness constraints to the SAT model gave UNSAT at six parts and 12 rows. This particular solver exclusion has no Lean certificate here. Runs at six parts with 13, 16, 20 and 26 rows, and seven parts with 18 and 26 rows, reached their conflict limit. Conflict limits imply no exclusion. The colored complete graph formulation is covered by the proved equivalence. No independent random-coloring search was used.

## Round-one verification

Lean 4.34.0 built the complete library. All 40 exported theorem audits passed. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The requested `leanchecker RyserConjecture.Solution` run also exited successfully. A source scan found no proof placeholders or prohibited proof mechanisms in the added modules. The rank-five and linear rank-six certificate builds each took about 67 minutes of wall time on the shared machine during this run.

## Reproduction

Run the Lean checks from `lean/` with the pinned Lean 4.34.0 toolchain.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean RyserConjecture/Verify.lean
lake env leanchecker RyserConjecture.Solution
```

From the repository root, the following commands reproduce the rank-six two-step counts and their board list. The compiled programs and intermediate output stay under the ignored Lake build directory.

```sh
mkdir -p lean/.lake
c++ -std=c++17 -O3 search/projection.cpp -o lean/.lake/projection
c++ -std=c++17 -O3 search/lookahead.cpp -o lean/.lake/lookahead
for k in 1 2 3 4; do
  lean/.lake/projection 6 "$k" > "lean/.lake/projection-cap-$k.txt"
  lean/.lake/lookahead 6 "$k" 2 0 1000 < "lean/.lake/projection-cap-$k.txt" > "lean/.lake/query2-$k.txt"
done
python3 -B search/frontier.py lean/.lake search/frontier.json
python3 -B search/certify_seeds.py lean/.lake lean/RyserConjecture/SixSeeds.lean
```

To reproduce the additional searches, run `python3 -B search/reproduce_extra.py lean/.lake` after the two-step commands. It rebuilds the native search tools, reconstructs the successful proof trees and writes the corresponding Lean files and final ID list. The SAT variant enabling the private-witness constraints uses `--private-pairs`.

The calibration generators are `search/calibrate.py` and `search/mask_certificates.py lean/RyserConjecture/FiveReplay.lean`. The linear six-part generator is `search/linear_certificate.py lean/RyserConjecture/LinearReplay.lean`. To reproduce the SAT runs, use a Python interpreter with PySAT and run `search/counterexample.py R NU M 4096 15000` with the table parameters.

## Round two

The unrestricted certificate contains 5,919 roots and 1,570,062 forcing queries. A separate C++ checker replayed every query and established coverage of all 2,022,120 sorted quadruples of six-row column partitions whose pairwise equalities cover every pair of rows. Lean independently checks the orbit classification, the shared forcing proofs and the connection of every root to its catalog entry.

The search tries every five-vertex query on the current board that hits all old rows, using bit sets to count the distinct possible new rows. A query of fewer vertices can also be selected when it attains the same score. The 844 previously open unrestricted roots account for 1,561,595 queries. Separate searches closed all 75 previously open cap-two roots (27,829 queries) and all 519 cap-three roots (578,896 queries). The certificate for cap four alone suffices for both smaller caps. Cap-two seed 0 closes in 27 queries of maximum depth six. Its first query selects labels 0, 1 and 2 in the second part, label 2 in the third part and label 1 in the fourth part. Exactly two new rows avoid that query.

Of the 5,919 starting patterns, 4,936 close on the first query. The longest branch in the remaining trees contains 11 queries, of which the final query has no possible response. The largest tree belongs to unrestricted catalog entry 5,464 (zero-based). Its rows are `020100`, `110211`, `121022`, `200033`, `211144` and `222255`. It uses 50,431 queries and has depth nine. These figures count the certificate before sharing equivalent subtrees.

An independent cascade experiment starts with the 5,075 round-one closures. At each new row it checks every six-row subset containing that row and every pair of parts in which those six rows have distinct entries. For several qualifying pairs, deleting any two all-distinct columns gives the same sorted pattern. Each newly closed root becomes available immediately. The tool repeats the sweep to a fixed point before doubling its query budget. All 844 roots closed with 1,344,183 forcing queries and 121,414 references to earlier roots. Five roots closed on a repeat pass at the same budget. The Lean forest below checks a smaller certificate obtained by sharing entire subtrees.

Each certificate record starts with six rows, followed by five ASCII symbols per node in preorder. Each symbol indexes a vertex in the concatenated per-part ranges of old labels. Padding repeats the last vertex. A missing witness may use any old label or one fresh label per part. The checker itself enumerates all these rows in lexicographic order, requires each to meet every old row in one through four parts, and recursively consumes a proof for each. It separately checks that the query hits all old rows, including potential duplicates. In a no-cover model with the seed present, the existing Lean theorem `Replay.step` justifies this forcing rule.

The coverage check expands each root under all row permutations and sorts its four equality masks. It independently generates all possible column equality masks by assigning each of six positions a label in the range zero through five. It exhausts four-element multisets of masks and checks every multiset whose union covers all 15 pairs. Orbit numbering and SAT results play no role in this replay.

Run from the repository root:

```sh
gzip -dc search/six_cover_certificate.gz > lean/.lake/unrestricted.txt
c++ -std=c++17 -O3 search/check_complete.cpp -o lean/.lake/check-complete
lean/.lake/check-complete lean/.lake/unrestricted.txt
```

To regenerate directly from the projected seed enumeration, run `python3 -B search/complete_certificate.py lean/.lake/round-two lean/.lake/regenerated.gz --jobs 8`.


### Kernel-certified overlap-two theorem

The theorem `RyserConjecture.six_overlap_two_cover` proves that every finite intersecting six-partite hypergraph whose unequal edge rows share at most two coordinates has a transversal of size at most five. Duplicate row indices are allowed.

The theorem `Replay.projectedSeedClassification` shows that every six-part counterexample model contains a relabelled copy of at least one of the 5,919 representatives. The kernel checks a diagram with 825 partial states and 46,502 transitions. At each state, `partialSeed_next` reveals a row of an existing six-row projected matching. The transition supplies explicit row and part maps. Lean checks these maps and the partition equalities before transporting the partial matching to the next state. This coverage proof allows any overlap cap. The independent C++ construction also checks that its representative orbits are distinct.

At cap two, 418 representatives meet the overlap bound on their initial rows. Lean checks a forcing tree for each of these and rejects the others from the overlap of two rows already present. The 75 hard roots comprise 27,829 forcing nodes. The default build, the complete axiom audit, and `leanchecker RyserConjecture.Solution` passed at the cap-two milestone.

### Unrestricted replay format

The independent checker can also emit the expanded forcing trees in postorder. A second generator constructs a local proof that each query lists every possible response. Each part has a 16-bit domain of old labels and one possible fresh label, for a total of six domains in one integer. Every candidate row must meet each old row. It must also differ from each old row outside any one chosen part, because the query hits the old row, the candidate avoids the query, and `secondDifference` applies. A missing candidate would differ from every listed child. These requirements give a list of clauses. A clause names vertices of which a missing candidate must use at least one.

For each local proof instruction the checker selects a clause, splits on the first part in which the candidate hits it, and restricts the surviving domains. An empty set of branches eliminates the candidate. Lean proves this procedure sound for arbitrary label values using the same one-fresh-label reduction as `Replay.step`. The search-generated local proof programs contain 59,202,098 instructions before subtree sharing.

A quotient of each forcing tree retains 381,255 forcing nodes and 8,747 references across the unrestricted corpus. The generator uses hashes to propose an ordering. Its key records the actual column equality patterns. Each reference comes with a row map, a part permutation and both directions of a label map. Lean checks the maps on the two concrete boards and uses `model_of_seed_pattern` to transport the exclusion. Each shared theorem refers only to earlier theorems.

The 87 forcing files form eight independent chains. Lake can build these chains in parallel. The library sets one Lean worker per file and turns off asynchronous declaration elaboration. During verification, a file containing 4,206 private theorems had opened more than 3,500 threads with the default settings. With the package settings, each of the eight Lean compiler processes used four operating-system threads.

A second mode maintains one exact table of boards across all 5,919 roots. It considers row permutations within tied refinement classes, skips transpositions that preserve each column partition, and sorts columns after normalizing labels. This yields 367,754 forcing nodes and 13,274 references. A separate checker matched every retained query to the expanded tree and checked both directions of every reference map. The per-root version used by Lean preserves parallel verification across roots.

The following commands reconstruct the generated unrestricted Lean sources from the shipped certificate in an ignored work directory. Compare the outputs with the corresponding source directories under `lean/RyserConjecture`. The default Lean build reads the checked-in modules directly.

```sh
mkdir -p lean/.lake/reproduction
work=lean/.lake/reproduction
gzip -dc search/six_cover_certificate.gz > "$work/roots.txt"
c++ -std=c++17 -O3 search/check_complete.cpp -o "$work/check"
c++ -std=c++17 -O3 search/orbit_dag.cpp -o "$work/orbits"
c++ -std=c++17 -O3 search/domain_proof.cpp -o "$work/domains"
c++ -std=c++17 -O3 search/quotient_tree.cpp -o "$work/quotient"
"$work/check" "$work/roots.txt" "$work/postorder.txt"
"$work/orbits" "$work/roots.txt" "$work/orbits.txt"
"$work/domains" "$work/postorder.txt" "$work/domains.txt"
"$work/quotient" "$work/domains.txt" "$work/quotient.txt"
python3 -B search/check_quotient.py "$work/domains.txt" "$work/quotient.txt"
python3 -B search/certify_orbits.py "$work/orbits.txt" "$work/roots.txt" "$work/Orbit"
python3 -B search/pack_quotient.py "$work/quotient.txt" "$work/QuotientRoots"
python3 -B search/distinguish_orbits.py "$work/roots.txt" "$work/OrbitDistinct"
python3 -B search/finish_six.py "$work/generated" 4
diff -qr "$work/Orbit" lean/RyserConjecture/Orbit
diff -qr "$work/QuotientRoots" lean/RyserConjecture/QuotientRoots
diff -qr "$work/OrbitDistinct" lean/RyserConjecture/OrbitDistinct
diff -qr "$work/generated/Terminal4" lean/RyserConjecture/Terminal4
```

To repeat the all-pairs cascade on these forcing trees, run `python3 -B search/round_two.py "$work" --cascade "$work/postorder.txt"`.

To reproduce the global transposition table, run `"$work/quotient" "$work/domains.txt" "$work/global.txt" --global` and `python3 -B search/check_quotient.py "$work/domains.txt" "$work/global.txt" --global`.


### Projection-pair cross-check

The two- and three-part calibrations imply the corresponding pair-forcing rules after deleting four or three vertices. The rank-two proof uses the projected matching theorem. The rank-three proof is a four-node kernel-checked tree. Together with the earlier rank-four and rank-five proofs, this covers all four requested projection sizes.

The C++ pair probe allows two fresh labels in each part and includes old rows as possible witnesses. It fixes the most frequent old vertices as the deletion set, tries every selection of the projected parts, and counts distinct child boards up to relabelling fresh vertices with the old labels fixed. For cap-two seed 0, the minimum raw counts at projection ranks five, four, three and two were 3,465, 1,492, 80 and 56. For the unrestricted root with the largest single-edge forcing tree they were 15,818, 11,216, 6,513 and 2,631. None of the eight minimizing queries was witnessed by two rows already on the board. These counts are measured before pruning. The completed computational certificate uses single-edge queries.

The same probe also removes children that contain a previously excluded seed on any part pair, or for which five vertices cover every possible extension. It tests every five-vertex single-edge query hitting the old rows and every projection subset for each fixed deletion set. The entries give the minimum number of remaining child boards in that class.

| Starting board | Single edge | Pair on five projected parts | Pair on four | Pair on three | Pair on two |
|---|---:|---:|---:|---:|---:|
| Cap-two seed 0 | 2 | 528 | 356 | 20 | 24 |
| Unrestricted catalog entry 5,464 | 26 | 14,270 | 10,721 | 6,027 | 2,428 |

Run `python3 -B search/round_two.py "$work" --pair-probe "$work/roots.txt"` to reproduce both rows. These minima for pair moves depend on the chosen deletion sets.

A fresh enumeration and search reproduced the shipped unrestricted certificate byte for byte after decompression. Its SHA-256 is `c2b3dc89700ae571d09c23786f72472d6456f7a129ced2e95f3d9fa85279063b`.

The theorem `Replay.six_seed_orbit_classification` takes an arbitrary admissible six-row pattern as input and proves that exactly one listed representative is equivalent to it. Admissibility requires that the last two columns are all distinct with their labels normalized, and that every pair of rows agrees somewhere. The corollary `Replay.six_projected_matching_classification` accepts six actual edges with arbitrary natural-number labels and two injective columns. It proves that the same unique representative applies after renaming vertices. The map records the exact row and part permutations. `Replay.catalogMember` verifies admissibility of all 5,919 representatives. The build, axiom audit, and kernel replay passed at the exact-classification milestone.

The invariant first records the sizes of the blocks containing each row and then refines row labels using those blocks. It takes the same value on equivalent patterns. For the ambiguous values the computation repeats with each of the six rows marked in turn and sums the results. The inverse lookup is tested on every representative, so distinctness uses exact integer equality.

For the independent cap-two replay, `search/round_two.py "$work/trees" --jobs 4` generates the forcing trees. Use `search/replay_cap_two.py "$work/trees" "$work/CapTwo"` to regenerate the 75 hard exclusions. Then run `search/cap_two_roots.py "$work/roots.txt" "$work/trees/min-tree" "$work/CapTwoRoots.lean" "$work/slots.json"` and `search/finish_six.py "$work/generated" "$work/slots.json" 2` with Python 3 to reconstruct the cap-two lookup and final check.
