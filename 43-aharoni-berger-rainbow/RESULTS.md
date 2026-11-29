# Rainbow matchings in bipartite multigraphs

## Results at a glance

| Statement | Result |
|---|---|
| Two through five colors of size one greater than the color count | Full rainbow in every bipartite multigraph |
| Three simple colors of size three | Full rainbow |
| Six colors of size seven | Full rainbow on arbitrary vertex sets, with parallel edges allowed. Both frozen targets are kernel-checked |
| Drisko's theorem for every order | Proved, with a sharpness example for every order at least two |
| Strict slope below 3/2 for every order | `ab_beat_3half` with witnesses 7, 5, and 45,000,000 |
| Arbitrarily close to slope one | For every integer `q ≥ 1`, size `n+⌊n/q⌋` suffices at every `n` above an explicit threshold |
| Size exactly one greater for all orders | Open in this work for both general and simple graphs |

The frozen targets discharged are `Target_AB_n2`, `Target_AB_n3`, `Target_AB_n4`, `Target_AB_n5`, `Target_AB_n6`, `Target_AB_Simple_n4`, `Target_AB_Simple_n5`, `Target_AB_Simple_n6`, `Target_Drisko_Bipartite`, and `Target_AB_Beat_3Half`.

The asymptotic conclusion and Drisko's theorem have published proofs. This repository provides independent machine-checked derivations. Earlier proofs for the exact small orders may exist; the literature check below records what we located.

For reference, these are the smallest uniform sizes that force a rainbow. The general multigraph lower bound comes from the doubled-cycle construction below.

| Number of colors | Multigraph threshold | Simple threshold | Verification of the upper threshold here |
|---:|---:|---:|---|
| 2 | 3 | 3 | Lean kernel |
| 3 | 4 | 3 | Lean kernel |
| 4 | 5 | 5 | Lean kernel |
| 5 | 6 | 6 | Lean kernel |
| 6 | 7 | 7 | Lean kernel |

### Exact obstructions and small orders

For two colors of size two, the only failure is an alternating four-cycle. A parallel pair alone allows a rainbow. One can choose its edge from one color and the other edge from the second color. For three colors of size three there is also exactly one obstruction up to color order, vertex labels and unused vertices. Take two copies of one perfect matching of a six-cycle and one copy of its other perfect matching. The Lean statements `obstruction_two` and `obstruction_three` prove both directions. The independent partition enumerator tested 49 ordered pairs of endpoint partitions for two colors and 8,826,841 for three. In the latter case 216 labeled partition pairs fail, all in the same orbit.

For four colors of size five, first suppose a pair of colors shares an edge. Choose it for one color. The other copy's color retains four edges, and the other two colors each retain at least three. Three matchings of sizes 3,3,4 always admit a rainbow. If no pair shares an edge, choose any edge. Each remaining color retains at least three edges, and simplicity excludes the sole three-color obstruction. This proves `ab_n4` and `ab_simple_n4`. The accompanying module also checks `ab_n2`, `ab_n3`, and `ab_simple_three_by_three`.

The simple lower-bound witnesses are kernel-checked for every order from two through six. For order five, a simple 5×6 example uses right-endpoint rows `41230, 32054, 10345, 24513, 05421` in left-vertex order 0 through 4. Every possible choice of five disjoint edges misses a color. For even orders two, four and six, cyclic Latin squares supply the witnesses. For three colors of size two, all edges fit on two left vertices. See `simple_two_lower` through `simple_six_lower`.

### Five simple colors

`ab_simple_four_four_four_five` proves that three simple four-edge matchings together with one simple five-edge matching have a rainbow. Consequently, a hypothetical simple five-color counterexample of size six per color would need six common vertices on each shore. Fixing an edge that misses another color on either shore would leave at least five edges of that color and at least four in each of the other three. On the common board, remove one edge and both its endpoints. Four rows remain, each missing a different left and right vertex on the 5×5 board. Relabel those holes. A row on the remaining four vertices has only 24 possible permutations. `LatinSix.four_holes` checks all 331,776 choices using bit masks, and `LatinSix.simple_board` lifts the result to the original board. This gives `ab_simple_n5`.

### Five colors with parallel edges

Suppose five matchings of size six have no rainbow. If two colors share an edge, reserve it for one of them. The four remaining colors contain submatchings of sizes 4,4,4,5. In every rainbow-free family of those sizes, all three short colors must share an edge. Reserve that shared edge in the original family instead. Now **two** other colors lose only one slot each. The remaining sizes are at least 4,4,5,5, which force a rainbow.

The mixed-size facts come from a small structural calculation. The three short colors in a bad 4,4,4,5 instance have the same left support. To prove this, suppose one of those supports contains a vertex missing from another. Pad to four rows of length five while distinguishing the missing vertex and an auxiliary vertex. Compressing the left shore gives 48 possible labeled shapes and 442 legal ordered choices of distinguished vertices. Maps into ten final boards preserve all four within-color injections. For each board, a checked propositional certificate gives a rainbow for arbitrary right endpoints. With identical short left supports, a separate incidence proof forces the common edge. Finally, in a hypothetical bad 4,4,5,5 instance, every four-edge truncation of one five-edge color would have to have the same left support as a fixed short color. Five distinct left endpoints cannot all fit into that four-vertex support. See `obstruction_4445`, `rainbow_4455`, and `ab_n5`.

### Six colors of size seven

Every six matchings of seven edges have six pairwise disjoint representatives, one from each matching. The theorem `ab_n6` allows arbitrary vertex sets and parallel edges of different colors. The separate proof of `ab_simple_n6` also establishes `rainbow_simple_mixed_five` for simple families of sizes 5,5,5,5,6.

| Theorem | Scope |
|---|---|
| `rainbow_six_on_square` | Any six perfect matchings on a 7×7 board, with parallel edges allowed |
| `rainbow_six_of_labels` | Arbitrary vertices if each shore can be mapped to seven labels injectively on each individual row |
| `rainbow_six_five_common` | Five rows share seven left vertices and five share seven right vertices. The exceptional color can differ between shores |
| `simple_n6_of_mixed` | The simple frozen target follows if every simple family of sizes 5,5,5,5,6 has a rainbow |
| `n6_iff_offboard` | The multigraph target is equivalent to its restriction to a five-edge rainbow with at least one selected endpoint outside the omitted color's support |
| `MixedCatalog.simpleCore_facts` | Each of the four listed simple five-by-five obstructions becomes solvable when any one row gains an edge, even if that edge occurs in another row |
| `MixedCatalog.mixedCore_facts` | Each of the 43 listed one-long families is a genuine obstruction. Adding a sixth edge to any short row gives a rainbow, including on an enlarged board |
| `mixed_five_without_triple` | An explicit one-long obstruction on six vertices per shore in which every edge belongs to at most two short colors |

For the square proof, label the sixth matching as the diagonal. Choose a rainbow from the first five rows using `ab_n5`. If the five chosen edges leave a diagonal edge free, append it. Otherwise the left and right endpoints together meet all seven diagonal positions. Up to reordering the five colors and renaming diagonal positions there are nine remaining patterns. The orbit modules check the relabelings. A decision tree then queries either a permutation value or its inverse. Each query has seven answers. Every leaf supplies two incompatible observations or five disjoint edges and a free diagonal edge. Lean checks each branch and each witness. The tree generator contributes no proof assumption.

The use of a 7×7 board alone imposes no edge-disjointness across colors. This matters for comparison with Latin-square transversal results, where a symbol occurs at most once per column as well as per row. The small-order multigraph result here is a finite kernel proof. The literature check below leaves its priority unresolved. [Discussion of the Latin-square specialization in Keevash et al.](https://people.maths.ox.ac.uk/keevash/papers/rainbow1017.pdf)

**Mixed-size enumeration.** Delete the extra edge from every six-edge row. Any obstruction still has no rainbow after deletion, so its five-by-five truncation occurs in the Round 1 catalogue. Restore an edge using all eligible named vertices and one fresh label per shore. A surviving new edge must hit every four-color rainbow in the other rows. For a one-long survivor the six long edges can be labeled as the diagonal in 720 ways. Independently permuting external labels on each shore and sorting the four short rows gives an exact canonical form.

| Row sizes | Simple obstruction classes | Multigraph obstruction classes |
|---|---:|---:|
| 5,5,5,5,5 | 4 | 1,233 |
| 5,5,5,5,6 | 0 | 43 |
| 5,5,5,6,6 | 0 | 0 |

The unrestricted one-long search produced 185 presentations before removing duplicates. Among the 43 classes the largest short-color edge multiplicity equals two in 22 classes, three in 11 and four in 10. The proposed shared-triple shortcut fails. Lean verifies the stated properties of every listed representative. Completeness of the input catalogue and the resulting orbit counts depend on the enumeration.

**Proof by anchored cover search.** For simple mixed sizes, pin a four-edge rainbow of the short rows using `ab_n4`. For six unrestricted colors off the common board, the Lean lemma `SixOffboard.pinned` puts a specified outside edge into a five-edge rainbow. Contract the omitted matching's edges to named vertices. The pinned edges form directed paths and cycles. An external left endpoint starts a path and an external right endpoint ends one. Component lengths, with both endpoint types retained, classify the initial configurations under color and vertex renaming.

The cover search chooses at most one fewer named vertices than a row has edges, on either shore together, covering that row's known edges. Some new edge must avoid this cover. Its endpoints must meet every known rainbow of the other colors. The search tests every such pair, including one fresh label per shore. Choosing the smallest surviving branch set only changes the order of enumeration.

| Scope | Initial patterns | Recursive states | Maximum added edges on a branch | Complete surviving families |
|---|---:|---:|---:|---:|
| Simple 5,5,5,5,6 | 11 | 39,276 | 13 | 0 |
| Unrestricted six colors with an outside endpoint in the pinned rainbow | 35 | 1,103,634 | 19 | 0 |

The table above gives the original search counts. The certificate generator now looks one move ahead when choosing a cover. It assigns a higher cost to cells whose child has many branches. For each possible set of left cover vertices, taking the highest-weight remaining right columns minimizes the sum of the surviving cell costs. This gives the following certificates.

| Scope | Profiles | Certified search nodes | Maximum depth |
|---|---:|---:|---:|
| Simple 5,5,5,5,6 | 11 | 24,080 | 12 |
| Six unrestricted colors, anchored off the diagonal board | 35 | 238,710 | 17 |

`CoverNormalize.normalize` numbers diagonal slots in order of first occurrence among the pinned endpoints. An unnumbered slot immediately extends the pinned rainbow. Otherwise the orbit checker supplies a permutation of colors and a permutation of diagonal slots. `CoverAnchors.anchored` transports the resulting certificate back to the original family, including any vertices outside the diagonal.

At a search node, Lean checks the color, both cover masks, and every candidate cell outside the cover. A cell can contradict a known edge in its row, repeat another color's edge in simple mode, complete an explicitly indexed rainbow, or lead to a child. The checker uses bit masks to test the rainbow's endpoints. Fresh labels on the two shores can denote any previously unseen vertices. `CoverCert.verifyCoverTree_sound` proves this interpretation for every node. The exporter packs each cell as an index into a local table of witness or child codes and divides a profile into reductions of at most 48 search nodes. A cut checks the exact row state and both shore bounds against an earlier proved subtree.

### Order-seven probe

A bounded C++ run tested the simple residual problem with five rows of six edges and a diagonal row of seven, and the unrestricted problem with seven rows of eight edges and a pinned outside endpoint. Each profile received its own budget. A capped run leaves unexplored branches.

| Input | Initial profiles | Budget per profile | States visited | Profiles closed | Maximum depth |
|---|---:|---:|---:|---:|---:|
| Simple 6,6,6,6,6,7 | 29 | 10,000 | 290,000 | 0 | 16 |
| Unrestricted off-board order seven | 103 | 1,000 | 103,000 | 0 | 18 |

With a larger budget, the simple profile with pinned left labels `01789` and right labels `23456` closed after **247,535 states**, at depth 16. The C++ search excluded every rainbow-free completion of this particular anchor. A deeper unrestricted probe on `012389`, `456701` reached its 10,000-state cap at depth 17. Both order-seven targets remain open here.

### Global upper bound

For any positive integer `q`, set `s` to the smallest power of two greater than `4(q+1)`, then let `K=8s²`, `D=qK`, and `W=(q+1)K`. Lean proves

```text
N(q) = D [D + 2 + 6(D+1)W²].
n ≥ N(q)  implies  f(n) ≤ n + floor(n/q).
all n     satisfy  f(n) ≤ n + floor(n/q) + N(q).
```

Here `f(n)` is the least common matching size guaranteeing a full rainbow for unrestricted multigraphs. See `ab_asymptotic` and `ab_all_slopes`. The smaller fixed additive constant in `ab_seven_fifths` gives the separate bound `⌊7n/5⌋ + 45,000,000` for every order. The additive constant is large enough that the published 3/2 bound is better at small orders.

The proof first sets aside a small set of vertices on each shore. A deterministic bisection ensures every color retains enough edges both wholly inside and wholly outside the reserve. For a row with current signed imbalance `z` and `r` undecided vertices, use the quantity `z⁴+6z²r+3r²`. On assigning the next vertex, at least one sign keeps the sum of these quantities across the rows from increasing. Repeat the bisection to make the reserves as small as needed. Use the rectangular matching bound on outside edges, then fill the missing colors from the reserve. Each edge added inside blocks at most two edges of the next color there. `Balancing.exists_bisection`, `Reserve.exists_reserve_pow`, and `rainbow_of_reservoir` check the three steps. The published sampling proof uses the same reserve principle and gives a stronger error estimate. [Munhá Correia–Pokrovskiy–Sudakov, §2.2](https://people.math.ethz.ch/~sudakovb/rainbow-matchings-short-proofs.pdf)

## Further formal results

All statements here use the matching-family definitions frozen in commit `17dc4b8`. Parallel edges in different colors are allowed unless a statement explicitly assumes simplicity. Isolated vertices have no effect.

- **Drisko's theorem, including sharpness.** Given `2n−1` matchings of size `n`, choose disjoint edges from `n` different matchings. One fewer color can fail for every `n ≥ 2`. Use `n−1` copies of each of the two perfect matchings around a cycle of length `2n`. Every perfect matching of that cycle consists entirely of one of the two patterns. The same construction with multiplicities `n−1` and 1 shows that `n` colors of size `n` can fail for every `n ≥ 2`. See `drisko_bipartite`, `drisko_sharp`, and `ab_size_sharp`.
- **More general augmentation.** For `C` colors of size `m`, a rainbow of size `k < m` can be increased whenever `k < (m−k)(C−k)`. Keep the current right endpoints fixed. For each left vertex that can be freed, retain a witness matching. One fresh color either reaches a free right endpoint or frees at least `m−k` additional left slots. Indeed, every edge of that color must be charged either to a previously unavailable left slot or to a right slot reachable after this round. Each slot accepts at most one charge. This proves the Barát–Gyárfás–Sárközy rectangular bound and, for `n` colors of size `n`, a deficiency of at most `⌊(√(4n+1)−1)/2⌋`. See `Drisko.augment_product`, `partial_product`, `bgs_rectangular`, `square_deficiency`, and `square_root_rainbow`. [Published rectangular bound](https://arxiv.org/abs/1505.01779)
- **Cyclic shifts.** For every order, any `n` distinct cyclic shifts on a common `(n+1)×(n+1)` board have a full rainbow. This handles every choice of the omitted shift and arbitrary ordering of edges in each color. See `cyclic_board`.
- **Two matching patterns.** If every color contains one of two fixed matchings of size `n+1`, a full rainbow exists. The two fixed matchings may overlap. The proof selects a prescribed quota from each. See `TwoPatterns.quotas` and `ab_two_patterns`.
- **Edge deletion.** Reserving one edge removes at most two slots in any other color. If every other color loses at most one slot, any full-rainbow theorem for the smaller parameters lifts. See `safeSlots_two`, `safeSlots_single`, `safeSlots_parallel`, `rainbow_cons`, `rainbow_of_safeSlots`, and `rainbow_of_single_hits`. Truncation and iteration give `ab_mono` and the greedy bound `ab_greedy`.
- **Finite boards.** The unrestricted four-, five-, and six-color statements at the conjectured sizes are respectively equivalent to checking one board of size 9×9, 11×11, and 14×14. Merge vertices on the same shore whenever no color uses both. This preserves all within-color injections. A rainbow in the quotient lifts to the original. On a reduced shore of size `v`, let `d` be the minimum number of colors at a vertex. Then `d v ≤ nm` by counting incidences, and `v ≤ 1 + d(m−1)` because every other vertex shares a color with the minimum-degree vertex. See `SupportKernel.compact`, `bound`, `fixed_board_iff`, and the three `n*_board_iff` corollaries. This reduction is for multigraphs. Merging may create parallel edges.
- **One-shore enumeration.** A second kernel reduction sorts the left vertices by the sets of colors incident with them. The resulting masks pairwise intersect and each color appears exactly `m` times. The right side stays unrestricted. `Left.of_shapeGood` and `Left.of_supportPatterns` prove the reduction and completeness of the generic left-shape enumerator. `Left.shapeGood_of_rename` transports a witness back through a color permutation even when masks repeat.

## Literature and exact small orders

Write $f(n)$ for the least common color-class size that forces a full rainbow matching in every bipartite multigraph with $n$ colors. In the original paper, the same endpoint pair may occur in several matchings. Conjecture 2.4 and the sentence following it give the frozen multigraph formulation. Dropping one color from a Latin square of order $n+1$ gives a special case. Montgomery proved the near-transversal conclusion for sufficiently large Latin squares. General matchings may have different supports on both sides. [Aharoni–Berger, 2009](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r119/pdf/) · [Montgomery](https://arxiv.org/abs/2310.19779)

| Colors | Required size | Unrestricted bipartite multigraphs in the literature check | Simple bipartite graphs in the literature check |
|---|---:|---|---|
| 2 | 3 | Yes, by greedy choice. | Yes, with the alternating four-cycle showing sharpness. |
| 3 | 4 | Yes, by the deduction below. A doubled perfect matching and the opposite perfect matching of a six-cycle show size 3 can fail. | Yes, by restriction. |
| 4 | 5 | The cited uniform finite-size bounds give size 6. No prior proof of size 5 located. | Same bound. No prior proof covering all simple instances at size 5 located. |
| 5 | 6 | The cited uniform finite-size bounds give size 8. No prior proof of size 6 located. | Same bound. No prior proof covering all simple instances at size 6 located. |
| 6 | 7 | The cited uniform finite-size bounds give size 10. No prior proof of size 7 located. | Same bound. No prior proof covering all simple instances at size 7 located. |

These rows describe published results located, independently of the proofs and computations above. For the last three rows, the finite upper bounds quoted are obtained by substituting in Kotlar–Ziv's theorem. The literature search checked the original conjecture, the papers on bounds linked below and exact-case searches using small orders, matching sizes, rectangle transversals and rainbow obstructions. An unsuccessful source search leaves priority unresolved. [Kotlar–Ziv, Theorem 2.1](https://arxiv.org/abs/1305.1466) · [Bowtell–Freschi–Kronenberg–Yan, Conjecture 1.3 and discussion](https://arxiv.org/html/2501.03216v1)

**Three colors, four edges.** Let $G$ be the union. If $G$ has an ordinary matching of size at least five, Aharoni–Haxell's sufficient condition applies. Each subfamily of $s=1,2,3$ colors has a union with an ordinary matching larger than $2(s-1)$. Otherwise, the maximum ordinary matching has size four. By König's theorem there is a four-vertex cover. Each color's four disjoint edges meet the four cover vertices exactly once, with their other endpoints outside the cover. Make a $3\times4$ array with colors as rows, cover vertices as columns and the outside endpoint as the entry. Each symbol occurs at most three times. Stein's Theorem 3(a) gives one cell in each row with distinct columns and symbols, yielding the desired edges. This derivation combines two published results. [Aharoni–Haxell, Corollary 1.2](https://onlinelibrary.wiley.com/doi/10.1002/1097-0118%28200010%2935%3A2%3C83%3A%3AAID-JGT2%3E3.0.CO%3B2-V) · [Stein, Theorem 3(a)](https://arxiv.org/pdf/math/0107066)

**Published global bounds.**

- Drisko proved that $2n-1$ rows of a row-Latin rectangle with $n$ columns have an $n$-transversal. Aharoni–Berger extended this to arbitrary bipartite matchings of size $n$. Here $n$ is the number of edges to choose and the number of available colors is $2n-1$. Sharpness follows by taking $n-1$ copies of each alternating perfect matching of a $2n$-cycle. [Drisko, 1998](https://doi.org/10.1006/jcta.1998.2894) · [Aharoni–Berger, Theorem 4.1 and Remark 4.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r119/pdf/)
- With exactly $n$ colors, greedy choice gives $f(n)\le 2n-1$. Aharoni–Charbit–Howard obtained $f(n)\le\lfloor 7n/4\rfloor$. Kotlar–Ziv obtained $f(n)\le\lfloor 5n/3\rfloor$. [Aharoni–Charbit–Howard, Theorem 1.12](https://arxiv.org/pdf/1305.6164) · [Kotlar–Ziv, Theorems 1.4 and 2.1](https://arxiv.org/abs/1305.1466)
- Clemens–Ehrenmüller obtained $f(n)\le(3/2+o(1))n$. Aharoni–Kotlar–Ziv gave the uniform bound $f(n)\le\lceil 3n/2\rceil+1$, including the ceiling for odd $n$. Both allow repeated endpoint pairs across colors. [Clemens–Ehrenmüller](https://arxiv.org/abs/1503.00438) · [Aharoni–Kotlar–Ziv, Theorem 1.5](https://arxiv.org/abs/1601.00943)
- Pokrovskiy's first $n+o(n)$ result assumes edge-disjoint color classes. His later Theorem 1.3 gives, for every fixed $\epsilon>0$, the bound $f(n)\le\lceil(1+\epsilon)n\rceil$ for all sufficiently large $n$, with unrestricted edge multiplicities. [Simple case](https://doi.org/10.37236/5246) · [Multigraph case](https://arxiv.org/pdf/1609.06346)
- Munhá Correia–Pokrovskiy–Sudakov obtained the polynomial error $f(n)\le n+O(n^{3/4})$. Section 2.2 gives the sampling argument with $7n^{3/4}$ extra edges for large $n$. This consequence suffices for the frozen strict-slope target as a mathematical statement. [Published paper, Theorem 1.1 and §2.2](https://people.math.ethz.ch/~sudakovb/rainbow-matchings-short-proofs.pdf)
- Barát–Wanless constructed families without full rainbow matchings with sizes $m_i\ge n$ and total size as high as $n^2+\lfloor n/2\rfloor-1$. Their construction uses overlapping color classes. At the frozen threshold the total is $n^2+n$. [Barát–Wanless, Theorem 4](https://ajc.maths.uq.edu.au/pdf/59/ajc_v59_p211.pdf)

### An explicit all-order consequence on paper

For every $n\ge1$,
$$
f(n)\le \lfloor 4n/3\rfloor+16669.
$$
This numerical bound instantiates the published sampling argument. It supplies specific witnesses for the statement of `Target_AB_Beat_3Half` on paper. Its ingredients are the $n-\sqrt n$ partial matching bound, independence inside each matching, a Chernoff lower-tail estimate and the uniform Aharoni–Kotlar–Ziv theorem. [Barát–Gyárfás–Sárközy, Theorem 2](https://arxiv.org/pdf/1505.01779) · [Munhá Correia–Pokrovskiy–Sudakov, §2.2](https://people.math.ethz.ch/~sudakovb/rainbow-matchings-short-proofs.pdf) · [Aharoni–Kotlar–Ziv](https://arxiv.org/abs/1601.00943)

For $n\ge100000$, retain $\lceil 4n/3\rceil$ edges of each color and include each vertex in a reserve independently with probability $1/10$. For each fixed color, the count of edges wholly inside the reserve is binomial with mean at least $n/75$. The count wholly outside is binomial with mean at least $27n/25$. The probability that the first count is below half its mean is at most $e^{-n/600}$. The probability that the second is below $n$ is at most $e^{-2n/675}$, using relative deviation $2/27$. The sum of these probabilities over all colors is at most $2n e^{-n/600}<1$. Thus a reserve exists with at least $n/150>2\sqrt n$ inside edges and at least $n$ outside edges in every color.

The outside edges have a rainbow matching missing at most $\sqrt n$ colors by Barát–Gyárfás–Sárközy. Add the missing colors from the reserve in any order. Each previously added edge blocks at most two reserve edges of the next color. For $1\le n<100000$, the Aharoni–Kotlar–Ziv bound $\lceil3n/2\rceil+1\le\lfloor4n/3\rfloor+16669$ completes the proof.

## Exact computational searches

**Four and five colors, arbitrary multigraphs.** Two independent exhaustive methods found no counterexample.

1. The SAT search merges left vertices with disjoint color sets, enumerates their remaining incidence masks, and identifies shapes that differ by a permutation of colors. There are 48 labeled saturated shapes for four colors, or 8 after relabeling. Five colors give 6,942 labeled shapes, or 135 after relabeling. For each shape the SAT variables express equality of right endpoints in distinct colors. Clauses impose within-color injectivity, transitivity across three colors, and a right collision in every choice whose left endpoints are distinct. The right vertex set has no preset bound. CaDiCaL returned UNSAT on all 143 instances. A second program ran Lean's standard-library LRAT checker on each DIMACS file and its certificate. That executable check certifies the supplied formulas computationally. A frozen Lean theorem also requires a proof connecting every possible matching family to its formulas.
2. A C++ generator enumerated the first three colors of a prospective four-color obstruction at size four, up to relabeling vertices. A fourth edge is eligible precisely when it meets every rainbow across those three colors. Enumerating four disjoint eligible edges and taking color- and part-preserving isomorphisms yielded 79 obstruction classes, of which 5 are simple. The run visited 13,212,801 prefix presentations and 8,544 bad extensions. For a five-color size-six counterexample, fix one edge of the fifth color. Removing its endpoints leaves at least four edges in each remaining color. Enumerating from the 79 classes, only three presentations admitted a surplus edge. These give a single isomorphism type of bad families of sizes 4,4,4,5. Restoring edges meeting the anchor and testing whether a disjoint fifth matching can block all rainbows excluded all 1,118 surviving search nodes at the pruning step. The code includes fresh endpoints outside the existing support.

The SAT suffix search additionally excluded all 178 classes in which the fixed prefix uses at most two arbitrary perfect matchings on a common board (7, 11, 29, 43, and 88 classes by order). These overlap the cyclic families.

Lean also classifies this entire mixed obstruction. Remove the edge shared by the three short colors. It meets two distinct edges of the long color, one at each endpoint. The other three long edges form a matching on a 3×3 board. One short color uses that same matching on the board. The other two short colors use identical copies of the opposite matching of a six-cycle. The proof gives both directions and verifies the example below. See `FiveClassify.no_rainbow_iff_crossing` and `FiveClassify.canonical_example`.

For the mixed obstruction the five-edge matching is the identity on `0,1,2,3,4`. The short matchings are `{04,11,22,33}` and two copies of `{04,12,23,31}`, where `ij` denotes the edge from left vertex `i` to right vertex `j`. The three short colors share the edge `04`.

**Six colors.** An unrestricted four-color, size-three catalogue contains 35,723 obstruction orbits from 115,869 three-color prefix presentations and 2,020,639 bad extensions. Of those orbits 2,889 are simple. Restoring from them produced 148 presentations of five simple matchings of size five without a rainbow, in four orbits. Two have used-board dimensions 5×6 and two have dimensions 6×5. Restoring from those four orbits at size seven ruled out all simple six-color counterexamples (12 recursive states and 8 pruning cuts). Fixing an edge of the last color and deleting its endpoints explains why these catalogues are exhaustive at each successive order. Correct input dimensions, simplicity scope, and a catalogue footer are checked by the staged enumerator. These are computational results.

The original unrestricted lift processed all 35,723 four-color cores. It tested 1,775,348 choices while ordering colors, visited 16,594,516 recursive states, and pruned 15,260,145 branches. The 369,670 bad five-color presentations yielded **1,233 distinct obstruction classes** for five matchings of size five. Restoring each to a possible six-color instance of size seven took 23,220 states and 19,053 pruning cuts. **Zero counterexamples remained.** A separate 36-batch run produced the same catalogue after removing duplicates between batches. This catalogue provides an independent computational check of the six-color result.

An independent direct check confirmed that each of the four simple representatives is rainbow-free. The SHA-256 digests of the unrestricted catalogues are `4f5e999358106259fb764811b6b3e66f459c093183d8793ea8418cb94610b084` for four colors of size three, and `416284311dce1fb016d5343220879ea85a8bc6dfeb655a205b4cea2439c7b043` for five colors of size five. The catalogue identifies colors and both sets of vertex names up to relabeling and keeps the two shores distinct.

Lean proves `simple_n6_of_pair_support`: it suffices that, in every simple five-color size-five obstruction, any designated pair of colors uses the same vertex set on at least one shore. All four computational representatives satisfy that condition. `rainbow_five_of_separated` verifies one unconditional case, allowing parallel edges elsewhere, when two of the five matchings have disjoint vertex sets.

Direct unrestricted SAT frames at six colors reached their 360-second limits, and the direct eight-vertex-shore instances reached their 120-second limits. The catalogue enumeration and the kernel-checked cover proof both settle the six-color case.

With all seven left vertices common to the colors, the right vertices may be arbitrary. In this case fixing a five-color rainbow and two forced collisions in the sixth color gives an UNSAT instance with 735 variables and 30,042 clauses. The binary LRAT certificate passed the independent checker. A separate C++ test covered 28,118,160 normalized prefixes where only four colors are required to be perfect on a common 7×7 board, with both remaining colors arbitrary. Both checks allow parallel edges. An additional test fixed distinct holes on each shore of a 6×6 board, one hole per color. All 24,883,200,000 five-row permutation families had a rainbow, including those with overlapping colors.

**Structured search through eight colors.** For each order, we tested every multiset of `n−2` cyclic shifts on `n+1` vertices and allowed both final colors to be arbitrary size-`n+1` matchings on arbitrary vertex sets. A second test used shifts on `n` vertices with a common extra edge in the fixed colors. Every case was UNSAT. The counts below are multisets before the affine quotient, followed by orbit representatives actually sent to SAT. The simple-input count in the last column is out of 60,000 perturbation trials per order. Trials can repeat a family.

| Colors | Cyclic shifts, multisets / representatives | Padded shifts, multisets / representatives | Normalized cyclic split/append assignments | Barát–Wanless split/append tests | Simple perturbation trials |
|---:|---:|---:|---:|---:|---:|
| 4 | 15 / 2 | 10 / 3 | 157 | 500 | 32,316 |
| 5 | 56 / 7 | 35 / 3 | 1,556 | 5,184 | 31,507 |
| 6 | 210 / 8 | 126 / 16 | 19,609 | 21,609 | 31,153 |
| 7 | 792 / 39 | 462 / 14 | 299,594 | 294,912 | 31,102 |
| 8 | 3,003 / 69 | 1,716 / 81 | 5,380,841 | 944,784 | 30,951 |

A split replaces one edge `(x,y)` by `(x,v)` and `(u,y)`. An append adds `(u,v)`. The cyclic and Barát–Wanless runs varied these operations for the undersized colors around a common auxiliary pair. The Barát–Wanless runs allowed existing or fresh auxiliary vertices. Tight-size controls reconstructed rainbow-free examples and verified them independently by direct search. No target-size counterexample was found. Search at orders seven and eight covers the described families and perturbations only. The general multigraph and simple conjectures remain unresolved here. [Extremal family used for the perturbations](https://ajc.maths.uq.edu.au/pdf/59/ajc_v59_p211.pdf)

Two more checks provide independent coverage. `families.cpp pairs` exhausts all 9,276 normalized two-color prefixes for four colors with arbitrary vertices and rules out an extension by two more colors. `families.cpp dense` excludes all 7,920 tested presentations of three permutations on a common 6×6 board with both final colors unrestricted. The single-formula `sat_frame.py` route for five colors pins a four-edge rainbow and two exchanges, independently of the 135-shape enumeration. The resulting 16 MB LRAT proof passed the standalone checker.

A further endpoint-identification search branched on possible collisions within a candidate rainbow. It finished the three-color tree in 4,825 states and explored bounded overlapping trees of 1,000,000, 1,000,000, 100,000, 10,000 and 1,000 states for four through eight colors. These state counts measure search effort rather than distinct graphs.

## Verification outcome

The baseline comparison, `lake build`, `lake env lean Verify.lean`, and `lake env leanchecker AharoniBerger.Solution` all exited with status 0. The full-namespace audit checked **135 declarations** under `AharoniBerger.Solution`. Every audited dependency lies in the allowlist `propext`, `Classical.choice`, `Quot.sound`. The frozen Git blob IDs are `81b07b8ac4874a0b2d213b24115d5db0bfba1f2b` for `Defs.lean` and `d4f0ba6c89f634cd9c1d752790d680fadee791bb` for `Targets.lean`. Regenerating the six padded-board shards and their dispatcher reproduced the Round 1 Lean files byte for byte. In Round 2 the nine square decision trees, seven orbit tables and mixed-representative module also regenerated byte for byte. The square certificates occupy approximately 6.7 MiB of Lean source. On the shared machine the slowest square module took 909 seconds of wall time during concurrent builds.

The 46 Round 3 profile modules, two orbit tables, and two dispatchers reproduced byte for byte. Together they occupy 40,465,030 bytes of Lean source. The full-namespace audit reported exactly `[propext, Classical.choice, Quot.sound]` for each of `ab_simple_n6`, `ab_n6`, and `rainbow_simple_mixed_five`. Both modules defining the frozen target proofs also passed direct `leanchecker` replay. Cold profile builds took minutes on the shared machine. For example, `CoverSix01234X10567` took 1,097 seconds of wall time under concurrent load.

## Reproduction

From the repository root, the following commands check the frozen files, build the proof and audit its axioms. Lean 4.34.0 and its bundled CaDiCaL are the only proof toolchain dependencies. The custom propositional tactic uses the solver to propose steps and builds ordinary Lean proof terms from them.

```sh
export PATH="$HOME/.elan/bin:$PATH"
git diff --exit-code 17dc4b8 -- lean/AharoniBerger/Defs.lean lean/AharoniBerger/Targets.lean
(cd lean && lake build && lake env lean Verify.lean && lake env leanchecker AharoniBerger.Solution)
```

The computational checks use Python 3 and a C++20 compiler. The commands below assume zsh. Generated binaries, catalogues, CNFs, and certificates go under the ignored `tmp/` directory. The 143 SAT certificates are reproducible from the tracked generators. The finite left-board certificates in the Lean sources are already included. Running `python3 search/pad_cert.py` regenerates the six case shards and their dispatcher.

```sh
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p tmp
python3 search/classify.py
python3 search/sat_kernel.py 4 --workers 3 --seconds 90 --cert-dir tmp/sat/certs
python3 search/sat_kernel.py 5 --workers 4 --seconds 120 --cert-dir tmp/sat/certs
(cd lean && files=(../tmp/sat/certs/*.cnf) && lake env lean --run ../search/CheckLRAT.lean "${files[@]%.cnf}")
python3 search/sat_kernel.py 6 --common-left --anchor-common --seconds 360 --cert-dir tmp/sat/six
(cd lean && lake env lean --run ../search/CheckLRAT.lean ../tmp/sat/six/n6-m7-shape000-anchor)
python3 search/sat_frame.py 5 tmp/sat/frame5.cnf --second-swaps
CADICAL="$(cd lean && lean --print-prefix)/bin/cadical"
("$CADICAL" --lrat tmp/sat/frame5.cnf tmp/sat/frame5.lrat; test $? -eq 20)
(cd lean && lake env lean --run ../search/CheckLRAT.lean ../tmp/sat/frame5)
python3 search/sat_completion.py 4 tight-control
for n in 4 5 6 7 8; do
  for mode in all-cyclic all-padded all-two; do
    python3 search/sat_completion.py "$n" "$mode" --seconds 30
  done
done
```

The standalone enumeration and stress searches can be rerun independently.

```sh
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p tmp
c++ -O3 -std=c++20 search/support4.cpp -o tmp/support4
c++ -O3 -std=c++20 search/support5.cpp -o tmp/support5
tmp/support4 > tmp/core44
tmp/support5 < tmp/core44
c++ -O3 -std=c++20 -DSUPPORT_SIZE=3 search/support4.cpp -o tmp/support43
c++ -O3 -std=c++20 search/support_stage.cpp -o tmp/stage
tmp/support43 > tmp/core43
tmp/stage 5 5 1 < tmp/core43 > tmp/simple55
tmp/stage 6 7 1 < tmp/simple55
tmp/stage 5 5 0 < tmp/core43 > tmp/multi55
tmp/stage 6 7 0 < tmp/multi55
c++ -O3 -std=c++20 search/six_core.cpp -o tmp/six_core
tmp/six_core
c++ -O3 -std=c++20 search/five_holes.cpp -o tmp/five_holes
tmp/five_holes
c++ -O3 -std=c++20 search/families.cpp -o tmp/families
for mode in controls pairs dense cyclic latin bw perturb; do tmp/families "$mode"; done
c++ -O3 -std=c++20 search/tree_probe.cpp -o tmp/probe
tmp/probe 3 100000
tmp/probe 4 1000000
tmp/probe 5 1000000
tmp/probe 6 100000
tmp/probe 7 10000
tmp/probe 8 1000
```


The Round 2 square and orbit certificates regenerate directly from the two small generators. The mixed-representative generator reads the Round 1 `simple55` and `multi55` catalogues built above. The two cover searches run independently of those catalogues.

```sh
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p tmp
c++ -O3 -std=c++20 search/six_board_cert.cpp -o tmp/six_board_cert
python3 search/six_board_shards.py tmp/six_board_cert
python3 search/six_board_orbits.py
python3 search/mixed_five.py tmp/simple55
python3 search/mixed_five.py tmp/multi55
python3 search/mixed_five_cert.py tmp/simple55 tmp/multi55
git diff --exit-code -- 'lean/AharoniBerger/SixBoard*.lean' lean/AharoniBerger/MixedRepresentatives.lean
c++ -O3 -std=c++20 search/anchor_cover.cpp -o tmp/anchor_cover
python3 search/anchor_profiles.py mixed tmp/anchor_cover
python3 search/anchor_profiles.py offboard tmp/anchor_cover
```

The Round 3 cover generator writes 11 mixed-profile modules and 35 unrestricted-profile modules. The orbit generator writes both classification tables and both theorem dispatchers. To compare all 50 files with the checked-in copies while leaving the working tree intact, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p tmp/cover-replay
c++ -O3 -std=c++20 search/anchor_cover.cpp -o tmp/anchor_cover
python3 search/cover_shards.py tmp/anchor_cover mixed --dest tmp/cover-replay
python3 search/cover_shards.py tmp/anchor_cover offboard --dest tmp/cover-replay
python3 search/cover_orbits.py --dest tmp/cover-replay
python3 - <<'PY'
from pathlib import Path
files = sorted(Path("tmp/cover-replay").glob("*.lean"))
assert len(files) == 50
for path in files:
    assert path.read_bytes() == (Path("lean/AharoniBerger") / path.name).read_bytes(), path
print("All 50 generated modules match.")
PY
```

Run the bounded order-seven probes with the same C++20 binary. Anchor digits `A` and `B` denote labels 10 and 11.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 search/anchor_profiles.py mixed7 tmp/anchor_cover --nodes 10000
python3 search/anchor_profiles.py offboard7 tmp/anchor_cover --nodes 1000
tmp/anchor_cover mixed7 01789 23456 1000000
tmp/anchor_cover offboard7 012389 456701 10000
```
