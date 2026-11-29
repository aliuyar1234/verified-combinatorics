# Gyárfás–Lehel tree packing

## Round 2

**The unrestricted exact-order bound is still fourteen.** At order fifteen the Lean certificates cover 6,379,260 of the 10,071,041 possible ordered pairs of shapes for $T_{15}$ and $T_{13}$, with all thirteen other trees unrestricted. This gives 118,403,934,842,298,762,914,400 of the 186,926,208,111,617,864,072,040 unlabelled-shape sequences. For **2,457** choices of $T_{15}$ every smaller tree is unrestricted. The counts are from the generated tables. The packing and class-coverage statements are Lean theorems. [Solution.lean](lean/TreePacking/Solution.lean)

| Order-15 theorem | Hypotheses beyond being trees |
|---|---|
| `tpc_order_15_of_shapes` | The shapes of $T_{15}$ and $T_{13}$ form one of the 6,379,260 pairs accepted by the combined lookup. |
| `tpc_order_15_of_three_leaf_pair` | Both $T_{15}$ and $T_{13}$ have at most three leaves. All $17\times13=221$ shape pairs are covered. |
| `tpc_order_15_of_diameter_four_pair` | Both $T_{15}$ and $T_{13}$ have diameter at most four. All $128\times71=9,088$ shape pairs are covered. |

These two structural tests add 57 and 2,596 pairs respectively to the main lookup. They impose no leaf, degree, diameter or caterpillar condition on the remaining trees. The denominator and sequence counts use the catalogue sizes $1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741$. Each accepted pair represents 18,560,763,292,654,440 choices for the other shapes. There are 3,691,781 pairs outside the union of these certificates. No unrestricted order-15 theorem or order-16 certificate is claimed.

The final Lean 4.34.0 build passed. The audit checked 2,027 explicit axiom reports and all 3,220 declarations in the `TreePacking` namespace against the three allowed axioms. The forbidden-token scan, frozen-file comparison with `9f20d02`, and independent `leanchecker TreePacking.Solution` replay all passed.

### Thirty all-orders constructions for paired paths and spiders

`tpc_paired_spiders` permits disjoint pairs in the even-sized part of a sequence. A pair occupies orders $8+2s$ and $6+2s$ for any $s\ge0$. Choose any of thirty marked pairs of shapes of orders eight and six. In both trees extend the marked arm by $2s$ edges. The choices can vary independently from one pair to the next. Every unpaired slot, even or odd, can hold a path or any tree of diameter at most three. The formal statement uses `Blocks` to specify the partition and `Labels` to allow arbitrary vertex names. Its hypotheses concern only the input shapes. [SpiderPairs.lean](lean/TreePacking/SpiderPairs.lean) · [Table of marked arms](lean/TreePacking/SpiderSeeds.lean)

For example, the two spiders can have arm lengths $(1,3,3+2s)$ and $(1,2,2+2s)$. Another choice gives $(3,3,1+2s)$ and $(1,1,3+2s)$. At $s=0$ the larger spider in both examples is the eight-vertex obstruction from Round 1. It can be removed together with its partner. At orders $n=8+4m$, the theorem `consecutiveBlocks` allows $m+1$ independently selected pairs, and arbitrary paths or diameter-three trees in all odd slots and in slots two and four. Thirty counts the marked pairs; distinct marks on the same shape need not give distinct unmarked trees at $s=0$.

The induction keeps embeddings of **both** trees and of $H_{k-4}$ inside $H_k$. Four vertices outside the embedded $H_{k-4}$ are distinguished. Two are the marked tips, one is unused by the smaller tree, and the fourth is reserved for the residual graph. To pass to $H_{k+2}$, the proof shifts the old vertices by one and introduces a new universal vertex and a new vertex adjacent only to it. The larger tree extends its marked arm through those two new vertices. The smaller tree extends its arm through the universal vertex to the unused old vertex. The residual graph uses the other edges at the universal vertex to form $H_{k-2}$. Lean checks that the four distinguished vertices can be chosen again at the next step. The seed equations are finite kernel checks; the induction works for every $s$.

This construction handles a coupled subfamily of three-leaf trees of unbounded size. The named all-orders targets for three leaves, diameter four, caterpillars and maximum degree three remain unresolved. In particular, a three-legged spider can have all three arms growing, and consecutive spiders can be chosen independently of each other in the unrestricted target. Neither condition is covered by the marked-pair rule. Fishburn’s local construction concerns removing a single tree while preserving the smaller half-graph, and Pritikin characterized that single-tree property. Gubanyi’s 2026 diameter-four result concerns spiders with legs of length one or two and a bound on the fraction of two-edge legs. The paired construction here permits unbounded arm lengths. I have not established publication priority for the paired family. [Fishburn](https://doi.org/10.1002/jgt.3190070309) · [Guichard and Massman on Pritikin’s characterization](https://combinatorialpress.com/article/jcmcc/Volume%2008/vol-008-paper%2018.pdf) · [Gubanyi, Theorem 1.1](https://doi.org/10.5614/ejgta.2026.14.1.11)

### Classical all-orders results and a free prefix

`tpc_paths_and_stars` and `tpc_diamThree` formalize the classical paths-and-stars and double-star results. The latter starts from the frozen walk-distance definition. Rooting at the neighbour of a leaf puts every vertex within two steps of that root. Each non-root vertex supplies one decreasing parent edge, exhausting the tree’s edge count. The diameter bound then forces all depth-two vertices to have the same parent. This gives the two centres used by the constructive packing. [DiameterThree.lean](lean/TreePacking/DiameterThree.lean) · [DoubleStars.lean](lean/TreePacking/DoubleStars.lean) · [Gyárfás and Lehel](https://users.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf) · [Janzer and Montgomery on the earlier Hobbs result](https://rhmontgomery.warwick.ac.uk/papers/34packinglargetrees.pdf)

`tpc_paths_or_diamThree_after_fourteen` allows **arbitrary trees in the first fourteen slots**, followed by any mixture of paths and diameter-three trees. This uses the certified odd and even half-graph packings as the base of the all-orders induction. [PrefixPacking.lean](lean/TreePacking/PrefixPacking.lean)

### Order-15 certificate details

The $H_{15}$ mask uses exactly the edges $a<b$ with $a+b\ge14$. Vertex 14 is isolated in its complement. Relabelling $x\mapsto13-x$ embeds $H_{14}$ onto the other edges of $K_{15}$, a condition checked when the odd and even layouts are combined. Round 1 has one level-13 host, $H_{13}$. Its 15,522 states are distributed over all levels. Only 2,407 largest trees can leave $H_{13}$ directly. [Pair15.lean](lean/TreePacking/Certificates/Pair15.lean)

The catalogue extension checks all $3,159\times14=44,226$ attachments of one leaf to a 14-vertex catalogue representative. The multithreaded C++ matcher works on bitmask adjacency rows. The C++ canonicalizer refines degree partitions and individualizes unresolved vertices, skipping equivalent twins. Python selects reusable hosts and uses nauty to preserve the witness coordinates of the prior catalogue. The search tested 1,370 nonisomorphic one-edge changes to $H_{13}$ on up to fifteen vertices. Taking the union over that pool gave positive discovery witnesses for 5,257,099 additional shape pairs beyond the direct placements. The committed main table retains high-coverage hosts and uses a two-tree search to complete additional rows. Its **1,260 additional level-13 hosts**, **54,725 lower placements** and **42,980 root placements** support the main lookup. A second discovery run regenerated all 304 generated certificate modules byte-for-byte, and separately regenerated the same 30 marked pair seeds. The largest new module is the 507 KiB order-15 tree table. The historical certificates remain available for all smaller orders. [Discovery engine](tools/search_order15.py) · [Level15.lean](lean/TreePacking/Certificates/Level15.lean)

For the three-leaf test Lean rules out every excluded representative by checking four distinct vertices and their only possible neighbours. For the diameter-four test it checks levels on the vertices of each excluded representative. An edge changes the level by at most one, while some two levels differ by five. Both arguments apply to arbitrarily labelled input trees. The diameter-four supplement stores **5,942 two-step witnesses** for the 2,596 additional pairs and **58 newly supported tree rows** on 14 level-11 hosts. The hardest cases choose both large-tree placements after seeing $T_{11}$ and check coverage of every possible continuation. [LeafGate.lean](lean/TreePacking/LeafGate.lean) · [DiameterGate.lean](lean/TreePacking/DiameterGate.lean) · [Deep15.lean](lean/TreePacking/Certificates/Deep15.lean)

An exhaustive C++ probe for catalogue indices $(162,1237)$ tried 10,608 placements of $T_{15}$ after identifying permutations of sibling leaves. None leaves a host that splits into this $T_{13}$ and exactly $H_{11}$. This is a limitation of that residual and does not give a counterexample in $K_{15}$.

## Exact orders through fourteen

<!-- checked release -->
**Lean 4.34.0 proves the unrestricted conjecture for every $0\le n\le 14$.** The theorem `tpc_order_le_14` accepts the bound on $n$ and an arbitrary sequence of labelled trees. The individual theorems `tpc_order_0` through `tpc_order_14` include the frozen targets from `Target_TPC_9` through `Target_TPC_14`.

At Round 1 commit `7eb1069`, the build, all 380 explicit axiom reports and `lake env leanchecker TreePacking.Solution` passed. The audit also inspected the dependencies of all 896 declarations whose names start with `TreePacking`. Every reported axiom was one of `propext`, `Classical.choice` and `Quot.sound`. The proof-source scan passed and the two frozen files were byte-for-byte identical to baseline `9f20d02`.

The certificates for orders zero through fourteen share 15,522 host states and 127,856 single-tree placements. The order-fourteen root uses 19,556 placements to cover its 3,159 possible largest trees. They lead to checked states with smaller trees, so their choices cover every sequence. A separate Python check reconstructed the actual edge sets for all 127,856 moves before Lean checked the emitted tables.
<!-- end checked release -->

At order 13 there are 1,301 possible shapes for the largest tree and 7,644,049,713,119,160 possible sequences of unlabelled shapes. At order 14 these numbers are 3,159 and 24,147,553,043,743,426,440. The sequence counts are products of the catalogue sizes.

The finite proof splits the edges of the complete graph into two parts. One receives the odd-sized trees, the other the even-sized trees. When the largest tree has several possible placements, the certificate can choose one after seeing the shape of the next smaller tree of the same parity.

The public theorems are in [Solution.lean](lean/TreePacking/Solution.lean). They quantify over arbitrary labelled graphs satisfying the original frozen tree definition. The half-complete graphs, catalogues, and vertex maps occur only inside the proof.

## Why the proposed recursive family runs out

Suppose each candidate at order $k$ has exactly $k$ vertices, and deleting any spanning tree must leave a candidate at order $k-2$ together with two isolated vertices. Apply the rule to the spanning star. Its centre uses every possible incident edge. Deleting that centre therefore leaves the smaller candidate together with one isolated vertex. Conversely the whole host is recovered by adjoining an isolated vertex to the smaller candidate and then joining a new vertex to every vertex.

Starting from orders one and two, this determines at most one candidate up to relabelling at each order. It is Fishburn's half-complete graph $H_k$, whose labels satisfy $i+j\ge k-1$ for an edge between distinct vertices. In those labels the new universal vertex is $k-1$, the pendant vertex is 0 and the remaining labels are shifted by one. The strict family is empty at orders seven and eight by the finite checks below, hence at all larger orders by induction. The same star argument applies to all caterpillars and to the diameter-four class, which both include every star.

Fishburn's published family permits the two packed graphs to overlap on fewer vertices. Guichard and Massman found 77 graphs at level eight and 78 at level nine in that broader family. Their ten-vertex exception fails against **all 77** residuals. They handled it by checking the smaller sequences directly. [Guichard–Massman, pp. 124–126](https://combinatorialpress.com/article/jcmcc/Volume%2008/vol-008-paper%2018.pdf)

## What Lean checks

1. **Catalogue coverage.** Start with one vertex of an arbitrary input tree. Connectivity supplies an edge to an unseen vertex at every step. Each growth certificate attaches a leaf to a catalogue entry and relabels the result as an entry at the next order. The proof removes one actual input edge from a list at each step. The frozen edge-count hypothesis makes that list empty after the last vertex. Thus an injective labelling sends every input edge to a catalogue edge. Every choice of attachment vertex is checked. A further size check shows that the representative has no room for an additional edge. The resulting labelling is a bijection preserving and reflecting adjacency. Neither the tree counts nor the external canonical labelling routine are hypotheses. [Catalog.lean](lean/TreePacking/Catalog.lean) · [Isomorphism.lean](lean/TreePacking/Isomorphism.lean)
2. **Placement.** Each move gives an injective map for the current tree and another for the remaining host. Lean checks their ranges, that both carry edges into the parent host, and that one image uses marked edges while the other avoids them. The residual may use more vertices than the next tree. A set of alternative moves has to cover every allowed shape of the next tree. [Certificate.lean](lean/TreePacking/Certificate.lean)
3. **Combination.** The two parity layouts occupy complementary edge sets. The finished vertex maps satisfy the injectivity and unordered-edge disjointness clauses of the frozen target. [Layout.lean](lean/TreePacking/Layout.lean)

Round 1 also completed an eight-shape pilot at order 15. The Round 2 certificates above supersede that pilot.

## All orders with at most two leaves

The theorem `tpc_maxLeaves_two` proves `Target_TPC_MaxLeaves 2`, including arbitrary vertex labels and the singleton case. In a tree with at least two vertices, summing degrees forces the existence of a leaf and bounds every degree by two under the leaf hypothesis. Starting from that leaf gives a numbering along a path. The proof alternates small and large labels on each path, assigning disjoint ranges of endpoint sums to different paths. This is a formal proof of a classical special case. Gyárfás and Lehel already proved the stronger result for mixtures of paths and stars. [Paths.lean](lean/TreePacking/Paths.lean) · [Original paper](https://users.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf)

## Single-host experiment

A failure means the specified tree cannot be removed from $H_k$ so as to leave $H_{k-2}$ and two isolated vertices. The table counts **failures**, with the total number of trees in each class as the denominator. The C++ search tests every bijection consistent with adjacency and degree constraints, identifying interchangeable vertices with identical adjacency rows. It generates all tree shapes by adding leaves and deduplicating by sorted rooted-tree encodings. This experiment is separate from the positive Lean packing certificates.

| Order | All | Caterpillars | Diameter ≤4 | Degree ≤3 | Leaves ≤3 | Leaves ≤4 | Leaves ≤5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 |
| 3 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 |
| 4 | 0/2 | 0/2 | 0/2 | 0/2 | 0/2 | 0/2 | 0/2 |
| 5 | 0/3 | 0/3 | 0/3 | 0/2 | 0/2 | 0/3 | 0/3 |
| 6 | 0/6 | 0/6 | 0/5 | 0/4 | 0/3 | 0/5 | 0/6 |
| 7 | 1/11 | 1/10 | 1/8 | 1/6 | 0/4 | 1/8 | 1/10 |
| 8 | 3/23 | 3/20 | 1/12 | 2/11 | 1/5 | 2/13 | 3/19 |
| 9 | 9/47 | 8/36 | 3/18 | 4/18 | 1/6 | 4/20 | 7/34 |
| 10 | 30/106 | 22/72 | 5/26 | 13/37 | 3/8 | 11/31 | 20/63 |
| 11 | 85/235 | 53/136 | 9/37 | 29/66 | 3/9 | 20/45 | 45/109 |
| 12 | 252/551 | 129/272 | 13/51 | 75/135 | 5/11 | 35/65 | 103/188 |
| 13 | 701/1301 | 291/528 | 22/71 | 169/265 | 6/13 | 55/91 | 195/310 |
| 14 | 1960/3159 | 654/1056 | 31/95 | 397/552 | 8/15 | 83/125 | 356/502 |
| 15 | 5334/7741 | 1416/2080 | 47/128 | 885/1132 | 9/17 | 118/167 | 595/783 |

At order seven, take two degree-three vertices with two leaves each, joined through one degree-two vertex. This caterpillar has diameter four and maximum degree three. At order eight, a three-legged tree with arm lengths $3,3,1$ obstructs the same removal even with only three leaves. A separate exhaustive permutation count gives 120 and 92 labelled tree placements, respectively. In zero placements does the leftover even have the required degree sequence. Lean also checks both examples against all possible pairs of injections, and checks the tree properties above against the frozen definitions. [Obstructions.lean](lean/TreePacking/Obstructions.lean)

Both examples concern a prescribed leftover graph. They pack in the complete graph under the exact-order theorems.

### One-edge changes for three-leaf trees

For the three-leaf bound, stars cease to force a unique host after order four. Here the candidate pool at each order consists of the half-complete graph and every graph obtainable by removing one edge and adding one new edge. Isomorphic candidates are counted once. The search checks every possible smaller residual from the preceding level of the same parity, then tests complementary pairs in the complete graph.

| Order | Tree shapes | Recursively valid hosts | Among them, hosts with a valid complement |
|---:|---:|---:|---:|
| 12 | 11 | 87 | 24 |
| 13 | 13 | 128 | 12 |
| 14 | 15 | 94 | 13 |
| 15 | 17 | 51 | 2 |
| 16 | 20 | 4 | 0 |
| 17 | 22 | 0 | 0 |
| 18 | 25 | 0 | 0 |

The experiment obtains complementary hosts through order 15. At 16, none of the four valid hosts has an eligible complement on 15 vertices. At 17 and 18, both parities run out of hosts. The same recursion therefore has no candidates at any larger order. Thus even the entire one-edge pool cannot give this all-orders construction for three-leaf trees. This is an exhaustive computational result for the specified pool. The general three-leaf packing question remains open in this work.

## Literature and scope

- Fishburn proved the unrestricted exact-order case through nine and several structural families. [Fishburn (1983)](https://doi.org/10.1002/jgt.3190070309)
- The highest peer-reviewed exhaustive result located in this search is eleven. Paweł Kwaczyński published reproducible code and run logs reporting order twelve in September 2026. His repository describes its independent cross-check through nine and the narrower validation at twelve. I found no earlier public order-13 or order-14 verification in the sources searched. The mathematical priority claim is separate from the Lean verification. [Guichard–Massman (1990)](https://combinatorialpress.com/jcmcc-articles/volume-008/a-note-on-packing-complete-graphs-with-trees/) · [Kwaczyński’s computation](https://github.com/pawelkwaczynski/erdos743)
- Google DeepMind's Formal Conjectures library records Fishburn's order-nine statement with a proof placeholder. That entry is a formal statement and does not establish priority for an independently kernel-checked proof. [Erdős 743 formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/743.lean)
- Diameter at most three is covered by Fishburn's double-star result. Hobbs, Bourgeois and Kasiraj also proved that the three largest trees always pack, regardless of their shape. Dobson's 2002 theorem requires many isolated vertices after deleting a suitable vertex. His 2007 bounded-diameter theorem also imposes an isolated-vertex condition. The unrestricted diameter-four target requires a whole sequence. [Hobbs–Bourgeois–Kasiraj (1987)](https://doi.org/10.1016/0012-365X%2887%2990164-6) · [Fishburn](https://doi.org/10.1002/jgt.3190070309) · [Dobson (2002)](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/packing-trees-into-the-complete-graph/4E00013447021C40AD6592874BF6DBED) · [Dobson (2007)](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p089.pdf)
- For fixed maximum degree, Joos, Kim, Kühn and Osthus prove the result for sufficiently large orders. That includes degree three asymptotically. It also applies for each fixed leaf bound, since each branch at a vertex of a tree leads to a distinct leaf. Their quantifier leaves a finite range, and the present work does not close the gap. The all-order caterpillar, diameter-four, maximum-degree-three, three-or-more-leaf bounds and full conjecture remain unresolved here. [Joos–Kim–Kühn–Osthus, Theorem 1.2](https://web.mat.bham.ac.uk/D.Kuehn/quasi_random_tree_packing.pdf)

Allen, Böttcher, Clemens, Hladký, Piguet and Taraz extend the sufficiently-large-order degree condition to a constant times $n/\log n$. Janzer and Montgomery prove that a positive fraction of the largest trees can always be packed. These results address different quantifiers from the exact-order target. [Allen et al.](https://arxiv.org/abs/2106.11720) · [Janzer–Montgomery](https://arxiv.org/abs/2403.10515)

The 2024 preprint claiming a proof of the full conjecture was withdrawn on 1 September 2026. The withdrawal identifies an error in Lemma 3.10. [Authors’ withdrawal notice](https://arxiv.org/abs/2410.13840)

## Reproduction

From the repository root, with Lean 4.34.0 installed through elan:

```sh
export PATH="$HOME/.elan/bin:$PATH"
git diff --exit-code 9f20d02 -- lean/TreePacking/Defs.lean lean/TreePacking/Targets.lean
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker TreePacking.Solution
```

The single-host experiment needs only a C++20 compiler:

```sh
c++ -O3 -std=c++20 tools/half_complete.cpp -o /tmp/tpc-half-complete
/tmp/tpc-half-complete 15
/tmp/tpc-half-complete --examples
```

The Lean build uses the committed witnesses and the Lean standard library. The additional command `python3 tools/verify.py`, run from the repository root, also checks the proof sources for forbidden tokens and validates the axiom reports against the three permitted names. Python, nauty and C++ are used only for witness discovery.

To search for packing witnesses again, run the following in a separate working copy. The search writes the generated Lean modules, exact-order exports and audit list. Its choices of valid vertex maps can differ from the committed witnesses. Verifying the committed proofs only needs the Lean commands above.

```sh
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/certificates.py 14
```

To reproduce the one-edge host experiment, run the discovery script with the three-leaf option.

```sh
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/certificates.py 20 --three-leaf-swaps
```


The Round 2 discovery scripts regenerate the extended catalogue, positive maps, and finite classification witnesses. From the repository root:

```sh
export PATH="$HOME/.elan/bin:$PATH"
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/order15.py
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/three_leaf15.py
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/diameter15.py
python3 tools/spider_seeds.py
python3 tools/coverage15.py
uv run --python 3.12 --with pynauty==2.8.8.1 python tools/search_order15.py 162 1237
python3 tools/verify.py
```
