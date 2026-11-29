# Graham pebbling results

For the original Lemke graph, the certificates in this repository give **64 ≤ π(L □ L) ≤ 78**. They give the exact rooted number **64 at 27 of the 64 roots**. The global conjecture, the exact square, and the Class-0 order-eight target remain open here. Kenter, Skipper and Troublefield reported 85 using a floating-point integer solver (see their footnote 3). [Kenter, Skipper and Troublefield, Table 3](https://arxiv.org/pdf/1905.08683)

The graph names and one-based vertex labels below follow Pulaj, Wood and Yerger. Their original graph is L₁. In Lean, a product vertex with published labels (i,j) is encoded as 8(i−1)+(j−1). [Published graph definitions](https://github.com/KenanWood/Bilevel-Programming-for-Pebbling-Numbers/blob/af7e35c4829a3b1cd78892152c9ba803b3003bd1/pebbling_number_bilevel.py#L17-L27)

## Verification status

- **Lean.** The all-root theorem gives 78 at every labelled root. Three roots also have the exact number 64 in Lean, namely (7,7), (3,7) and (7,3). The matching lower bound works everywhere. Put one pebble on each of the 63 vertices other than the root and the first move is impossible. [All-root theorem](lean/GrahamPebbling/AllRoots.lean) · [Lower bound at every root](lean/GrahamPebbling/Lower.lean)
- **Integer and rational certificates.** The standalone verifier gives the sharper root-by-root table, including all 27 exact roots. Some of those certificates use published theorems on smaller graph products. It checks the selected weights, splits, and leaves using integer or rational arithmetic. SciPy and HiGHS propose coefficients during discovery.
- **Counterexample search.** The tested 64-pebble placements yielded legal move sequences. The remaining 37 roots still admit unresolved cases. Sampling and finite search budgets give no conclusion about the existence of a counterexample.

### Round 2 kernel verification

The theorem `lemkeSquare_upper` states `(lemke1.cartesianProd lemke1).PebblingLe 78`. Lean transports the 21 representative bounds through independent permutations of the three interchangeable vertices and coordinate transpose. For 18 representatives, the proof uses weight covers and splits. At (2,2), (2,5) and (5,5), it also uses transfers between layers. Their proof trees have 1,804, 74 and 274 leaves, respectively. Every numerical leaf and every graph rule used for this all-root theorem is checked in Lean. [Representative weights](lean/GrahamPebbling/Orbits) · [Fiber proofs](lean/GrahamPebbling/Fibers) · [Symmetry](lean/GrahamPebbling/Symmetry.lean)

Lean also proves `lemke1_pebbling_le_8`. The checker represents a delivered pebble by a binary tree of moves. Its interval certificates verify that every placement of mass at least eight contains the starting pebbles of one such tree. [Factor checker](lean/GrahamPebbling/FactorCheck.lean) · [Factor theorem](lean/GrahamPebbling/FactorBound.lean)

Lean also proves the two-pebble guarantee whenever the mass plus the number of occupied sites exceeds 16, except within five explicit boxes at published root 2. At mass plus support at least 18, only the published 13-pebble placement survives. Using this classification, Lean proves a rooted bound of 16 for the Lemke prism at every vertex of one layer. It also proves the flat fiber-transfer inequality, path-weighted packet delivery and a rule for combining supplies from multiple sources. [Two-pebble theorem](lean/GrahamPebbling/FactorTwo.lean) · [Prism proof](lean/GrahamPebbling/Prism.lean) · [Fiber proofs](lean/GrahamPebbling/FiberTransfer.lean)

For every positive integer t, Lean verifies the exact number needed to deliver t pebbles to each root of the original eight-vertex factor. The threshold is **8t** at vertices 2 and 5 and **4t+4** at the six other vertices. In particular the two-pebble numbers are 16 and 12. For the lower bound, each delivered pebble has a disjoint set of starting pebbles. In the exhibited placement, every such set must spend four (or eight) from the same stack. For the upper bound, remove a cheap stack when possible and check the bounded remainders by move packets. [Exact all-t theorem](lean/GrahamPebbling/FactorSharp.lean) · [Ancestry lemma](lean/GrahamPebbling/Ancestry.lean)

### Root coverage

| Product | Root orbits checked | Orbits exact at 64 | Labelled roots exact at 64 |
|---|---:|---:|---:|
| L₁ □ L₁ | 21 | 7 | 27 / 64 |
| L₁ □ L₂ | 42 | 6 | 8 / 64 |
| L₁ □ L₃ | 24 | 4 | 8 / 64 |
| L₂ □ L₂ | 28 | 4 | 7 / 64 |
| L₂ □ L₃ | 28 | 2 | 4 / 64 |
| L₃ □ L₃ | 10 | 3 | 16 / 64 |
| **Total** | **153** | **26** | **70 / 384** |

All 17 representatives whose previous bound exceeded 64 now have a strictly smaller standalone bound. Three reached 64 in this round. The seven exact representatives of the original square are (1,7), (3,3), (3,4), (3,7), (4,4), (4,7) and (7,7). For (3,4), the verifier checks integer splits and replays 217 move sequences from the lower corners of boxes. In L₁ the vertices 4, 6 and 8 are interchangeable. The remaining 14 orbits cover 37 labelled roots. The largest certified upper bound is 78 at (2,2). Its integer/rational certificate contains 3,141 nodes. Every other labelled root has a standalone upper bound of at most 76. The table of [all 153 root bounds](search/root_bounds.tsv) identifies each representative, its multiplicity, its certificate and its remaining numerical gap to 64. Bounds in that table report this implementation's certificates. Some bounds for the five other products are weaker than the published product-wide bounds of 84 or 85.

### The remaining cases for 77

The only labelled root whose current upper bound exceeds 76 is (2,2). In a separate symmetric proof of 78 at that root, 780 arithmetic leaves initially exceeded 77. Checking smaller boxes eliminated 677 of those obligations. The retained proof has 14,032 arithmetic leaves. Exactly 103 still exceed the target of 77, and the complete proof verifies 78 at this root. Each remaining box describes a family of placements. [Replayable refinement](search/certificates/refinements/root9-upper78.json.gz)

## Why the certificates work

**Weight covers.** At a fixed root, a weight vector w is valid when every unsolvable C satisfies w·C ≤ Σw. A rooted subgraph of order h for which h pebbles always suffice gives a uniform weight of one on its nonroot vertices. Attach positive weights outside it so each new vertex can send a pair to a vertex of at least twice its weight. If the fringe has a pair, move it without decreasing the score. Each such move decreases the total number of pebbles. Once every fringe vertex has at most one pebble, excess score must come from the core. This argument also permits repeated use of the same parent. Positive integer combinations of valid weights are valid. If the combined weight on each nonroot vertex is at least d and the total weight is less than kd, then k pebbles suffice. [Weight Function Lemma](https://glennhurlbert.github.io/Papers/WFLGPpub.pdf)

The original exact-root Lean certificates use short cycles and trees. The all-root Lean proof also uses the Lemke factor and its prism as cores. For cycles of length at most five, the two paths around the cycle give integer inequalities implying the uniform core inequality. Some leaves use a weighted combination which covers individual coordinates unevenly. The verifier pays for the uncovered part using the upper endpoint of the coordinate's box and credits excess coverage using its lower endpoint. In symbols, for a combined weight w, scale d and a box l ≤ C ≤ h, a sufficient rejection test is

    Σw + Σ max(d−wᵥ,0)hᵥ < dk + Σ max(wᵥ−d,0)lᵥ.

[Weight and cover lemmas](lean/GrahamPebbling/WeightFunction.lean) · [Box proofs](lean/GrahamPebbling/Box.lean) · [Lean root (7,7)](lean/GrahamPebbling/Root54.lean) · [Lean root (3,7)](lean/GrahamPebbling/Root22.lean)

**Additional cores in the rational certificates.** The checker recognizes cliques, cycles of lengths three through five, and their Class-0 Cartesian products. Edge factors follow from Chung's clique theorem. It also recognizes the original Lemke graph times a clique under the published result. These inputs concern smaller graphs than the square. [Chung, Theorem 5](https://pesc.coppe.ufrj.br/~celina/cursos/cps845/Chung1989.pdf) · [Herscovici on cycle products](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.10080) · [Gao and Yin on Lemke products](https://www.sciencedirect.com/science/article/pii/S0012365X16302916)

The (4,4) certificate uses 120 integer-weighted rows. Some cores are a five-cycle or a complete bipartite graph times a seven-vertex subgraph of L₁. The checker exhausts placements separately at every vertex of that subgraph to verify both Class 0 and the two-pebbling property. The latter implies the odd two-pebbling hypothesis because each odd pile is occupied. The resulting bound of 64 covers all nine choices of row and column from {4,6,8}. This proof uses published product theorems in the standalone verifier. [Root (4,4) certificate](search/certificates/cover27.json) · [Herscovici, five-cycle products](https://doi.org/10.1016/j.disc.2025.114943) · [Feng and Kim, complete bipartite products](https://doi.org/10.1007/BF02880130)

A further core is a star rooted at its center times a rooted graph H of order h. The checker directly tests that h pebbles reach the chosen root of H and that a placement of P pebbles on q sites can deliver two there whenever P+q>2h. To see why the product core works, consider an unsolvable placement. In leaf fiber i let Pᵢ be its mass and qᵢ its support. Then Pᵢ+qᵢ ≤ 2h, since two pebbles at its target would solve the product. Moving all available pairs from every leaf to the center gives at least (Pᵢ−qᵢ)/2 ≥ Pᵢ−h pebbles from leaf i. If the total mass was at least h times the number of fibers, the center now contains at least h, which solves. Only the center-to-leaf edges of the star factor are required. [Rooted factor checks](search/rooted_factors.py)

**Fiber transfers.** Let s hold a stack and let the target be (x,y). Choose a solvable vector b on the first factor, rooted at x. In row i let Eᵢ count stock other than s, giving each pebble already at (i,y) weight eight and every other pebble weight one. At most max(8bᵢ−Eᵢ,0) supplemental pebbles anywhere in the row suffice to supply bᵢ at (i,y). Reserve the available target pebbles, then partition the rest into groups of eight. The factor is Class 0. Each supplement can be bought from s at cost wᵢ = 2 raised to the distance from the row of s to row i. The groups of starting pebbles are disjoint even when the routes overlap. Consequently every unsolvable configuration satisfies

    C(s) + Σ wᵢ min(Eᵢ,8bᵢ) ≤ Σ 8wᵢ bᵢ − 1.

Transposing coordinates supplies a second set of constraints. The checker verifies each selected b by searching legal moves on the eight-vertex factor. An unsolvable configuration has Eᵢ ≤ 8·2ᵈ−1, where d is the distance from row i to row x. Exceeding that bound pays for the whole remaining route.

The graph of min(E,T) is above its chord on any interval. Substitution of each rational chord gives a necessary linear inequality on a box. Each split exhausts the integer cases. At each leaf the verifier checks the integer combination of these constraints, weight rows and box bounds, using individual stack caps from distances. It can also replay a move sequence from the lower corner. [Independent fiber verifier](search/fiber_check.py) · [Certificate for (2,2)](search/certificates/fiber9.json)

Lean also proves that a star of any number of original Lemke layers has rooted pebbling number at most its order at every vertex of its center layer. If a leaf can deliver two to its target, the center gets one immediately. Otherwise a leaf either sends enough pairs to pay for its excess over eight or sends at least four. Two leaves of the latter kind supply eight to the center. With just one such leaf, keep it and use the 16-pebble prism bound after the other leaves send their pairs. This handles the exceptional root of the factor as well. [Formal star-of-Lemke proof](lean/GrahamPebbling/LemkeStar.lean)

The extended search can also give each row its own rooted weights. For a weight function with a parent of at least twice the weight at each positive nonroot vertex, the row delivers t when its score exceeds w(root)(t−1) plus the sum of its nonroot weights. At the six radius-two roots the exact factor threshold gives a second test. Four units of credit for every pebble at the target and one for each other pebble suffice once the row score reaches 4t+4. A directed path can also collect stock along its length, giving twice the credit at each step nearer its end. Unused rows can contribute several disjoint piles to the same transfer. The rational checker validates the chosen inequalities and the integer endpoints of every split. [Rooted energy](lean/GrahamPebbling/RootWeights.lean) · [Sharp row delivery](lean/GrahamPebbling/FactorSharp.lean) · [Search options](search/fiber_cover.py)

A full-product transfer can also reserve useful stock at selected vertices and purchase each shortfall from a single distant pile. The routes may overlap because their starting pebbles are disjoint. Several sites can each supply a prescribed number of pebbles at a meeting vertex, after which one route finishes at the target. The search option `--meet` checks these plans on shortest paths, pricing the individual contributions on each integer box. [Packet and meeting proofs](lean/GrahamPebbling/DirectTransfer.lean) · [Meeting search](search/meeting.py)

The 583-node certificate for (1,7) has 291 integer splits and 292 arithmetic leaves. It uses both distance-weighted fiber inequalities and the exact four-unit row credit. Transposition gives the same result for (7,1). [Root (1,7) certificate](search/certificates/fiber6.json)

The new exact result at (3,4) uses move sequences as extra cases when a weight relaxation still allows a placement. A move sequence certifies every placement containing the pebbles it consumes. Splitting on the requirements lets the checker reuse one sequence for an entire box. An exact integer arc solver supplies moves if shortest-path routing fails, and the verifier checks each move directly. [Root (3,4) certificate](search/certificates/branch19.json) · [Move extraction](search/trace.py)

## Which eight-vertex pairs suffice

The suggested reduction via Chung contains an extra hypothesis in the published theorem. Chung's Theorem 5 takes a complete graph as the other factor. An arbitrary other factor requires a separate argument. There is a direct reduction by edge inclusion: if a placement is solvable in a spanning subgraph, exactly the same moves work after adding edges. Lean proves this for Cartesian products and relates a covering family to the frozen target. [Chung's original theorem](https://pesc.coppe.ufrj.br/~celina/cursos/cps845/Chung1989.pdf) · [Formal reduction](lean/GrahamPebbling/Spanning.lean)

The C++ enumeration read all **11,117** connected unlabelled eight-vertex graphs from McKay's catalogue. It found **4,494 Class-0 graphs and 53 edge-minimal Class-0 graphs**. Thus **1,431 unordered pairs** suffice for an unconditional order-eight Class-0 search, before applying any other product theorem. The finite enumeration and relabelling coverage are computational; the Lean reduction is conditional on its stated spanning-family hypothesis. [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [53 representatives](search/minimal8.g6)

For an unclassified graph, the search enumerates all size-eight placements at each root or rejects by diameter. The exact solver explores legal moves and memoizes states, with total mass strictly decreasing. Spanning copies of earlier minimal graphs certify supergraphs. On the Class-0 graphs it also checked two-pebbling at the exact mass 16−q+j for support q, using j=1,2,3 as needed. Extra pebbles can be removed while keeping the same support. Exactly **22 graphs fail at j=1**, all 22 have an obstruction at j=2, and none has one at j=3. The 22 graph6 strings agree as a set with the published line numbers. Three also occur in the Class-0 minimal list. [22 representatives](search/lemke8.g6) · [Published enumeration](https://cusack.hope.edu/Papers/Graph%20Pebbling%20Algorithms.pdf) · [Researchers' data](https://algoraph.hope.edu/?page=data)

The proposed unconditional 13-pebble two-delivery rule also fails. Put nine pebbles at vertex 5 and one each at 4, 6, 7 and 8. Two cannot reach vertex 2. Lean verifies the published example by a potential bound and integral balances on the ten distance-reducing arcs. [Lean obstruction](lean/GrahamPebbling/Obstruction.lean) · [Published configurations](https://cusack.hope.edu/Papers/DoppelgangersFinalPublishedVersion.pdf)

## Counterexample searches

- **Exhaustive large-stack range.** On all six minimal products, every 64-pebble placement with a stack of at least **46** can reach every root. Distances at most five cost at most 32. For distance six the program verifies that every vertex is on a geodesic and canonicalizes the two directed factor intervals before reusing a result. For stack 64−k it enumerates the remaining k pebbles with exact integer capacity pruning. The completed range is k=1 through 18, with k=0 immediate. This carries over under spanning edge inclusion to every pair of the 22 order-eight Lemke graphs. The range has no restriction on support size. The published bilevel result instead places a limit of four on the number of occupied vertices. [Stack census](search/stack.cpp) · [Pulaj, Wood and Yerger](https://arxiv.org/abs/2411.19314)
- **How a stack pays for a placement.** On an s-to-m geodesic, an auxiliary pebble at u saves 2 raised to dist(s,u) units of source stock, up to the price of one delivery at m. Multiple independent deliveries can meet there. The C++ search also combines offers recursively: two offers at a child buy one at its parent, and any missing offer can be purchased from the source. Every accepted combination has an integral move interpretation. Randomness chooses which valid combinations to try. A failed trial leaves the placement unresolved. There were zero unresolved placements in the reported range. Lean proves the packet and disjoint-supply rules; the census itself runs in C++. [Lean packet rules](lean/GrahamPebbling/Packets.lean)
- **High-support and mixed placements.** A seeded sweep tried 1,152 placements on the six minimal products and 4,089 on twelve larger products. These included L₁ times an order-n graph and its square for every n from 9 through 14. The larger factors are complete doppelganger extensions of the degree-four endpoint of the published maximal order-eight Lemke graph. Their pebbling number equals their order. Every tested placement had the conjectured product mass; all reached the requested root by legal moves. The larger products were sampled, and this search supplies no exhaustive classification at orders 9–14. [Search and replay](search/hunt.py) · [Doppelganger family, Theorem 4](https://cusack.hope.edu/Papers/DoppelgangersFinalPublishedVersion.pdf)

## Reproduction

Run from this repository with Lean 4.34.0. Python certificate verification uses the standard library. The generator additionally uses NumPy and SciPy. Run the checkers with ordinary Python assertions enabled.

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build && lake env lean GrahamPebbling/Verify.lean && lake env leanchecker GrahamPebbling.Solution)
python3 search/verify_results.py
```

To continue a flat-fiber search at a smaller target, `search/refine_parallel.py` divides the existing proof into independent branches. It saves checked branches in the specified checkpoint directory. If the node limit leaves a branch unresolved, the output retains the old proof for that branch and reports the resulting verified upper bound.

The following standalone command replays the complete (2,2) refinement and counts the leaves that still exceed 77.

```sh
python3 search/fiber_check.py search/certificates/refinements/root9-upper78.json.gz --target 77
```

The numerical verifier checks all 153 orbit representatives, independently rechecks the 21 integer inputs used for the all-root Lean proof, replays the bottleneck placement and compares its output against the retained root table. For discovery, `core_cover.py --bank` saves weight rows and `fiber_cover.py --price` prices new tree extensions during a search. The optional `--detours` also explores longer routes. The following commands regenerate the representative proofs and the two original exact-root proofs.

```sh
python3 search/export_square.py
python3 search/export_root.py search/certificates/lean54.json lean/GrahamPebbling/Root54.lean
python3 search/export_root.py search/certificates/lean22.json lean/GrahamPebbling/Root22.lean
```

To reproduce the graph classification and the large-stack range, use the graph6 file whose SHA-256 is `0002354f1ab3344a2706626a037ad15367bf23a2163aa68f552c3a169ca9a036`.

```sh
mkdir -p lean/.lake
curl -fsSL https://users.cecs.anu.edu.au/~bdm/data/graph8c.g6 -o lean/.lake/graph8c.g6
clang++ -O3 -std=c++17 search/minimal.cpp -o lean/.lake/minimal
lean/.lake/minimal lean/.lake/graph8c.g6 > lean/.lake/minimal8.g6
lean/.lake/minimal lean/.lake/graph8c.g6 --lemke > lean/.lake/lemke8.g6
cmp lean/.lake/minimal8.g6 search/minimal8.g6
cmp lean/.lake/lemke8.g6 search/lemke8.g6
clang++ -O3 -std=c++17 search/stack.cpp -o lean/.lake/stack
for k in $(seq 1 18); do lean/.lake/stack "$k"; done
python3 search/hunt.py
python3 search/hunt.py --larger
```

A concrete barrier for linear weights alone is the (2,2) root. One weight-bank optimizer admits 85 pebbles, including 41 at (5,5) and singletons on 44 other sites. The [complete placement and a legal move trace](search/bottleneck.json) are retained. The supplemental-row plan (1,0,0,0,2,0,1,0) needs only 24 of the 41 stack pebbles. A second relaxation admitted 84 pebbles, including 49 at (5,5). Removing 20 from that pile gave a concrete 64-pebble test. The retained trace reaches (2,2) in 19 legal moves. A feasible placement of a relaxation is therefore insufficient evidence for a disproof. A size-64 counterexample in the original square must now fall into one of three groups. At nine unresolved roots every vertex is within four steps, so every pile has at most 15 pebbles. At 24 roots the analogous cap is 31. The other four roots are the ordered pairs from {2,5} × {2,5}; the stack census caps their piles at 45. These counts exhaust the remaining 37 labelled roots.
