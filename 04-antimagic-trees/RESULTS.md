# Antimagic and edge-graceful trees with few degree-two vertices

## Round 7 all orders

Every tree of order at least three with at most four degree-two vertices is antimagic. In a valid labeling, the edges use the integers from one through the number of edges exactly once, and all vertex sums are different. Lean checks this result against the frozen target. [Public theorem](lean/AntimagicTrees/Solution.lean)

For even orders from 12 onward, a tree with exactly four degree-two vertices has a leaf attached to a branching vertex. Otherwise each leaf needs a different degree-two parent, giving at most four leaves. The degree sum then bounds the order by ten. At order ten, equality forces two degree-three branches and four pendant sites. Its direct labeling gives the branch-to-branch edge label 8, the four branch-to-site edges 5, 6, 7 and 9, and the corresponding leaf edges 1, 2, 3 and 4. [Counting proof](lean/AntimagicTrees/FourEvenLeaves.lean) · [Order-ten proof](lean/AntimagicTrees/FourTenDoubleStar.lean)

For a leaf on a branch, the proof deletes the leaf and roots the smaller odd tree at its former neighbor. A degree-three support becomes a root with two children, leaving four ordinary unary sites. The generalized layout covers eleven additional profiles whose regular widths are all two. Two of those profiles use a four-cycle for the large-order construction. A three-site chain sharing its regular parent with a singleton uses the cut-and-swap theorem. The four-site chain also uses that theorem at reduced orders 13 and 19. In the other profiles, the support receives residue zero, so restoring its leaf with the largest label gives an antimagic labeling. [Even-order proof](lean/AntimagicTrees/FourEvenSupport.lean) · [Chain cuts](lean/AntimagicTrees/FourExceptionalCut.lean) · [Profile checks](experiments/round7_even_profiles.log)

The structural replay covered every even-order tree with exactly four sites from order 10 through 16 and the cubic pendant-site family through order 262. Lean proves the classification for arbitrary order. The final build passed 129 jobs, the audit verified 997 public declarations, and the independent kernel check passed. [Structural replay](experiments/round7_even_dispatch.log) · [Build](experiments/round7_all_build.log) · [Audit](experiments/round7_all_axioms.log) · [Kernel check](experiments/round7_all_kernel.log)

## Round 7 all odd orders

Every odd-order tree with at most four degree-two vertices is edge-graceful. Lean checks the statement against the frozen target. For exactly four sites at orders 11 through 55, it also proves that a branching vertex receives residue zero. The proof covers all 10,893 normalized configurations in that interval. Existing signed rows and complementary packets supplied 10,369 full assignments. A modular search supplied the other 524, sometimes using a four-cycle. Every assignment is checked against its physical slots and the full label permutation. Orders through nine use the earlier small-order theorem. [Odd-order export](lean/AntimagicTrees/Solution.lean) · [Small certificates](lean/AntimagicTrees/FourSmallRows) · [Coverage counts](experiments/round7_small_coverage.log)

The build passed 116 jobs. The axiom audit verified 919 public declarations and the independent kernel check passed. [Build](experiments/round7_odd_build.log) · [Audit](experiments/round7_odd_axioms.log) · [Kernel check](experiments/round7_odd_kernel.log)

## Round 7 large odd orders

For every odd order from 57 onward, every tree with at most four degree-two vertices is edge-graceful. When there are exactly four, a branching vertex can receive residue zero. The proof carries distinct regular-parent identities through extraction, checks canonical site renamings, and assigns each row block by its position. The spare blocks may share a physical vertex. The remaining slots have enough disjoint zero-sum triples by the large-order packing theorem. [Large odd theorem](lean/AntimagicTrees/FourLargeOdd.lean) · [Public export](lean/AntimagicTrees/Solution.lean)

All 90 build jobs passed. The audit covered 821 public declarations and found only the three standard Lean axioms. The independent kernel check passed. [Build](experiments/round7_build.log) · [Axiom audit](experiments/round7_axioms.log) · [Kernel check](experiments/round7_kernel_recheck.log)

## Round 6 abstract profiles and the branching-root obstruction

The strengthening that requires a zero residue at a branching vertex for every large odd tree with **at most four** degree-two vertices is false. Lean checks a 57-vertex star with one subdivided edge. Its center is the only branch. Under any edge bijection, all edge labels sum to 1596, a multiple of 57. The center misses exactly one edge, whose label lies between 1 and 56, so its sum has nonzero residue. The ordinary edge-graceful theorem for this particular tree already follows from Round 1. [Counterexample](lean/AntimagicTrees/FourRootObstruction.lean)

With **exactly four** sites, fixing an arbitrary branch root can also defeat the two-swap construction. Consider a two-child regular parent that starts one chain of length three and one singleton chain. Write the incoming labels along the long chain as a, b, c and that of the singleton as d. Nonadjacency forces the swaps a with c and b with d. Modulo the odd order, the first two unary sums give a+b=c and b+c=d. The regular parent's sum gives a+d=0. Together these imply 2c=0 and hence c=0, which is unavailable as an edge label. This obstruction holds for every palette. [Modular proof](lean/AntimagicTrees/FourRootObstruction.lean)

Lean proves that a branching vertex adjacent to a site can be chosen as the root for exactly four sites. The named parent map records unary links and regular parent identities. The regular width at a parent with k pinned heads reduces to a representative between k and k+3, with an even number of slots discarded. The Python enumeration realizes 137 normalized profiles on trees of odd order at least 57. Recording whether another odd regular vertex exists gives 211 realizable combinations. After choosing a branching parent as root, 126 normalized profiles remain. [Extraction](lean/AntimagicTrees/FourProfileExtraction.lean) · [Enumeration](experiments/round6_abstract_profiles.py) · [Counts](experiments/round6_abstract_profiles.log)

The kernel checks an initial-segment core for every normalized grouping in that last class, once with two spare pairs and once with two spare triples. Each check covers the signed-label permutation, swap equations, parent pins, block capacities and residual widths. A separate theorem permits assigning several regular blocks to the same tree vertex. Python installs the rows in 504 actual trees or rooted configurations, checking all edge labels, all residues, both swaps and zero at the branch. For every odd tree with exactly four sites, Lean extracts its named chains and proves that the resulting canonical profile has both rows. The remaining Lean gap is transporting the canonical row back to those named vertices and proving that the combined blocks fit their capacities. The three requested universal exports remain open. [Tree-to-profile theorem](lean/AntimagicTrees/FourTreeProfiles.lean) · [Canonical coverage](lean/AntimagicTrees/FourProfileCoverage.lean) · [Rows](lean/AntimagicTrees/FourProfileRows.lean) · [Placement theorem](lean/AntimagicTrees/FourProfilePlacement.lean) · [Replay](experiments/round6_profile_replay.py) · [Replay log](experiments/round6_profile_replay.log)

The remaining even degree-three support case occurs at arbitrarily large orders. Give each vertex on a path of b branching vertices enough leaves to reach degree three, then subdivide one pendant edge at each of the first four branches. The result has 2b+6 vertices. Each site has a leaf and a degree-three neighbor. Rooting at one site makes the child of every other site a leaf, so the cut degree inequality fails. Python checks the existing dispatch at each even order from 14 to 262. The general degree-three support extension still needs a proof. [Family and dispatcher](experiments/round6_even_structural.py) · [Results](experiments/round6_even_structural.log)

The build passed all 86 jobs. The axiom audit covered 793 public declarations and found only the three standard Lean axioms. The independent kernel check of `AntimagicTrees.Solution` exited successfully. [Build](experiments/round6_build.log) · [Axiom audit](experiments/round6_axioms.log) · [Kernel check](experiments/round6_kernel_recheck.log)

## Round 5 packing results

For **every odd order from 57 onward**, reserving the initial indices from 1 through `e` leaves exactly enough indices for a maximum packing of `⌊(⌊q/2⌋−e)/3⌋` disjoint triples, for every `2 ≤ e ≤ 9`. Lean proves this by checking finite certificates through order 173 and using Langford templates from order 175 onward. The twelve new templates cover defects 8, 9 and 10 in every residue class modulo four. When a hooked sequence overshoots the last index `K`, it leaves `K` empty. Replacing `K+1` with `K` changes the sign of that residue modulo `2K+1` and preserves the triple. The theorem `gracefulAt_of_large_initial_core` therefore requires only a valid initial core and its placement into the tree. It derives both triple supply and the residual demand bound. [Packing and installation](lean/AntimagicTrees/FourIntervalPacking.lean) · [Finite certificates](lean/AntimagicTrees/FourIntervalCertificates.lean) · [Langford families](lean/AntimagicTrees/LangfordFamilies.lean)

For `3 ≤ e ≤ 9`, exhaustive Python search found **51** feasible-size pairs of order and core size below 175 for which the initial segment leaves fewer triples than the counting bound. The last is `q=55, e=9`. Lean checks witnesses for the positive cases and independently proves that every unit fails at `q=27, e=9` and `q=15, e=4`. At order 27 the four remaining indices are 10, 11, 12 and 13. The sum of any two exceeds 13 and the sum of any three exceeds 27. Unit multiplication is reversible and preserves signed zero sums in both directions, so the maximum packing size is invariant. [Finite search](experiments/generate_round5_interval_packing.py) · [Lean obstruction and scaling proofs](lean/AntimagicTrees/FourPackingObstruction.lean)

At order 17, four of the fifteen five-pair integer rows (zero-based indices 58, 60, 95 and 96) admit no same-shape witness on any palette leaving a full triple, even when the signed labels and swap partners are solved afresh. This is a constraint on those row shapes. The Round 4 census has labelings for all qualifying order-17 trees.

For the seven-branch example at order 27, Python checked all seven branch roots, all admissible prefix widths up to nine pairs, and all 24 renamings of the four sites. None of the original 109 row shapes fits. The separate Round 4 row on indices 5 through 13 gives a complete labeling. Lean now proves `GracefulAt` for every numbering of this rooted child pattern. The general odd theorem still requires a structural choice of root and core as well as compatible packings at the exceptional orders. The general even theorem still requires an exhaustive extension or cut argument. Neither global target has been exported. [Structural check](experiments/round5_packing_check.py) · [Order-27 labeling proof](lean/AntimagicTrees/FourPackingObstruction.lean)

The build completed all 79 jobs, the axiom inventory reported only `propext`, `Classical.choice` and `Quot.sound`, and the independent kernel recheck of `AntimagicTrees.Solution` passed. The even-order replay reproduced all 4,432 cases through order 16. [Build](experiments/round5_build.log) · [Axiom inventory](experiments/round5_axioms.log) · [Kernel recheck](experiments/round5_kernel_recheck.log) · [Even census](experiments/round5_even_replay.log)

## Round 4 partial results

Lean proves both bounds for **every tree through order nine**. It also proves antimagicness at every order for a tree with at most one branching vertex and at most four degree-two vertices. The unrestricted exports `Solution.odd_four` and `Solution.all_four` are open. [Bounded theorems and exports](lean/AntimagicTrees/Solution.lean) · [Odd small orders](lean/AntimagicTrees/FourNine.lean) · [Even small orders and the one-branch theorem](lean/AntimagicTrees/FourEvenSmall.lean)

| Lean result | What it establishes |
|---|---|
| `four_nonadjacent_pairs` | The four degree-two vertices of any tree can be partitioned into two nonadjacent pairs. The degree bound rules out a three-neighbor star and acyclicity rules out a triangle. [Proof](lean/AntimagicTrees/FourSwapTable.lean) |
| `gracefulAt_of_signed_core` | A checked row, a matching rooted placement, and enough disjoint triples on unused indices give an edge-graceful labeling with residue zero at the root. A block can have several marked children and its owner can itself be a marked child. The indices of the core can be any distinct positive indices below half the modulus. [Construction](lean/AntimagicTrees/FourSwapTable.lean) · [Checked rows](lean/AntimagicTrees/FourSwapRows.lean) |
| `four_chains_at_even_root` | If all four unary chains start at the root, its width is at least four, and every regular child block has even width, a core on the four lowest pairs suffices at every odd order of at least nine. The structural proof checks every possible parent assignment for the four named sites. [Structure and installation](lean/AntimagicTrees/FourNine.lean) · [Signed rows](lean/AntimagicTrees/FourNineRows.lean) |
| `all_four_one_branch` | All trees of order at least three with at most four degree-two vertices and at most one vertex of degree greater than two are antimagic. In an even spider of order at least ten, the center has at least five arms. One unsubdivided arm supplies the leaf for the extension. [Odd and even extensions](lean/AntimagicTrees/FourSpider.lean) · [All orders](lean/AntimagicTrees/FourEvenSmall.lean) |

### Finite replay

The odd census covers all **10,385** isomorphism classes with exactly four degree-two vertices through order 17. The fixed table contains 108 integer rows and one row specific to modulus 11. Each consumes three to eight pairs. Replay checks a complete edge bijection, all vertex residues, the zero at the branching root, and both swaps on each of 10,384 trees. The common-neighbor theorem covers the order-nine subdivided star. [Verifier](experiments/round4_two_swaps_table.py) · [Rows](experiments/round4_two_swaps_rows.json) · [Counts](experiments/round4_odd_table.log)

The even census covers all **4,432** isomorphism classes with exactly four degree-two vertices through order 16. Testing the Round 3 hypotheses in order assigns 2,284 trees to `even_four_between_branches`, 10 to `even_four_center_leaf`, and 1,691 more to `even_cut_and_swap`. Of the remaining 447, deleting a leaf and extending a checked odd labeling handles 363 by four-site swaps and 80 by three-site cycles. Replay checks the extended labels and every vertex sum. The six-vertex path and three order-twelve trees have direct certificates with kernel-checked proofs for arbitrary vertex numbering. The bounded Lean theorem independently covers every six- and eight-vertex tree under the degree-two bound. [Even dispatch](experiments/round4_even_table.py) · [Counts](experiments/round4_even_table.log) · [Direct certificates](experiments/round4_even_direct.json) · [Kernel proofs](lean/AntimagicTrees/FourSwapRows.lean)

### Obstruction beyond the census

At order 27, take seven degree-four vertices on a path, add leaves to achieve those degrees, then subdivide one pendant edge at each of the first, third, fifth, and seventh branch vertices. For every branch root, exhausting all prefix widths under the nine-pair limit gives no feasible packing when the core uses the lowest `e` indices. This tests every allocation with zero-sum filling of the residual child slots. The same tree admits two swaps with core indices 5 through 13, a complementary triple on indices 1, 2, 3, and a spare pair on index 4. Lean checks the new row's arithmetic and Python checks the complete labeling. [Reproducer](experiments/round4_packing_gap.py) · [Labeling result](experiments/round4_packing_gap.log) · [Explicit row](experiments/round4_order27_row.json)

For the universal odd theorem, an arbitrary tree still needs a proved choice of root, compatible row, and disjoint residual triples. The even theorem additionally needs a structural proof that a cut, a leaf extension, or another construction applies outside the finite census. All experimental counts above are counts of unlabeled trees at the stated orders. The build and kernel recheck passed. The inventory checked 725 public declarations and found only the three standard Lean axioms. [Build](experiments/round4_build.log) · [Axiom inventory](experiments/round4_axioms.log) · [Kernel recheck](experiments/round4_kernel_recheck.log)

## Round 3 partial results

The universal exports `Solution.odd_four` and `Solution.all_four` remain open. The largest new unconditional family is every odd-order tree whose four degree-two vertices form a path. The proof permits arbitrary branches elsewhere in the tree. The original five targets and all Round 2 exports remain available. [Solution](lean/AntimagicTrees/Solution.lean)

| Lean result | Scope |
|---|---|
| `choose_four_root` | Every tree with exactly four degree-two vertices admits a degree-two root with three unary sites. One of those sites is adjacent to neither of the other two. [Proof](lean/AntimagicTrees/FourRootShape.lean) |
| `odd_four_induced_chain` | Every odd tree whose four degree-two vertices form a path is edge-graceful. An even-degree branch exists by the degree sum. Rooting there, or at the first site's parent if that parent has degree four, leaves a spare pair. This accommodates a hooked defect-four Langford sequence. [Root selection](lean/AntimagicTrees/FourChainCase.lean) · [Packing and labeling](lean/AntimagicTrees/FourChain.lean) |
| `four_root_move` | The root has two children. Site a is its child, site b is either another child of the root or the child of a, and site c has a separate parent with three or at least five children. The root joins the permutation and the zero residue moves to c. [Proof](lean/AntimagicTrees/FourRootMove.lean) |
| `four_paired_arms` | At odd order at least thirteen, two arms begin at the same parent with two consecutive unary sites each. The parent and one other regular vertex each have three or at least five child slots. The zero residue stays at the root. An explicit order-eleven theorem covers the smallest member of the Round 2 obstruction family. Together these prove that entire family in Lean. [Uniform proof](lean/AntimagicTrees/FourPairedArms.lean) · [Order eleven](lean/AntimagicTrees/FourArmEleven.lean) |
| `four_independent_pair_slots` | Four independent unary sites each reserve two slots at their parent. Shared parents are allowed when those reservations fit and leave zero or at least two slots. Two triples from the existing full packing supply two independent swaps. This works at every feasible odd order. [Proof](lean/AntimagicTrees/FourIndependent.lean) |

### Census and remaining gap

The deterministic block search verified all edge labels and vertex sums on **10,385 odd** and **4,432 even** nonisomorphic trees with exactly four degree-two vertices in the original order range. It used no random labeling fallback. At odd order, 9,745 used a three-site permutation, 344 moved an additional regular vertex, and 296 used a branching root. At even order, 4,429 used a permutation of unary sites, two moved an additional regular vertex, and the six-vertex path used edge labels 1, 2, 3, 5, 4 in path order. [Search and independent verification](experiments/round3_census.py) · [Order-by-order counts](experiments/round3_census.log)

A separate test kept the branch root fixed and used two disjoint swaps of the four unary sites. This gave an edge-graceful labeling for **10,384 of 10,385** odd trees. The exception is the order-nine star with each edge subdivided once, already covered by `odd_four_common_neighbor`. Direct testing of the individual Lean hypotheses matched **3,068 of 10,385** odd trees. The other **7,317** had checked finite labelings and no matching family in that test. [Two-swap test](experiments/round3_branch_swaps.log) · [Lean hypothesis counts and example trees](experiments/round3_odd_families.log)

A local permutation can force two different edges to receive the same label when completed at the neighboring parent. In the root-moving construction the isolated site c has incoming label C and outgoing label −C because its total must be zero. If its parent is fixed and has exactly two children, the sibling of c must also have incoming label −C. The two edges are distinct. The theorem's three-slot reservation resolves this when the parent's residual capacity can be filled. A construction that covers all remaining parent capacities and placements at arbitrary order is still missing. The even-order leaf extension also requires control of the zero residue on the smaller tree.

### Round 3 verification

The build completed without warnings. The generated inventory audited 608 public declarations, with dependencies limited to `propext`, `Classical.choice` and `Quot.sound`. The kernel recheck of `AntimagicTrees.Solution` exited successfully. [Build](experiments/round3_build.log) · [Axioms](experiments/round3_axioms.log) · [Kernel recheck](experiments/round3_kernel_recheck.log)

## Round 2 partial results

Both requested universal predicates are defined. The outstanding assertions are that every odd tree of positive order with at most four degree-two vertices is edge-graceful, and that every tree of order at least three with at most four degree-two vertices is antimagic. The five Round 1 exports cover the cases with fewer than four. The remaining exactly-four cases prevent the first checkpoint. The five-site and unbounded-count missions were gated on that checkpoint. [Target statements](lean/AntimagicTrees/ExtendedTargets.lean#L5) · [Solution exports](lean/AntimagicTrees/Solution.lean#L7)

### Proved in Lean

| Family | Conclusion | Export |
|---|---|---|
| Every odd-order tree with exactly four degree-two vertices all adjacent to the same vertex | Edge-graceful, hence antimagic | [Solution.odd_four_common_neighbor](lean/AntimagicTrees/Solution.lean#L17) |
| Every even-order tree with exactly four degree-two vertices, at least one of which has two neighbors of degree at least three | Antimagic, with no condition on where the other three sites lie | [Solution.even_four_between_branches](lean/AntimagicTrees/Solution.lean#L21) |
| Every even-order tree with exactly four degree-two vertices adjacent to a common vertex of degree five or at least seven, where that common vertex also has a leaf neighbor | Antimagic | [Solution.even_four_center_leaf](lean/AntimagicTrees/Solution.lean#L26) |

The more general rooted results have the following exact hypotheses. A unary site has one child in the given rooting. [Exports](lean/AntimagicTrees/Solution.lean#L31)

- At odd order, let the four unary sites be distinct nonroot vertices in two sibling pairs. At each parent, remove two child slots for each pair it supplies. The number that remains must be nonnegative and different from one. Then the tree has an edge-graceful labeling with root residue zero. When the four sites share the root as parent, the direct construction covers every root degree except five. [Two sibling pairs](lean/AntimagicTrees/FourCycle.lean#L57) · [Common root](lean/AntimagicTrees/FourAtCenter.lean#L34)
- At odd order, suppose the root has two children, the three unary sites are distinct nonroot siblings, and their parent is distinct from the root and has four children. Then the tree has an edge-graceful labeling with root residue zero. This supplies the missing degree-five case by rooting at one of the four original degree-two sites. The spare label pair at the root pays for the hole in the defect-six Langford construction. Lean checks finite packing certificates for odd orders 13 through 131 and uses the existing Langford theorem from order 133. [Three siblings](lean/AntimagicTrees/ThreeSiblings.lean#L28) · [Finite certificates](lean/AntimagicTrees/ThreeSiblingSupply.lean#L15) · [Combination](lean/AntimagicTrees/FourAtCenter.lean#L58)
- At odd order, suppose four consecutive nonroot vertices form a downward chain of unary sites, the parent of the first is outside the chain, and all other vertices have even child counts. Then the tree has an edge-graceful labeling with root residue zero. Modulo the order, the five successive edge labels are $(3,-1,2,1,-2)$. The four unary vertex sums are $(2,1,3,-1)$, a permutation of their incoming labels. [Four-site chain](lean/AntimagicTrees/FourChain.lean#L7)
- At even order $q+1$, suppose exactly three nonroot sites have one child, all other child counts differ from one, and one of the three sites has child $z$. The other two sites must be nonadjacent and different from $z$. The root degree must differ from $\deg(z)+1$. At $q=11$, if the other two sites share an even-capacity parent, that parent must have at least four children or be distinct from a root with two children. These conditions imply antimagic. Choosing a degree-two root absorbs the fourth site. At order twelve the spare root pair or a different choice of maximum edge settles the branch-to-branch theorem above. [Maximum-edge construction](lean/AntimagicTrees/EvenForest.lean#L7) · [Spare pair](lean/AntimagicTrees/ForestFill.lean#L21) · [Order-twelve argument](lean/AntimagicTrees/FourEven.lean#L37)

### Census and the obstruction to a universal three-site cycle

The Python census checked a full edge-label bijection and the required vertex sums for **14,817** nonisomorphic trees with exactly four degree-two vertices. This includes 10,385 odd trees through order 17 and 4,432 even trees through order 16. The enumeration uses leaf addition, canonical center encodings and an independent total free-tree count at each order. Orders 1 through 5 have zero qualifying trees. [Census code](experiments/round2_census.py) · [Rows with induced-edge counts and first cycle misses](experiments/round2_census.jsonl) · [Label verifier](experiments/tree_census.py)

The cycle column counts witnesses from exchanging the three unary residues while fixing the other ordinary residues. For even orders it uses a branching root, the maximum label on a unary site's outgoing edge to a non-site, and the reflection degree condition. The fallback column counts trees requiring a separate labeling search under these rules. The final column counts trees matching a proved family by direct inspection of its hypotheses. That column overlaps both witness columns. The census and hypothesis matching were performed in Python.

| Order | Trees checked | Three-site cycle | Fallback witness | Matched Lean family |
|---:|---:|---:|---:|---:|
| 6 | 1 | 0 | 1 | 0 |
| 7 | 0 | 0 | 0 | 0 |
| 8 | 4 | 3 | 1 | 3 |
| 9 | 5 | 3 | 2 | 2 |
| 10 | 22 | 19 | 3 | 18 |
| 11 | 38 | 31 | 7 | 8 |
| 12 | 114 | 105 | 9 | 89 |
| 13 | 250 | 221 | 29 | 38 |
| 14 | 644 | 613 | 31 | 571 |
| 15 | 1495 | 1377 | 118 | 180 |
| 16 | 3647 | 3533 | 114 | 3304 |
| 17 | 8597 | 8113 | 484 | 854 |

There are arbitrarily large odd orders where the proposed cycle at a degree-two root cannot work. Begin with a degree-three vertex $p$, attach two paths of three edges each ending in a leaf, and attach one more neighbor with any odd number $h\ge 3$ of leaf children. The order is $8+h$. The four degree-two sites occur in two disjoint adjacent pairs. Rooting at any of the sites leaves the other pair intact, with first site incident to $p$, and leaves one isolated site in the root's arm.

Write $A,B$ for the incoming labels of the intact pair, in order, and $C$ for the isolated site's incoming label. All are nonzero modulo the order. In a three-site cycle the sum $A+B$ at the first site must be $C$, since it differs from both $A$ and $B$. The isolated site must consequently attain residue $B$, so its outgoing label is $B-C=-A$. The regular vertex $p$ has exactly two children and must have zero child-block sum. Its other child edge also needs label $-A$. These are distinct edges. This rules out that cycle throughout the family. The census found edge-graceful witnesses at orders 11, 13, 15 and 17. A general construction covering the remaining odd and even shapes is still missing.

There is a direct edge-graceful labeling of this particular obstruction family. For odd order $n≥13$, label the three edges leaving $p$ by $1,4,n-5$, with the third going to the neighbor that has $h$ leaves. Continue the first short path with $3,n-6$ and the second with $n-3,6$. Use all remaining labels on the $h$ leaves in any order. The seven prescribed labels are distinct and sum to $3n$. All labels together sum to $n(n-1)/2$, also divisible by $n$, so the remaining labels sum to zero modulo $n$. The root residue is zero, the four degree-two residues are $4,n-3,1,3$ in path order, and the neighbor with $h$ leaves has residue $n-5$. Each leaf keeps its incoming label. These residues use every class exactly once. At $n=11$, give the root edges labels $2,8,9$, continue the first path with $7,3$ and the second with $10,1$, and use $4,6,5$ on the remaining three leaves. This family calculation is a mathematical construction outside the Lean exports.

### Round 2 verification

The library was built in a fresh project-local copy with no initial Lake cache. Lean printed the axiom dependencies of 596 public project declarations, including generated recursors, projections and equation lemmas. The only permitted dependencies were `propext`, `Classical.choice` and `Quot.sound`. The separate kernel recheck of `AntimagicTrees.Solution` exited with code zero. The five Round 1 theorems remain exported with their original statements. Neither protected source file changed. Literature priority for these restricted results has not been assessed. [Fresh build](experiments/round2_build.log) · [Public declarations and their axioms](experiments/round2_axioms.log) · [Kernel recheck](experiments/round2_kernel_recheck.log)

## Round 1 results

An edge label is an integer from 1 to the number of edges, used exactly once. Add up the labels meeting each vertex. An antimagic labeling gives different totals at every vertex. An edge-graceful labeling gives different remainders even after division by the number of vertices.

| Exact predicate in the original Targets.lean | Lean declaration in AntimagicTrees.Solution | Verdict |
|---|---|---|
| Target_Meng2026_OddAtMostTwoDeg2 | meng_odd | Proved for every odd order, including 1 |
| Target_OddTrees_AtMostThreeDeg2 | odd_three | Proved for every odd order, including 1 |
| Target_EvenTrees_AtMostTwoDeg2 | even_two | Proved for every even order from 4 |
| Target_AllTrees_AtMostTwoDeg2 | all_two | Proved for every order from 3 |
| Target_AllTrees_AtMostThreeDeg2 | all_three | Proved for every order from 3 |

The exactly-three odd-order statement appears in a preprint posted on 3 September 2026 by Zijian Zeng. Zeng describes rooting at one of the three sites so the other two are nonadjacent and treating their two-child common parent explicitly. The Lean proof here derives the result from the frozen definitions. Literature priority for the even-order result has not been established. [Meng’s preprint](https://arxiv.org/abs/2608.23881) · [Zeng’s preprint](https://doi.org/10.2139/ssrn.7387319)

Liang, Wong and Zhu give the earlier at-most-one result and related sufficient conditions. Meng also lists a broader odd-order manuscript in preparation and says its general proof is being revised. [Liang, Wong and Zhu](https://www.sciencedirect.com/science/article/pii/S0012365X14001617) · [Meng’s project record](https://lsmeng.github.io/ai-for-math.html)

## Proof

### Turn an edge labeling into child blocks

Root the tree at a vertex r. Each other vertex v chooses an adjacent vertex at distance one less from r as its parent. Shortest walks give such a neighbor. The resulting parent edges are distinct, since an edge cannot point toward smaller distance in both directions. There are exactly n−1 of them, so they exhaust the tree's n−1 edges. Every edge therefore joins a parent and child, which also proves uniqueness of the neighbor closer to the root.

Give r label 0 and each other vertex the label of its incoming edge. This is a bijection g onto 0,…,n−1. The sum of incident edge labels is exactly g(v) plus the sum of the labels of the children of v. We first prescribe the multiset of labels of each sibling group. A permutation of siblings can send any list of distinct prescribed labels to their designated children, provided each lies in the corresponding group. This preserves each group's sum. The root has zero incident sum modulo n precisely when its child block has zero sum modulo n.

### Pack the ordinary labels

Work modulo an odd q and write K=(q−1)/2. Index i stands for the pair {i,−i}, with 1≤i≤K. Three distinct unused indices i,j,k with i+j=k or i+j+k=q supply two disjoint triples with sum zero. In the first case they are (i,j,−k) and their negatives. In the second they are (i,j,k) and their negatives. Unused pairs stay together. A residual block of size m other than 1 needs one triple when m is odd and otherwise zero triples. Fill its remaining places with pairs. Since the residual total is even, the number of required triples is even.

If the local construction consumes e pairs, at most floor((K−e)/3) pairs of triples can be needed. The five rows below consume 2, 3, 4, 4 and 5 pairs respectively, in the order common-even, distinct-even, distinct-odd, common-odd and mixed. The packing module proves the maximum supply for every feasible odd order, with the single common-even deficit at q=11. The chain version has the corresponding deficit in its even row.

Here is the constructive argument for the supply bound. A Langford matching consists of disjoint position pairs (x,y) whose differences run from d through d+t−1. The triples (y−x,d+t+x,d+t+y) give disjoint index triples because the low differences and shifted positions occupy separate intervals. A perfect matching uses consecutive positions. A hooked matching leaves the specified penultimate hole. Shifts, a choice between two small local gadgets, and where necessary one explicitly specified boundary triple put these matchings in the allowed punctured interval. For example, the common-even row at q=24s+5 leaves all indices from 3 through 12s+2. A perfect matching of defect 3 and length 4s yields 4s index triples, using all 12s allowed indices. The exact shifts, boundary triples, and inequalities for all 60 combinations of local row and odd residue modulo 24 are in [UniformPacking.lean](lean/AntimagicTrees/UniformPacking.lean). Its cases cover every odd q above 301 by writing q=24s+j. No upper bound on s enters the proof.

The formalization uses explicit expanding templates in place of a transcription of Simpson’s general existence theorem. The matchings in these cases are proved via 20 explicit seeds, one for each defect d from 3 through 7 and each admissible length class modulo 4. Each seed specifies eight ordered anchors. The two ends of each chosen pair expand to runs of length s+1 in opposite order. A position originally at x shifts by s times the number of anchors before x. Expanded pairs join offset j of the left run to offset s−j of the right run. Thus their differences form runs of stride 2. The certificate checker proves the position intervals are disjoint and in bounds, the difference runs have disjoint intervals or opposite parity, and all differences lie in the requested interval of the same cardinality. The linear bounds hold for every s≥0 by checking intercepts and slopes. The finite checks and seed coordinates are in [LangfordTemplates.lean](lean/AntimagicTrees/LangfordTemplates.lean) and [LangfordFamilies.lean](lean/AntimagicTrees/LangfordFamilies.lean). This proves the infinite families needed here. At the finite boundary, 552 explicit packings cover the four primary shapes for odd q from 27 to 301. Membership, disjointness and sizes are checked by Lean. Orders below 27 have separate explicit witnesses. With no local gadget, restoring a reserved triple of indices gives the full set of zero-sum blocks.

### Odd order

With at most one degree-two vertex and n>1, root at that vertex if present, otherwise at a branching vertex. All child blocks have size zero or at least two. Fill them with the zero-sum blocks just proved. Each total is congruent to its own incoming label, so all totals are distinct modulo n. The singleton tree has an empty edge labeling.

With exactly three degree-two vertices, one can choose one of them for r so the other two, a and b, are nonadjacent. Otherwise the three would form a triangle. These are exactly the two one-child vertices. Write p and s for their parents. Give a and b incoming labels A and B and their respective children labels B−A and A−B. This exchanges the total residues at a and b. The remaining parent blocks have zero sum, so every other residue stays fixed. The following table gives the primary choices in residues modulo q. A triple and its negative always go to different blocks when both are required. Empty entries use no labels.

| Parents and block parity | A, B | Prefix at p | Prefix at s or auxiliary host |
|---|---|---|---|
| Same, even | 1, −1 | (1,−1) | Empty |
| Different, both even | 1, b with b=3 or 4 | (1,−1) | (b,−b) at s |
| Different, both odd | 1, −1 | (1,w,−1−w), w=3 or 4 | Negative triple at s |
| Same, odd | 1, b with b=3 or 4 | (1,b,−1−b) | Negative triple at another odd block |
| Different, even and odd | 6, 1 | (6,−6) | (1,3,−4) at s and the negative triple at another odd block |

A block of odd size other than a singleton has at least three slots. In a row needing an extra odd block, the total number of odd block sizes is even. The two singletons and one odd parent account for three, so a fourth is available. Subtracting the displayed prefixes leaves no block of size one. The signed labels consumed are distinct and form a symmetric set. Small orders use the checked local choices in SmallCores.lean. Filling the remaining slots and pinning A and B realizes the exchange.

At q=11 the common-even row may have two residual odd blocks of size three and no available pair of triples. All six residual places are then committed. The common parent must be the two-child root, since a different root would itself need two residual places. The other two internal vertices x and y have three children each. Up to exchanging arms or renaming x,y, they are either on separate arms or on one arm in succession. The rooted-induction proof in Eleven.lean rules out any other placement. The following prescribed child blocks use labels 1 through 10 exactly once. In the fork the incoming labels of a,b,x,y are 5,1,7,6. In the stacked case they are 10,2,1,5.

| Placement | r | a | b | x | y |
|---|---|---|---|---|---|
| Fork | 5,1 | 7 | 6 | 3,9,8 | 4,2,10 |
| Stacked | 10,2 | 1 | 8 | 5,7,3 | 9,4,6 |

Direct addition permutes the five internal residues in both rows and fixes the leaf residues. This deals with every labeled tree in the exceptional topology.

With exactly two degree-two vertices, root at a branching vertex to obtain two singleton blocks. If the sites are nonadjacent the same exchange applies. If they have a common parent, rooting at that parent makes its child block the whole degree. At q=11 an even branching root has at least four children, leaving at least one extra pair and excluding the six-places exception. If a and b are adjacent, root at an outer branching neighbor, giving a path r–a–b–z. Order ≤5 is checked independently. Give the three path edges A,−A,2A. At an even root take A=1 with prefix (1,−2). At an odd root take A=2 with prefix (2,−u,u−4), with u=1 or 5, and the zero-sum triple (u,4−u,−4) at another odd block. The root now has residue −A, a has residue zero and b has residue A. The three residues are permuted. Every other residue is fixed. Small-order witnesses and the spare-pair argument at q=11 complete this row. Edge-graceful implies antimagic because equal integers have equal residues.

### Even order with at most two degree-two vertices

Write n=q+1 with q odd. When an odd tree of order q has an edge-graceful labeling, attaching a leaf with edge label q preserves every old residue modulo q. The new leaf has total q. Only the old vertex with residue zero can collide with it. If that vertex is the attachment site, its old positive total increases by q. If it is a vertex of degree d≥3 elsewhere, reflect all old labels i to q−i when its total is q. Its reflected total is then (d−1)q>q. Reflection negates all residues, so their distinctness survives. This proves the leaf extension in both situations.

With no degree-two vertex, delete a leaf, root at its branching support and use the zero-sum construction. The support is the unique old zero. With exactly one degree-two vertex b, choose a branching neighbor r and let z be the other neighbor. At least one neighbor is branching beyond order three. If both branch, choose one of smaller degree. Otherwise z is a leaf. In either case deg(r) differs from deg(z)+1. Give b–z label q. Other child blocks use the ordinary zero-sum partition. Only r and z have the same residue. Reflect ordinary i to q−i while fixing q. The sum of original and reflected totals at r is deg(r)q. At z it is (deg(z)+1)q. Both orientations cannot produce the collision.

With exactly two degree-two vertices, first suppose one of them, b, has no leaf neighbor. Root at the other and put q on the outgoing edge of b. Its child z is internal. Fill all other blocks with ordinary zero-sum labels. The root has two ordinary labels with sum zero modulo q, hence integer sum q. Vertex z receives q plus at least one positive outgoing label. These are the only two zero residues, and their integer totals differ.

Otherwise both degree-two vertices have leaf neighbors. Except at order four, there is a branch and at least three leaves. Choose a leaf different from the two supported at degree-two vertices. Its support w is branching. If deg(w)≥4, deleting the leaf gives an odd tree with two nonadjacent degree-two vertices and a labeling with a branching vertex as its unique zero. If deg(w)=3, root the resulting odd tree at w. Its two terminal degree-two vertices are nonadjacent. The exchange supplies zero at w. In the q=11 common-even exception a common parent different from w would leave an extra pair at w. A common parent equal to w with two terminal arms would account for the entire tree in at most five vertices. Thus the exceptional case cannot intervene. Apply the leaf extension. Order four is covered directly by verified finite labelings. Relabel.lean and DeleteLeaf.lean transport this proof through arbitrary vertex numbering and verify the smaller tree against the original FinTree definition.

### Even order with exactly three degree-two vertices

For n≥6 such a tree has a branching vertex. Otherwise the degree sum is at most n+3, since only three vertices have degree two and every other vertex has degree at most one. This contradicts the tree degree sum 2(n−1). Choose a branching root r of minimum degree. For any vertex z of degree other than two, deg(r) differs from deg(z)+1. If z branches, its degree is at least that of r. If it is a leaf, deg(z)+1=2.

Let q=n−1. Suppose the edge with largest label q joins u to its child z. Reflect every ordinary label x to q−x, keeping q fixed. At any vertex v the original and reflected totals add up to

**q × (deg(v) + I(v))**, where I(v) is 1 at u and z and 0 everywhere else.

Each ordinary incident edge contributes q to this combined total. The maximum edge contributes 2q. Reflection also negates all residues modulo q. If the original residues admit only one possible collision, between r and k, its reflected counterpart is the same pair. If the two combined totals above differ at r and k, at least one of the two labelings has distinct integer totals everywhere. This is the fixed-maximum reflection lemma.

Sort the three degree-two vertices a,b,c by increasing depth, breaking ties arbitrarily. Each has exactly one child. An edge between two sites can only point from the shallower site to the deeper. If a and b are nonadjacent, reserve the outgoing edge of c for q. Its child z is deeper than every site, so deg(z) differs from two. If a and b are adjacent but b and c are not, reserve b's outgoing edge. Its child z cannot be a, b or c. Also a and c are nonadjacent because a already has the unique child b. Thus in either case the two remaining sites are nonadjacent. Rename the site of the reserved edge u.

The reserved block has ordinary capacity zero. All other blocks retain their ordinary sizes, totaling q−1. Exactly two blocks are singletons. Apply the same five-row swap construction as for odd trees, and put q into the empty block at u. The two remaining sites exchange their incoming residues. Every other total keeps its own incoming residue. The root and z are the only possible collision, since they own incoming labels 0 and q. Vertex z is incident to the maximum edge and r is not. The reflection lemma separates them by the minimum-degree choice.

One packing issue needs its own root choice. At q=11 the common-even row might request its unavailable twin triple. With at least four ordinary slots at the common parent, two slots remain after the prefix and its even residual capacity supplies at least one pair. The six residual places then cannot require two odd triples. The sole unprotected case is a common parent p with exactly two children. It is different from the branching root, so it has degree three. Reroot at p. Both remaining sites still have parent p. The new child z of u cannot equal either of them, since their parent is p, and cannot be u. These are all the degree-two vertices, hence deg(z) differs from two. The common parent now has three children, so it takes the common-odd row. The required inequality 3≠deg(z)+1 still holds. This proves the exceptional case at order twelve.

Finally suppose a has child b and b has child c. Give a–b the maximum label q. Pool the ordinary child places at b and c into one size-two block at b, leaving zero ordinary places at a and c. Every ordinary block has size zero or at least two. The ordinary zero-sum partition produces two labels x and y at b with x+y≡0 modulo q. Put x on b–c and y on c's outgoing edge. Now b and c exchange their incoming residues, while all other residues are fixed. Only the root and c can collide. Neither is incident to a–b. Their degrees are at least three and exactly two respectively, so the reflection lemma separates them. Order four already has a verified labeling. The odd-order proof and these even cases establish the all-orders three-vertex target.

## Experiments and reproducibility

The census constructs unlabeled trees by adding a leaf and deduplicating by the canonical code rooted at the tree center or centers. It checks the number of trees generated in each order and checks each produced edge permutation and each vertex total directly. It covers 16,631 eligible odd trees through order 17 and 7,745 eligible even trees through order 16, for 24,376 labelings. The first search used direct witnesses on two odd order-11 trees and on some even trees. The all-order proofs handle their hypotheses symbolically or by kernel-checked exceptional shapes. A second census found constructive labels for all 3,698 even trees with exactly three degree-two vertices through order 16. A third run prescribed the minimum-degree root and the depth-based cut used in the proof. All 3,698 passed again. One order-12 representative exercised the exceptional rerooting, and 296 representatives used the consecutive-chain construction.

| Files under experiments/ | Evidence |
|---|---|
| tree_census.py, constructions.py, run_census.py, census.jsonl | Enumeration, independently checked edge labelings and per-order results |
| check_profiles.py, profiles.jsonl, adjacent_profiles.py, adjacent_profiles.jsonl | Available triples against local block requirements |
| exception_certificates.py, order11_exceptions.jsonl | Explicit exceptional labelings |
| bonus_census.py, bonus_census.jsonl, minimum_root_census.py, minimum_root_census.jsonl | Largest-label constructions with exactly three degree-two vertices, including the formal proof’s root and cut choices |
| extremal_langford.py, extremal_langford.log | Extremal Langford matching checks |
| find_templates.py, langford_templates.cpp, langford_templates.txt | Parametric template discovery and seeds |
| generate_* scripts | Reproduce the corresponding Lean tables |
| meng_supplement.log | The supplied verifier rechecked 983 witnesses and four infeasible packings, and repeated its branch scan through 5,001. The light archive lacks the original individual tree certificates. |
| verify_declarations.py, build.log, clean_build.log, kernel_recheck.log, axioms.log, audit.log | Lean build and explicit declaration dependency audit |

To repeat the tree checks, run the following from the project root. The full initial census reaches order 17. The fixed-root run checks all even orders through 16 and checks the resulting edge labels directly.

```sh
python3 -B experiments/run_census.py --limit 17
python3 -B experiments/minimum_root_census.py
```

The Lean build reads the deposited Langford seeds directly from the generated Lean source. To repeat the optional seed discovery from the project root, compile the search executable with `clang++ -std=c++17 -O3 experiments/langford_templates.cpp -o experiments/langford_templates` and run `python3 -B experiments/find_templates.py`.

## Lean file inventory

All modules are under lean/AntimagicTrees/. The library entry point is [AntimagicTrees.lean](lean/AntimagicTrees.lean). The [exports](lean/AntimagicTrees/Solution.lean) have the exact types in the [original target file](lean/AntimagicTrees/Targets.lean).

| Modules | Role |
|---|---|
| Defs, Targets, Basic | Original graph and label definitions, frozen targets and base import |
| TreeRoot, Blocks, ForceLabels, Gadgets | Root the tree, identify parent edges, assign child blocks and force labels |
| Allocate, Packets, PlaceCore | Allocate zero-sum blocks and install prescribed local labels |
| Langford, LangfordTemplates, LangfordFamilies, Window | Explicit infinite matchings and disjoint index windows |
| Packing, PackingCertificates, CatalogPacking, UniformPacking, PrimaryShapes | Validate finite witnesses and produce unbounded packings |
| SwapCatalog, SmallCores, AllCores, FullPackingSmall, PlainTrees | Swap gadgets, small orders and full zero-sum packings |
| ChooseRoot, SitePlan, Nonadjacent, ElevenCertificates, Eleven | Nonadjacent sites, capacity analysis and exceptional order 11 |
| AdjacentCores, ChainSupply, TreeCases, ChainTrees, FiniteOrders, OddTargets | Adjacent sites, structural alternatives, small orders and odd-order theorems |
| Relabel, DeleteLeaf, LeafExtension, ExtendAtBranch, Complement | Vertex renumbering, deletion, extension and reflection |
| EvenStructure, EvenUnary, Terminal, EvenTwo, EvenTargets | Even trees with zero, one or two degree-two vertices |
| ForestPlan, ForestFill, FixedReflection, MaxSwap | Plan and fill ordinary blocks after reserving the maximum label, then separate the only possible collision |
| EvenForest, EvenChain, BonusTargets | Even trees with exactly three degree-two vertices, their exceptional rerooting and the all-orders theorem |
| Solution, Verify | Exact theorem exports and dependency inventory |

Run the following commands from the lean directory. The generator emits the explicit list of declarations. The audit checks the resulting list for completeness and disallowed dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 -B ../experiments/verify_declarations.py --generate
lake build
lake env lean AntimagicTrees/Verify.lean > ../experiments/axioms.log
python3 -B ../experiments/verify_declarations.py
```

## Exact axiom audit

Lean 4.34.0 completed the library build in both the working project and a fresh directory with no build cache. Both builds emitted identical axiom reports. The independent `leanchecker AntimagicTrees.Solution` invocation exited successfully. [Fresh build log](experiments/clean_build.log) · [Kernel recheck](experiments/kernel_recheck.log) · [Raw axiom output](experiments/axioms.log)

221 declarations audited. All dependencies lie within the requested three axioms. The five exported targets each use the three listed standard Lean axioms.

```text
'AntimagicTrees.ChainCore.used' does not depend on any axioms
'AntimagicTrees.chainOK' does not depend on any axioms
'AntimagicTrees.chainShape' does not depend on any axioms
'AntimagicTrees.chainMax' does not depend on any axioms
'AntimagicTrees.chainSupply' does not depend on any axioms
'AntimagicTrees.chainCore' does not depend on any axioms
'AntimagicTrees.chainCore_valid' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.large_chain_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.catalog_packings' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.nonadjacent_core_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.pairSlots' does not depend on any axioms
'AntimagicTrees.slot_counts' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.flatten_length_fixed' depends on axioms: [propext]
'AntimagicTrees.allocate_zero_packets' depends on axioms: [propext, Quot.sound]
'hello' does not depend on any axioms
'AntimagicTrees.children_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.assignedValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.assigned_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.realize_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_of_zero_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_exactly_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.all_at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.excluded' does not depend on any axioms
'AntimagicTrees.goodTriple' does not depend on any axioms
'AntimagicTrees.packsCatalog' does not depend on any axioms
'AntimagicTrees.assemble_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.chain_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.capacity_accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_adjacent_at_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.adjacent_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.no_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.choose_three_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.reflectLabels' does not depend on any axioms
'AntimagicTrees.reflect_sum' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.reflect_zero' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.reflect_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.opposite_residue' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.complement_edge_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.reflected_edge_graceful' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeList' does not depend on any axioms
'AntimagicTrees.FinTree.edges' does not depend on any axioms
'AntimagicTrees.FinTree.deg' does not depend on any axioms
'AntimagicTrees.FinTree.deg2Count' does not depend on any axioms
'AntimagicTrees.IsValidEdgeBijection' does not depend on any axioms
'AntimagicTrees.vertexSum' does not depend on any axioms
'AntimagicTrees.IsAntimagic' does not depend on any axioms
'AntimagicTrees.IsEdgeGraceful' does not depend on any axioms
'AntimagicTrees.isEdgeGraceful_implies_isAntimagic' does not depend on any axioms
'AntimagicTrees.LastLeafAt' does not depend on any axioms
'AntimagicTrees.deleteLastLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.deleteLast_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.deleteLast_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.positive_odd_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.eleven_exactly_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.elevenArity' does not depend on any axioms
'AntimagicTrees.eleven_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.eleven_stack' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_chain_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_forest' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.branch_at_most_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.third_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.singleton_of_length' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.branch_leaf_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.swapLast' does not depend on any axioms
'AntimagicTrees.swapLast_inv' depends on axioms: [propext]
'AntimagicTrees.lastify_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_at_most_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.all_at_most_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_exactly_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_unary_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.even_unary_antimagic' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.positive_vertex_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.gracefulAt_without_unary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.extend_at_branch_or_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.antimagic_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.fixed_reflection_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.realize_two_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.realize_marked' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.forest_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.forest_plan_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.fullPacking' does not depend on any axioms
'AntimagicTrees.small_full_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.GracefulAt' does not depend on any axioms
'AntimagicTrees.GracefulAt.edgeGraceful' does not depend on any axioms
'AntimagicTrees.gracefulAt_of_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.two_unary_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.two_unary_swap_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.common_two_child_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.augmentedSum' does not depend on any axioms
'AntimagicTrees.leaf_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.leaf_extension_root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.two_zero_residues_antimagic' does not depend on any axioms
'AntimagicTrees.extremalLangford' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.langfordHook' does not depend on any axioms
'AntimagicTrees.largeLangford' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Span.point' does not depend on any axioms
'AntimagicTrees.Span.separated' does not depend on any axioms
'AntimagicTrees.PairRow.left' does not depend on any axioms
'AntimagicTrees.PairRow.right' does not depend on any axioms
'AntimagicTrees.PairRow.diff' does not depend on any axioms
'AntimagicTrees.PairRow.pair' does not depend on any axioms
'AntimagicTrees.PairRow.expand' does not depend on any axioms
'AntimagicTrees.rowOK' does not depend on any axioms
'AntimagicTrees.rowsSeparate' does not depend on any axioms
'AntimagicTrees.expandLangford' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.liftEdge' does not depend on any axioms
'AntimagicTrees.addLeafLabels' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.antimagic_add_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.max_swap_finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.cap_cut_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.append_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.budget_len' depends on axioms: [propext]
'AntimagicTrees.core_distinct' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.install_swap_plan_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.install_swap_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.rooted_nonadjacent_unary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.odd_exactly_three_except_eleven' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.protected_plan_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.two_children_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.branch_zero_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.odd_exactly_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.meng_odd_at_most_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.odd_at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.symmetricPair' does not depend on any axioms
'AntimagicTrees.packets_of_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.packets_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.tripleIndices' does not depend on any axioms
'AntimagicTrees.admissible' does not depend on any axioms
'AntimagicTrees.twins' does not depend on any axioms
'AntimagicTrees.twin_zero_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.ResidualShape.contains' does not depend on any axioms
'AntimagicTrees.groundIndices' does not depend on any axioms
'AntimagicTrees.maximumPacking' does not depend on any axioms
'AntimagicTrees.freshIndices' depends on axioms: [propext]
'AntimagicTrees.maximumPacking_of_mask' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.langfordTriple' does not depend on any axioms
'AntimagicTrees.langfordTriple_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.finite_primary_packings' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.collect_appends' depends on axioms: [propext]
'AntimagicTrees.putBlocks' does not depend on any axioms
'AntimagicTrees.putBlocks_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.fill_capacities' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.fill_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.gracefulAt_from_swap_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.full_index_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.plain_zero_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.children_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_without_unary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.odd_at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.primaryShape' does not depend on any axioms
'AntimagicTrees.primary_packs_catalog' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.catalog_to_core_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeList_mem' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.edgeList_nodup' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.transportEdge' does not depend on any axioms
'AntimagicTrees.relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.relabel_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.relabel_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.relabel_antimagic' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.widths' does not depend on any axioms
'AntimagicTrees.reservedSlots' does not depend on any axioms
'AntimagicTrees.other_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.choose_swap_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.pairBudget' does not depend on any axioms
'AntimagicTrees.corePacking' does not depend on any axioms
'AntimagicTrees.small_core_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Solution.meng_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Solution.odd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Solution.even_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Solution.all_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Solution.all_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.SwapCore.used' does not depend on any axioms
'AntimagicTrees.swappedCore' does not depend on any axioms
'AntimagicTrees.catalogCore' does not depend on any axioms
'AntimagicTrees.catalogCore_valid' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.catalogCore_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.Target_AllTrees_AtMostTwoDeg2' does not depend on any axioms
'AntimagicTrees.Target_EvenTrees_AtMostTwoDeg2' does not depend on any axioms
'AntimagicTrees.Target_OddTrees_AtMostThreeDeg2' does not depend on any axioms
'AntimagicTrees.Target_AllTrees_AtMostThreeDeg2' does not depend on any axioms
'AntimagicTrees.Target_Meng2026_OddAtMostTwoDeg2' does not depend on any axioms
'AntimagicTrees.hasLeafNeighbor' does not depend on any axioms
'AntimagicTrees.adjacent_list_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.two_terminal_root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.member_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parent_of_root_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.rooted_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.length_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.degree_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.named_two' depends on axioms: [propext, Quot.sound]
'AntimagicTrees.branch_for_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.outer_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parent_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.orderedEdge' does not depend on any axioms
'AntimagicTrees.nonroots' does not depend on any axioms
'AntimagicTrees.mem_nonroots' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parentEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parentEdge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.perm_of_subset_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.parentEdges_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.closer_neighbor_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.children' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.degree_children' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.vertexSum_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.RootBijection' does not depend on any axioms
'AntimagicTrees.edgeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeLabels_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeLabels_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.vertexLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.vertexLabels_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.rootedSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.rootedSum_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.edgeGraceful_iff_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.large_catalog_packings' depends on axioms: [propext, Classical.choice, Quot.sound]
'AntimagicTrees.inWindow' does not depend on any axioms
'AntimagicTrees.langford_window' depends on axioms: [propext, Classical.choice, Quot.sound]
```
