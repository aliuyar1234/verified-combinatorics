# Graceful trees in Lean 4

**2 of the 6 landmark targets are proved.** Every nonempty finite tree with at most five leaves has a graceful labeling. For a tree with `q` edges, this means its vertices can receive the numbers `0,…,q` exactly once so that the differences across its edges are exactly `1,…,q`. The Lean proof applies to trees of any size. [Five-leaf theorem](lean/GracefulTrees/Solution.lean) · [Target and definitions](lean/GracefulTrees/Targets.lean)

This extends the four-leaf theorem of Huang, Kotzig and Rosa, published in 1982, to five leaves 44 years later. Panpa, Imnang and Wasuanankul proved the five-legged spider case in 2025. A separate 2026 preprint by Jiang et al. reports an AI-proposed seven-leaf argument that its authors describe as awaiting human verification and Lean formalization. The proof here is independent. [Panpa et al., Theorem 3.4](https://doi.org/10.1155/jama/5826777) · [Jiang et al., Table 1 and Supplementary Note 9](https://arxiv.org/html/2610.02945v2)

## Round 8 diameter results

**Lean proves every nonempty tree of diameter at most four is graceful.** The public theorem `GracefulTrees.Solution.diameter_four_trees` takes only the order, its positivity, the tree, and the frozen `DiameterLe 4` hypothesis. The result has no bound on tree size or degree. The general diameter-five formalization and `Target_DiameterSixTrees` remain open in this repository. [Lean theorem](lean/GracefulTrees/BananaTransport.lean) · [Zhao, 1989](https://doi.org/10.1111/j.1749-6632.1989.tb16451.x)

**How the diameter-four proof works.** Lean finds a longest path and proves that its middle vertex is within two steps of every vertex. The center's neighbors can therefore be numbered first and the grandchildren assigned to their parents. For an odd number of branches, the construction puts zero at the center and labels its neighbors alternately from the high and low ends. It processes branches with odd numbers of leaves first. A single interval supplies these leaves. Two equal-length intervals then supply the branches with positive even leaf counts. For even center degree, the proof removes one branch, labels the remaining odd-degree tree, shifts those labels and puts the removed branch back. The final proof matches each batch of labels to actual vertices and verifies both permutations. [Center theorem](lean/GracefulTrees/DiameterExtract.lean) · [Tree numbering](lean/GracefulTrees/HeightTwo.lean) · [Transfer schedule](lean/GracefulTrees/TransferSchedule.lean) · [All branch sizes](lean/GracefulTrees/Banana.lean)

**Diameter five.** The transfer theorem moves any reflection-closed collection of subtree roots while preserving all edge weights. For a nonempty interval and distinct attachment vertices, Lean proves that the endpoint-sum condition is both necessary and sufficient. Lean also verifies moving whole reflected pairs across a new central edge. A universal strategy that fixes labels 0 and `q` on the two centers fails already on eight vertices. Attach one neighbor to each end of the central edge and two leaves to each of those neighbors. The kernel checks that labels 0 and 7 cannot occupy the centers together. The missing step is an unrestricted choice of starter labeling and transfer sequence for the two sides, including configurations that require a different maximum edge. Hrnčiar and Haviar proved the mathematical theorem in *Discrete Mathematics* 233 (2001), pp. 133–150. [Transfer engine](lean/GracefulTrees/Transfer.lean) · [Central edge split](lean/GracefulTrees/CenterSplit.lean) · [Eight-vertex obstruction](lean/GracefulTrees/CenterObstruction.lean) · [Published theorem](https://doi.org/10.1016/S0012-365X(00)00233-8)

**Unbounded diameter-six families in Lean.** The family statements take a numbering realizing the indicated shape. They include the following constructions.

- Subdivide every edge of a double star once. Both original hubs can have arbitrarily many pendant leaves. The proof doubles each old edge weight and assigns a different odd weight to the other half of each subdivided edge. This formalizes a special case of the published full-subdivision theorem. [Lean proof](lean/GracefulTrees/FullSubdivision.lean) · [Burzio and Ferrarese, 1998](https://doi.org/10.1016/S0012-365X(97)00069-1)
- Number parents before the leaves and give each parent a consecutive block of children. If each parent before the last has an odd number of children, successive transfers give a graceful labeling. This applies to arbitrary branching and arbitrary depth under the stated ordering condition. The last parent may have an even number of children. A separate alpha join covers the even-arm case for spiders with three-edge arms. [Ordering condition and proofs](lean/GracefulTrees/LevelTransfer.lean) · [Related diameter-six results of Superdock](https://arxiv.org/abs/1402.6570)
- At the center of a two-branch diameter-six tree, allow one neighbor to have any odd number of children, each with arbitrarily many leaves. The other neighbor may have arbitrarily many children, with at most one of them bearing leaves. The theorem also allows arbitrary connecting path lengths. The odd-degree construction controls the zero label at the attachment vertex, which is essential for the join. [Height-two branch join](lean/GracefulTrees/BananaTransport.lean)

**Where rooted alpha joins fail.** Consider one branch rooted at its attachment leaf, with hub `u`, `m` children of `u` and `s` terminal leaves beyond those children. Giving the attachment leaf label zero forces the maximum onto `u`. The hub edges use the largest `m+1` weights. A high terminal leaf with label `m+i` must contribute weight at least `i`. These weights permute `1,…,s`, so each equals `i`. Every terminal leaf must therefore have the same parent, labeled `m`. Conversely this assignment gives an alpha labeling whenever at most one child bears leaves. The normalized arithmetic implication and the positive construction are both kernel-checked. [Weight argument](lean/GracefulTrees/AlphaBranch.lean) · [Branch construction](lean/GracefulTrees/LevelTransfer.lean)

Pairing two individually obstructed branches sometimes recovers a rooted alpha labeling. It also has an infinite obstruction. Consider a subdivided double star with `d` and `2d` original leaves, where `d ≥ 2`. Put `M = 3d`. In a hypothetical alpha labeling with zero at the center, the other low labels are `1,…,M`, and each of their vertices has degree two. The original hubs have high labels `H,K`. Summing every edge weight as its high label minus its low label gives `dH + 2dK = 3M(M+1)/2`. One of the hubs must have the maximum label `2M+2`. If the larger hub has the maximum, the smaller would have label `(M+1)/2`, below the high-label range. If the smaller hub has the maximum, the larger must have label `5(3d+1)/4`. This requires `d ≡ 1 mod 4`. Thus for each other residue class this pairing fails. The sum argument is given here in prose. Lean proves ordinary gracefulness of the entire subdivided family. [Subdivision proof](lean/GracefulTrees/FullSubdivision.lean)

**Finite verification.** Two independent generators produced the same sets of unlabelled trees, checked by canonical shape against leaf insertion through 16 vertices. The experiments checked actual label permutations and every edge difference.

| Inputs through order 16 | Shapes | Outcome |
|---|---:|---|
| Rooted height at most two | 684 | Direct odd/even construction passed on every shape |
| Exact diameter five | 2,091 | 2,089 one-pass transfer witnesses and 2 witnesses with a final subtree transfer |
| Exact diameter six | 5,853 | All covered by the combined transfer, rooted alpha, and subdivision constructions |

The first miss of both one-pass transfers and the tested single- or paired-branch alpha method has 15 vertices. It is the subdivided double star with two and four original leaves, the case `d=2` above. The subdivision construction covers it. A final subtree transfer recovered the remaining two 16-vertex inputs. Some large random and adversarial runs reached the search budgets, including the seeded 100-vertex random tree. The diameter-five experiment uses its own transfer search. A proof covering the published case analysis for arbitrary size is still missing. [Independent census](experiments/round8_census.log) · [Diameter five](experiments/round8_diam5.log) · [Diameter six and stress tests](experiments/round8_diam6.log)

Reproduce the experiments from the repository root with `python3 experiments/round8_transfer.py`, `python3 experiments/round8_diam5.py`, and `python3 experiments/round8_diam6.py`. The 133-job full build and declaration-wide axiom audit passed. The frozen statements match baseline `c08d94d`. [Build](experiments/round8_build.log) · [Axiom audit](experiments/round8_axioms.log) · [Kernel replay](experiments/round8_checker.log)

## Round 7 lobster subfamilies

**Lean proves unrestricted spine length for 11 choices of branch alphabet.** For example, put any number of internal vertices between two leaf caps. At each internal vertex choose independently among the decorations `{0,1}`, `{1,1}`, and `{1,2}`. Each integer counts the leaves on one off-spine head, so all these spine vertices have degree four. Every resulting tree is graceful. The theorem `graceful_free_alphabet` takes an arbitrary word and a numbering of the tree realizing that shape. The unrestricted degree-four target and the port of the subcubic theorem to the frozen definitions remain open in this repository. [Families and statements](lean/GracefulTrees/LobsterFour.lean) · [Solution exports](lean/GracefulTrees/Solution.lean)

The proof keeps the label at the current spine tip within a known distance of zero or the largest label. A small alpha-labeled block supplies the next tip. Opening a gap in that block preserves the old edge differences and assigns a new difference to the bridge. Lean checks 592 transitions on ranks zero through three. Of these, 58 two-cell blocks return rank zero to zero. They can be mixed in any order, and all 15 choices of an extra cell at the left cap are allowed for odd lengths. Two more constructions allow an arbitrary sequence of ranks between zero endpoints, or an arbitrary sequence of all 15 decorations with each decoration `c` expanded to `c, bare, bare, c`. [Composition theorem](lean/GracefulTrees/LobsterAutomaton.lean) · [Kernel-checked transitions](lean/GracefulTrees/LobsterFourTable.lean) · [Family proofs](lean/GracefulTrees/LobsterFour.lean)

**The two-cell search is insufficient even with all feasible ranks.** In the tested orientation an ordinary start block includes the left cap. Each later alpha block can open a gap for the accumulated tree. A terminal block can include the right cap, or a rank-zero tip can attach it directly. At degree four a shortest missed word is `bare, {1}, {2,2}`. There is also an infinite obstruction for these rules. For every `k ≥ 2`, the palindrome `(bare, {1,1}, bare)^k` is missed with blocks of at most two or three cells. The reachable state repeats at period boundaries. Four-cell blocks cover every power of this particular period. A different palindrome defeats every four-cell parse in either direction, for every positive number of repetitions. In standard alphabet indices it is `0,2,5,0,2,0,5,2,0`, where 0 is bare, 2 is `{1}`, and 5 is `{0,0}`. Five-cell blocks cover all powers of the latter word. The search concerns the displayed spine encoding. It gives no counterexample to gracefulness. Independent permutation enumeration agreed with the block solver on all 2,487 port queries tested through seven vertices. [Search](experiments/lobster_automaton.py) · [Block solver](experiments/lobster_block.cpp) · [Results](experiments/round7_search.log)

The independent Python replay of Akram Younso's published **subcubic** certificate verified all 6,104 local labelings and all 1,112,860 outgoing transitions of its 278,215 reachable windows. This establishes full word coverage by that table computationally. The deposited Lean proof uses native evaluation for three finite checks. The present development imports none of those declarations. [Published proof and certificate](https://doi.org/10.5281/zenodo.23932907) · [Independent replay](experiments/lobster_automaton.py)

The 121-job build passed. The axiom audit covered all 35,498 declarations in the 118 imported project modules. Independent kernel replay checked the three new modules and the solution module. The frozen definitions and targets match baseline `c08d94d`. [Build](experiments/round7_build.log) · [Axiom audit](experiments/round7_axioms.log) · [Kernel replay](experiments/round7_checker.log)

## Round 6 proof

1. **Place zero on a three-arm spider.** For positive lengths `a,b,m,c`, put zero on the third arm, `m` edges from the hub and `c` edges from the tip. Lean proves such a labeling always exists except at `(1,1,1,2)`. The integer calculation supplies 180 witness formulas. The Lean proofs split the four lengths by their remainders modulo four and verify each construction for arbitrary quotients. Explicit labelings cover the remaining 22 sorted tuples. [Internal-zero theorem](lean/GracefulTrees/InternalZero.lean) · [Constructions](lean/GracefulTrees/InternalTransport.lean) · [Witness calculation](experiments/round6_explicit_witnesses.py) · [Formulas and output](experiments/round6_witnesses.log) · [Residual labelings](lean/GracefulTrees/InternalCertificates.lean) · [Generator reproducibility](experiments/round6_reproduce.log)
2. **Extract the three hubs.** A tree with branch degrees `[3,3,3]` has one chain connecting its three hubs. Two arms leave each outer hub, and one arm leaves the middle hub. The proof shows that all five arms and both links between hubs have positive length. It also gives the reversed chain and both orderings of each outer pair. [Extraction and symmetries](lean/GracefulTrees/TripleHubExtraction.lean)
3. **Join the labelings.** Choose the end from which the internal-zero construction applies and attach the opposite pair by a path labeling. When both outer pairs have lengths `(2,2)`, use the two-end construction. When both orientations have the internal-zero obstruction, a direct labeling handles the nine-vertex tree. The five-leaf reduction covers all other branch degrees. [Join](lean/GracefulTrees/TripleJoining.lean) · [Two-end construction](lean/GracefulTrees/TripleTwoEnds.lean) · [Three-hub proof](lean/GracefulTrees/TripleSolution.lean) · [Reduction](lean/GracefulTrees/FiveLeafReduction.lean)

The full build passed with warnings treated as errors. The declaration audit checked 35,303 project declarations across 115 modules, including private and generated proofs. It accepted only `propext`, `Classical.choice`, and `Quot.sound`. Independent kernel replay passed for the solution and every new proof module. The definitions and target match baseline `c08d94d` byte for byte. [Build](experiments/round6_build.log) · [Axiom audit](experiments/round6_axioms.log) · [Kernel replay](experiments/round6_checker.log) · [Baseline comparison](experiments/round6_frozen.log)

## Round 5 partial results

Take positive arm lengths `a ≤ b` and place zero `m` edges from the hub, with `c` edges left to the tip. Exact integer-set subtraction over all four lengths gives **22 residual tuples**, with every coordinate at most 14, after excluding the known obstruction `(1,1,1,2)`. Lean checks a complete hub-first labeling for each of the 22. The computation uses islpy 2026.2.2. Round 6 supplies the Lean proof of the universal cover. [Arithmetic conditions and calculation](experiments/round5_complete_cover.py) · [Finite Lean certificates](lean/GracefulTrees/InternalCertificates.lean)

For a path with cut `t` and endpoint label `x`, the required small starting label of the next block is `t − x` if `x ≤ t`, and `x − t − 1` otherwise. Appending an admissible alpha path preserves this endpoint distance. Lean proves that splitting after `c+s` edges, with `s < m`, places the hub in the inner block. It also proves an exterior attachment bound using the hub's actual label in a reversed zigzag. For the existing equal-split path on 77 vertices, the cut is 38 and the final label is 20, giving distance 18. [Endpoint and bridge proofs](lean/GracefulTrees/ShiftedInnerBlock.lean)

Lean also transports either orientation of a bridged exterior path to the hub-first numbering, proves exterior-arm symmetry, and gives a labeling of `(2k,2k,2k+1,2k)` for every positive `k`. [Numbering and family proof](lean/GracefulTrees/InternalNumbering.lean)

The round-four witness search resolves its 7,827 arithmetic misses through 40 with 7,556 exterior bridges, 237 splits, 24 middle extensions, and 10 individual witnesses. Run `python experiments/round5_complete_cover.py --diagnose-round-four 40` with islpy installed to reproduce both the classification and the unbounded calculation.

The full 46-job build passed. The declaration audit accepted only `propext`, `Classical.choice`, and `Quot.sound`. Independent kernel checking passed for `Solution`, `InnerBlock`, `ShiftedInnerBlock`, `InternalCertificates`, and `InternalNumbering`. Both the unrestricted internal-zero theorem and `Solution.five_leaf_trees` were still open at the end of Round 5.

## Round 4 partial results

The unrestricted internal-zero lemma and `Solution.five_leaf_trees : Target_FiveLeafTrees` were both open at the end of Round 4.

For a three-arm spider, let the first two arm lengths be `a,b`. On the third arm the prescribed zero is `m` edges from the hub and `c` edges from the tip.

| Construction | What Lean proves |
| --- | --- |
| Long middle arm | For `(a,b) ≠ (2,2)`, the unit-continuation construction is an alpha labeling with maximum at the tip. It extends to every `c ≥ floor((m+a+b)/2)+3`. [Proof](lean/GracefulTrees/LongMiddle.lean) |
| Long exterior arm | If `(a+m,c) ≠ (2,2)`, an exterior arm of length `b ≥ floor((a+m+c)/2)+1` suffices. The inner-block construction removes `c` from this bound when `a+m ≥ 2`, `floor(c/2) ≤ floor((a+m−1)/2)`, and the required alpha starting value is available. Its bound is `b ≥ floor((a+m−1)/2)+1`. [Half-path proof](lean/GracefulTrees/LongMiddle.lean) · [Inner-block proof](lean/GracefulTrees/InnerBlock.lean) |
| Prescribed tip | A path prefix can preserve a prescribed tip value. The short-middle construction uses this value to put zero at the desired internal vertex. A second construction connects directly to the exterior junction using `floor(c/2)` or `ceil(c/2)` according to the parity of the hub distance. Small junction values and band inversion supply explicit parameter ranges. [Proofs and exact hypotheses](lean/GracefulTrees/ShortMiddle.lean) |

The finite search enumerated all 1,312,000 quadruples with `1 ≤ a ≤ b ≤ 40` and `1 ≤ m,c ≤ 40`. It constructed and checked 1,311,999 complete labelings against the vertex range, every edge difference, and the requested zero position. The remaining quadruple was the previously proved obstruction `(1,1,1,2)`. Twelve positive cases needed individual witnesses. Lean also checked those twelve on the same hub-first spider pattern. [Search](experiments/round4_coverage.py) · [Counts](experiments/round4_coverage.log) · [Individual labelings](experiments/round4_residual.log) · [Kernel certificates](lean/GracefulTrees/InternalCertificates.lean)

A separate scan evaluated just the explicit sufficient inequalities. Those tests left 7,827 positive quadruples in the same box, all with labelings in the broader search. For example, the cut-start construction covers `(k,k,4k,2k)` at the eight tested scales through `k=1024`. The inequalities still miss `(2k,2k,2k+1,2k)` at those same scales. For `k ≥ 2`, the tip-prefix construction needs at least `2k+1` vertices but only `m−1 = 2k` are available. The direct-spine construction requires `k ≤ k−1`, and the exterior inner block has the exceptional order `4k+1`. A blanket arbitrary-label path lemma would be false. Fixing the center of the seven-vertex path to 3 leaves 720 permutations, and none has all six edge differences. The missing step is an unrestricted coverage proof for the labeling constructions. Applying the five-leaf reduction also requires transporting those labelings to the extracted triple-hub patterns. [Range test](experiments/round4_ranges.py) · [Range output](experiments/round4_ranges.log) · [Five-leaf reduction](lean/GracefulTrees/FiveLeafReduction.lean)

The full build passed. The declaration audit accepted only `propext`, `Classical.choice`, and `Quot.sound`. Independent kernel checking passed for the nine changed or new proof modules, including the solution module. The frozen definitions and targets match commit `c08d94d`. [Build](experiments/round4_build.log) · [Axiom audit](experiments/round4_axioms.log) · [Independent checker](experiments/round4_checker.log)

## Round 3 results

**Lean proves every spider with at most five leaves is graceful.** The exported theorem has the frozen type `GracefulTrees.Solution.five_leg_spiders : Target_FiveLegSpiders`. It accepts every nonempty numbered tree satisfying the original spider and leaf-count predicates. [Proof and numbering](lean/GracefulTrees/SpiderExtraction.lean) · [Solution export](lean/GracefulTrees/Solution.lean)

The proof establishes unrestricted Lemmas A and B. It constructs an alpha path with zero at the junction for every pair of nonnegative end distances except `(2,2)`. Three sorted positive arm lengths always admit a graceful labeling with zero at the hub. Empty arms are supported by a separate theorem. [Path arithmetic](lean/GracefulTrees/PathArithmetic.lean) · [Spider arithmetic](lean/GracefulTrees/SpiderArithmetic.lean)

The extraction starts at the branch vertex, or an arbitrary vertex when all degrees are at most two. Connectedness supplies an edge to an uncovered vertex. An internal point of an arm already uses two neighbors, so growth occurs at a tip or at the hub. Once the arms span the tree, their distinct edges exhaust its edge count. Sorting the arm lengths puts the shortest and longest in the alpha path. When both have length two, all five do, and an explicit eleven-vertex labeling covers that case. [Spanning arms](lean/GracefulTrees/SkeletonExtract.lean) · [Frozen target](lean/GracefulTrees/SpiderExtraction.lean)

**Lean proves every tree with at most four leaves is graceful and every five-leaf tree with branch degrees three and four is graceful.** The second theorem accepts both orders of the branch-degree list. Neither theorem requires a supplied numbering, arm-length bound or bridge-length bound. The spider theorem, four-leaf theorem and double-hub theorem are exported under `GracefulTrees.Solution`. [Theorems](lean/GracefulTrees/DoubleHub.lean) · [Exports](lean/GracefulTrees/Solution.lean)

**Two two-edge arms at the degree-three end require an additional construction.** Take a spider with arm lengths `(2,2,m+c)`. Lean constructs a graceful labeling with zero at the vertex on the long arm that is distance `m` from the hub, for all `m ≥ 1` and `c ≥ 0`. For a long continuation, an alpha-labeled core uses a four-vertex block repeatedly to maintain label one at its tip. A three-vertex block then puts zero one vertex before the new tip. For a short continuation, a path from the prescribed zero joins a component whose tip has a prescribed small label. The endpoint formula for the recursive alpha path makes the connecting weight exact. A finite kernel-checked table covers the overlapping small cases. [Internal-zero proof](lean/GracefulTrees/TwoShortInternal.lean) · [Numerical construction](experiments/round3_double_two_tip.py) · [10,000 checked cases](experiments/round3_double_two_tip.log)

At the degree-four end, the shortest and longest of its three exterior arms form the alpha path whenever at least one of those lengths differs from two. The remaining exterior arm and bridge form the long arm of the internally rooted spider. If every exterior arm at both ends has length two, the existing label-one bridge construction applies. [Mixed double-hub placement](lean/GracefulTrees/MixedDoubleHub.lean) · [Case split](lean/GracefulTrees/DoubleHub.lean)

**Lean also constructs a `RealizesPattern` witness for every tree with at most five leaves.** All branch vertices lie on one explicit simple path. In the three-hub case, a path from the third hub cannot first meet the interior of the path between the other two hubs, since that would create a fourth branch vertex. The proof records each outward arm by its attaching vertex and length, builds the corresponding numbered pattern and recovers all original edges. [Three-hub spine](lean/GracefulTrees/TripleSpine.lean) · [Exact numbering](lean/GracefulTrees/SpinePattern.lean)

### Three-hub cases

**Both exterior pairs can have length two.** Take the four-leaf tree with two two-edge arms at each end of a bridge. For every split of that bridge into positive lengths `m` and `l`, Lean proves the existence of a graceful labeling with zero at their junction. The proof orders the two sides by length. The pendant extension then attaches a middle arm of any length at that junction. A separate theorem covers one such exterior pair and an arbitrary opposite pair different from `(2,2)`. These exports use `RealizesPattern` with the indicated three-hub patterns. [Middle-zero and attachment theorems](lean/GracefulTrees/TwoEnds.lean) · [1,275 bridge splits](experiments/round3_two_ends.log)

The construction proves a stronger tip-label fact. In a spider with arm lengths `(2,2,k)`, for every positive `k`, any integer from zero to `k+4` can label the tip of the designated length-`k` arm. For a midpoint label, ten finite path seeds start at four and end at half the order rounded down. A ten-vertex prefix increases that endpoint by five and preserves the starting value. Band reflection covers labels adjacent to the midpoint, and shorter prescribed-tip constructions cover labels near the extremes. [Lean proof](lean/GracefulTrees/TwoEnds.lean) · [Executable construction](experiments/round3_two_ends.py)

**The proposed endpoint-at-cut attack works exactly when the middle arm has length one.** Lean proves this equivalence for all positive bridge and continuation lengths. Starting at cut label `k`, the path must visit `k+1`, then `k-1`, then `k+2`, and continue in that order. Each new required weight must touch an already visited label. Every earlier vertex except the tip has used all its available neighbors. The required internal extreme therefore occurs exactly one edge from the far end. For that unit-arm case, the proof supplies a concrete rooted three-arm labeling, including an ordinary center-zero labeling when its exterior pair is `(2,2)`. [Necessity and sufficiency](lean/GracefulTrees/EndpointCut.lean) · [Unit-middle construction](lean/GracefulTrees/UnitMiddle.lean) · [Independent finite search](experiments/round3_cut_endpoint.log)

A separate bridge construction covers arbitrary middle-arm lengths when one exterior arm is sufficiently long. For an alpha-labeled core with cut `t`, attachment label `x`, and a pendant path of length `b+1`, the exact sufficient inequalities are `t ≤ b+x` and `x ≤ t+b+1`. They ensure that the new path has an allowable starting label. These inequalities can fail for the canonical path even when the spider admits the required zero. For exterior arms `(4,4)`, bridge length one and middle arm three, the canonical path has cut three and attachment label eight. The added four-vertex path would have to start at four. Direct search instead gives the valid hub-first labeling `[12,1,11,2,10,5,8,3,9,0,4,6,7]`, with zero at vertex nine. [General attachment and triple-hub corollary](lean/GracefulTrees/LongExterior.lean)

**The full five-leaf target was open at the end of Round 3.** An explicit Lean equivalence reduces it to graceful labelings for arbitrary numbered trees with branch-degree list `[3,3,3]`. The three-hub constructions above leave cases with a longer middle arm and neither exterior pair equal to `(2,2)`. [Exact reduction](lean/GracefulTrees/FiveLeafReduction.lean) · [Build log](experiments/round3_build.log) · [Axiom and independent kernel checks](experiments/round3_axioms.log)

### Round 3 verification

The package built successfully. The final audit inspected all 4,200 declarations in the 37 imported project modules, including private proof terms and generated declarations. It also printed the individual axiom sets for 248 named declarations. Every project declaration uses at most Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`. Independent `leanchecker` runs passed for all 16 new modules, the three revised dependency modules, and `GracefulTrees.Solution`. [Axiom and checker log](experiments/round3_axioms.log) · [Audit source](lean/GracefulTrees/Verify.lean)

To reproduce the package and axiom checks from the repository root:

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build
lake env lean GracefulTrees/Verify.lean
lake env leanchecker GracefulTrees.Solution
```

## Round 2 results

**The proposed internal-zero Lemma C is false.** Number the hub of the spider with arms of lengths 1, 1, and 3 as vertex 0, the short leaves as 1 and 2, and the long arm as 3, 4, 5. No graceful labeling assigns zero to vertex 3. With that vertex fixed, only 120 permutations remain. Lean proves that distinct vertex labels force a repeated edge weight. The symmetric five-leaf tree where this obstruction occurs from both ends is graceful for **every** length of the middle arm, including the problematic length two. [Impossibility theorem](lean/GracefulTrees/RootObstruction.lean#L25) · [Symmetric family](lean/GracefulTrees/BridgeJoin.lean#L53)

**The exceptional degree-four/degree-three family with all five exterior arms of length two is graceful for every positive bridge length.** The exact theorem is `∀ k, RealizesPattern T (two_edge_double_hub k) → IsGraceful T`, with bridge length (k+1). For the three-arm end, prefix lengths 0, 1, and 2 have explicit certificates with label one at the attachment. From any such labeling on (q) edges, replace each old label (x) by (q+2-x) and append the path with labels (0,q+3,1). The old weights are preserved. The three new weights are (q+1,q+3,q+2), and the new tip again has label one. For the two-arm end, the five-vertex path has labels (4,0,3,1,2) and cut 1. Connecting its middle vertex to the label-one tip gives exactly the missing bridge weight. [Three-edge extension](lean/GracefulTrees/TipOne.lean#L17) · [Base cases and recursion](lean/GracefulTrees/TwoEdgeArms.lean#L21) · [Double-hub theorem](lean/GracefulTrees/TwoEdgeArms.lean#L52)

| Kernel-checked result | Quantifiers |
|---|---|
| [Path with prescribed zero and alpha cut](lean/GracefulTrees/BoundedSpiders.lean#L72) | All (0le d,ele20) except ((2,2)). A separate formula handles (d=1) and arbitrary (e). [Unbounded near-end path](lean/GracefulTrees/EndPaths.lean#L26) |
| [Three-arm spider with hub zero](lean/GracefulTrees/BoundedSpiders.lean#L91) | All (1le ale ble cle20). The equal-arm theorem handles (a=b=c) for arbitrary common length. [Unbounded equal arms](lean/GracefulTrees/ThreeEqualArms.lean#L97) |
| [Five-arm join](lean/GracefulTrees/BoundedSpiders.lean#L96) | A tree realizing the join of the bounded components above is graceful. A five-arm vector other than the all-two vector permits a split with ((d,e)
e(2,2)). The all-two pattern already follows from the Round 1 four-equal-arms theorem. |
| [Bridge followed by a path join](lean/GracefulTrees/BridgeJoin.lean#L35) | Every zero-labeled core and every bridge length (m), with exterior arms (d,ele20) and ((d,e)
e(2,2)). This gives the [bounded-arm double-hub theorem](lean/GracefulTrees/BridgeJoin.lean#L43) for arbitrary (m). |
| [Branch degrees](lean/GracefulTrees/SkeletonDegrees.lean#L132) | For every frozen tree on at least two vertices with at most five leaves, the list of degrees exceeding two is one of `[]`, `[3]`, `[4]`, `[5]`, `[3,3]`, `[3,4]`, `[4,3]`, or `[3,3,3]`. The exact leaf identity is (L=2+sum_{dge3}(d-2)). [Degree identity](lean/GracefulTrees/SkeletonDegrees.lean#L95) |

### Prescribed-root experiments

For (1le a,b,m,cle15), there are 50,625 ordered requests for zero at distance (m) from the hub on the length-(m+c) arm. Of these, 50,624 have a checked witness. Swapping the first two arms reduces the enumeration to 27,000 representatives. The lone failure is ((a,b,m,c)=(1,1,1,2)). Every positive result checks the vertex permutation, edge differences, and location of zero. The unrestricted corrected Lemma C was open at the end of Round 2. [Construction and exhaustive exception check](experiments/round2_roots.py) · [Run output](experiments/round2_roots.log)

### Arithmetic constructions for the two published ingredients

The separate constructor for Lemmas A and B takes arbitrary lengths and uses a fixed number of exceptional base witnesses. Its verification run covered every prescribed endpoint through 150 vertices, every allowed pair of path distances through 100, and every sorted three-arm vector through 50. Combining the constructions produced checked graceful labelings for all 53,130 sorted vectors with at most five arms of lengths at most 20, including the single vertex. The Lean certificate tables above cover the smaller stated ranges. The published mathematical ingredient statements appear as Theorems 2.1 and 3.2. [Arithmetic constructors](experiments/round2_formulas.py) · [Independent checks](experiments/round2_formulas.log) · [Published theorems](https://doi.org/10.1155/jama/5826777)

The endpoint recursion builds an alpha path on (n) vertices beginning at a prescribed low label (r). Write (t=lfloor(n-1)/2
floor). The single excluded positive low label occurs at (n=4r+1). Starting at zero uses the ordinary alternating sequence (0,n-1,1,n-2,ldots). If (2r>t), reflecting the labels within each color class reduces the request to (t-r). For (0<2rle t), use one of two blocks.

- When (n=4r+2) or (n=6r+3), reverse the first (2r+1) vertices of the alternating sequence. The block starts at (r) and ends at zero. Reflect the remaining (m=n-2r-1) vertex labels and shift them up by (r+1). An inner path starting at (r) now begins at (m), so the connecting edge has weight (m).
- In the other cases, take a (2r+2) vertex alternating path and reflect its labels within its two bands. Its endpoints are (r) and (2r+1). Increase the high labels by the inner path order (m=n-2r-2), and put the inner labels in the resulting gap starting at (r+1). An inner path starting at (r) gives connecting weight (m). The two internal weight ranges are (1,ldots,m-1) and (m+1,ldots,n-1).

Both blocks decrease the order, keep the two color classes separated, and avoid the excluded inner order. For an ordinary graceful path starting at the excluded (r), the odd block also works with the complement of a (2r)-vertex alpha path starting at (r-1).

To place zero (d) edges from one end and (ege d) from the other, the usual prefix is the reversed alternating path on (d+1) vertices. Its last vertex has label zero. Insert an (e)-vertex path into its cut, with the first inner label chosen to give connecting weight (e). The code uses a (d+2) vertex prefix when the required endpoint is exceptional or (d=e) is even. For equal even distances, its last two labels are zero and the second-largest label. The construction handles ((3,5)) and ((6,6)) with explicit witnesses. For unequal three-arm lengths, use this alpha path on the shorter arms and insert the longest arm at its hub. The ((2,2,c)) family uses a short table through (c=8), then the alpha-labeled ((2,2,5)) core with an ordinary path starting at label three. [Junction and hub constructions](experiments/round2_formulas.py)

The executable skeleton extractor also reconstructs each original edge from chains of degree-two vertices. Across every unlabelled tree through order 16, it verified all 3,231 qualifying skeletons and lifted the arithmetic labeling to the original vertex numbers for all 352 qualifying spiders. [Extractor](experiments/round2_skeletons.py) · [Run output](experiments/round2_skeletons.log)

### Proof obligations at the end of Round 2

At that checkpoint the repository had no proof of either unrestricted frozen target. The general arithmetic constructors still needed Lean proofs. The branch-degree classification still needs a construction of the vertex numbering and connecting paths required by `RealizesPattern`. The five-leaf target also needs a general replacement for Lemma C and a proof for the triple-hub family with ((2,2)) at both ends and three unrestricted middle lengths.

### Round 2 verification

`lake build` completed on Lean 4.34.0. `Verify.lean` printed the axiom dependencies of 101 declarations. Independent `leanchecker` runs passed for all ten new modules and `GracefulTrees.Solution`. The internal-zero impossibility theorem uses `propext` and `Quot.sound`. The all-two double-hub theorem uses `propext`, `Classical.choice`, and `Quot.sound`. [Build log](experiments/round2_build.log) · [Axiom and independent checker log](experiments/round2_axioms.log) · [Audit declarations](lean/GracefulTrees/Verify.lean#L75)

Reproduce the certificate generation, experiments, and independent verification from the repository root.

```sh
python3 experiments/round2_certificates.py
python3 experiments/round2_roots.py
python3 experiments/round2_formulas.py
python3 experiments/round2_skeletons.py
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean GracefulTrees/Verify.lean
for module in RootObstruction SkeletonDegrees EndPaths ThreeEqualArms Bridge TipOne TwoEdgeArms Round2Witnesses BoundedSpiders BridgeJoin Solution
do
  lake env leanchecker "GracefulTrees.$module" || exit 1
done
```

## Round 1 kernel-checked theorems

All names below are in the `GracefulTrees` namespace. The family theorems conclude the frozen `IsGraceful T`. Their shape hypothesis, `RealizesPattern`, asks for a numbering of the tree's vertices that matches its undirected edges to the specified pattern. It does not ask for graceful labels. The generic construction theorems take labelings of the component patterns as inputs. [Shape definition](lean/GracefulTrees/Pendant.lean#L107) · [Proof that the labeling transfers to the frozen tree](lean/GracefulTrees/Pendant.lean#L122)

| Theorem | Scope |
|---|---|
| [graceful_four_equal_arms_and_path](lean/GracefulTrees/EqualArms.lean#L97) | A spider with leg lengths $(l,l,l,l,k)$, for arbitrary positive $l,k$. The theorem also handles zero lengths as degenerate cases. |
| [graceful_equal_arms_neighbor_extension](lean/GracefulTrees/EqualArms.lean#L124) | Attach a path of any length $k$ to the first vertex of one arm in a four-legged spider of common arm length $l$. For $l\ge2$ and $k\ge1$, this is a five-leaf tree with adjacent hubs of degrees four and three. Both lengths are unbounded. |
| [graceful_four_leaf_core_extension](lean/GracefulTrees/FourLeaf.lean#L79) | Start with four arms, each of length 1–3. They meet at one hub, or two arms meet at each end of a bridge of length 1–3. Attach a path of any length at **any internal vertex**, including a vertex inside an arm or bridge. This covers examples of all three five-leaf skeletons. |
| [graceful_pendant_extension](lean/GracefulTrees/Pendant.lean#L161) | A graceful labeling with zero at the attachment vertex supports a new path of arbitrary length. Each added edge receives the new maximum weight and the new tip receives zero. |
| [graceful_threshold_join](lean/GracefulTrees/Amalgamation.lean#L133) | Join a zero-labeled root to the vertex labeled with the cut value in an alpha-labeled component. Old edge weights in the alpha component increase by exactly the number of edges in the second component. |
| [graceful_zero_alpha_join](lean/GracefulTrees/AlphaReverse.lean#L68) | Join the two zero-labeled roots when the first component has an alpha labeling. Reversing the labels within each side of its cut puts the cut value at the joint. This supplies the joining step in the published five-leg proof. |

For example, the second theorem applies to a four-legged spider with all legs of length 10 and a path of length 100 attached one edge from its hub. This 141-vertex tree follows from the formula and induction alone.

The bounded core theorem quantifies over 324 **ordered** choices of bridge and arm lengths. Across those choices, Lean checks all 2,106 internal attachment vertices by kernel reduction. Symmetric presentations can describe the same unlabelled tree. Python generates the witnesses. Lean checks their label ranges, injectivity, root label, and positive distinct edge weights. [Table proof](lean/GracefulTrees/FourLeaf.lean#L71) · [Generator](experiments/core_certificates.py)

## Computation through 16 vertices

The skeleton census obtained a graceful labeling for every one of its 3,231 shapes. Each witness was checked by sorting the complete vertex-label and edge-weight lists. The counts are for isomorphism classes across orders 1–16. [Census program](experiments/pendant_census.py) · [Counts](experiments/census.log)

| Shape | Count |
|---|---:|
| Single vertex or path | 16 |
| Three-legged spider | 102 |
| Four-legged spider | 121 |
| Two hubs of degree three | 560 |
| Five-legged spider | 113 |
| Hubs of degrees four and three | 945 |
| Three hubs of degree three | 1,374 |

The independent free-tree census produced and validated a graceful labeling for **all 32,508 unlabelled trees through 16 vertices**, including 19,320 at order 16 alone. Among the 32,508 trees were 628 spiders, 27,753 lobsters, and 14,368 lobsters of maximum degree at most four. These categories overlap. The completed run used the C++ search backend, and Python independently validated every witness. [Search backend](experiments/root_search.cpp)

The enumeration generates trees by adding a leaf at every possible vertex of a smaller tree and removing duplicate center encodings. Every nontrivial finite tree can have a leaf removed, which gives completeness by induction on its order. For each order, the program compares the entire set of encodings with at most five leaves against the skeleton census. [Tree enumeration](experiments/tree_census.py) · [Order-by-order results](experiments/tree_census.log)

The separate alpha-join test covered all 113 five-legged spiders through 16 vertices. It joined a path to a three-legged core in 112 cases and checked a direct witness for the five length-two legs. The four-equal-arm formula was also tested at 2,176 combinations of common length, new path length and attachment site. These finite tests corroborate the constructions. [Alpha-join test](experiments/alpha_join.log) · [Equal-arm test](experiments/equal_arms.log)

## A sufficient condition for the five-leaf problem

Take any tree with exactly five leaves. From a leaf, walk to the first vertex of degree three or more. Removing that path except for its attachment vertex leaves exactly four leaves. The attachment vertex is still internal because its degree fell by only one. If the remaining tree has a graceful labeling with zero at that vertex, the pendant-path theorem recovers the original tree for **any** length of the removed path.

This suggests a stronger statement to test: every four-leaf tree admits a graceful labeling with zero at each prescribed internal vertex, in a separate labeling for each choice. The search checked **56,554 of 56,554** such choices across **3,764** four-leaf tree shapes through **22 vertices**. It validated each full labeling and its prescribed zero. The size-independent assertion remains unproved. [Search](experiments/internal_roots.py) · [Counts by order](experiments/internal_roots.log)

## Obstruction to extending an internal bridge

Suppose an old tree has `q` edges and we subdivide one edge of weight `d` by inserting two vertices. If the other old edge weights are preserved, the three replacement weights must be `d`, `q+1` and `q+2`. Their sum has parity opposite to `d`. Along any path, the parity of the sum of the absolute differences equals the parity of the endpoint difference. Therefore **any successful construction of this kind must flip the parity of the endpoint difference**. Keeping both endpoint labels fixed, or shifting or reflecting them together, cannot work. Constructions that alter other edge weights remain possible. [two_vertex_subdivision_flips_parity](lean/GracefulTrees/Subdivision.lean#L7) · [no_fixed_weight_two_vertex_subdivision](lean/GracefulTrees/Subdivision.lean#L17) · [Finite check](experiments/subdivision.log)

## Round 1 remaining gap

For `Target_FiveLegSpiders`, the published construction needs a prescribed-zero alpha labeling of a path and a hub-zero graceful labeling of every three-legged spider. It handles five length-two legs separately. A proof for the frozen predicate also needs to derive the applicable path or spider representation from `FinTree.IsSpider` and the leaf bound. These unrestricted component and representation theorems are still missing here. [Published proof, Theorems 2.1, 3.2 and 3.4](https://doi.org/10.1155/jama/5826777)

There is a further reduction for the degree-four/degree-three skeleton, **as a mathematical inference from the paper**. Removing the two exterior legs at the degree-three hub leaves a four-legged spider with the old hub as a leaf. Theorem 3.3 places zero at that leaf. The two removed legs form a path with the old hub at their junction. Theorems 2.1 and 2.5 then give a graceful join whenever those legs are not both of length two. If both lengths are two, the junction is the exceptional middle vertex of the five-vertex path. This reduction has not been formalized for arbitrary lengths here. The three-hub skeleton also remains unresolved in general. [Published component theorems](https://doi.org/10.1155/jama/5826777)

The proofs do not establish `Target_FiveLeafTrees`, `Target_MaxDegFourLobsters`, `Target_AllLobsters`, `Target_DiameterSixTrees`, or `Target_GracefulTreeConjecture`.

## Round 1 verification

Lean 4.34.0 compiled the public solution. The audit prints each public result's axioms and independently checks the implementation modules and solution with `leanchecker`. The family theorems depend only on Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The frozen definitions and targets match commit `c08d94d`. [Build output](experiments/build.log) · [Exact axiom and checker output](experiments/axioms.log) · [Audit declarations](lean/GracefulTrees/Verify.lean) · [Public imports](lean/GracefulTrees/Solution.lean)

From the repository root, reproduce the computations and proof checks with:

```sh
python3 experiments/core_certificates.py
python3 experiments/pendant_census.py
clang++ -std=c++17 -O3 -shared -fPIC experiments/root_search.cpp -o experiments/root_search.bin
python3 experiments/tree_census.py --native
python3 experiments/internal_roots.py
python3 experiments/equal_arms.py
python3 experiments/subdivision.py
python3 experiments/alpha_join.py
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean GracefulTrees/Verify.lean
for module in Pendant EqualArms CoreWitnesses FourLeaf Amalgamation AlphaReverse Subdivision Solution
do
  lake env leanchecker "GracefulTrees.$module" || exit 1
done
```
