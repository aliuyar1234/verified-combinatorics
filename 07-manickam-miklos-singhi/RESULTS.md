# Manickam–Miklós–Singhi results

## Round 6 universal linear bound

`mms_linear_46982` proves MMS for every positive integer `k` whenever
`n ≥ 46982 k`. The Round 5 coefficient was 326512. The new coefficient
is about 6.95 times smaller and the ratio to the published $10^{46}$
coefficient is about $2.13\times10^{41}$.
[Universal theorem](lean/MMSConjecture/EdgeAccounting.lean) · [Exact integer accounting](experiments/round6_constants.py)

The seed at each end needs error counts from three disjoint ranges.
The path joining the seeds uses a fourth, separate range. A failed short
step can therefore contribute to only one of these counts. This lowers
the short-step coefficient to 4 in both the row and joining inequalities.
Within a sliding window, the proof charges three clockwise blocks and
two reflected blocks. Two pairs of opposite orientations cost 34 colors
each, and the extra clockwise block costs 21 colors.
[Disjoint ranges](lean/MMSConjecture/CyclicIntervals.lean) · [Window accounting](lean/MMSConjecture/EdgeAccounting.lean)

For `k ≥ 14000`, the proof uses endpoint quota ⌊k/18⌋ and aligned quota
⌊k/72⌋. It allows 17823 failed windows and chooses 1395 candidates per
side. The resulting 23491 layers have width `2k`. For smaller `k`, the
existing quadratic theorem suffices. The full build and independent
Solution kernel check passed. The axiom audit checked 165 declarations,
including all 131 from Round 5.
[Build log](experiments/round6_stretch_build.log) · [Axiom and kernel audit](experiments/round6_stretch_axioms.log)

Earlier Round 6 checkpoints reached 96072 with paired seed quotas and
63236 with separate clockwise and reflected counts. Both statements
remain available. [96072 audit](experiments/round6_linear_axioms.log) · [63236 audit](experiments/round6_directional_axioms.log)

## Round 6 six-element subsets

`mms_sixes` proves MMS for every `n ≥ 24`. At sizes 25 and 29, the
kernel checks sign trees with 619 and 127 nodes, respectively. Each leaf
combines negative and nonnegative subset sums with integer coefficients.
The checker verifies those coefficients against the sorted weights and
the nonnegative total. It counts overlapping downsets with an integer
mask whose bitwise OR represents union.

For sizes 26, 27 and 28, `mms_scale` applies an existing theorem to sums
of equal-sized groups and averages over assignments of the weights to the
groups. These cases reduce to `(13,3)`, `(9,2)` and `(14,3)`.
The finite-window theorem extends the five results to every larger size. [Six-element theorem](lean/MMSConjecture/Sixes.lean) · [Scaling proof](lean/MMSConjecture/Divisibility.lean) · [Certificate search](experiments/round6_small.py)

The full build and the independent Solution kernel check passed. The axiom audit covered 158 declarations, including all 131 from Round 5. [Build log](experiments/round6_sixes_build.log) · [Axiom and kernel audit](experiments/round6_sixes_axioms.log)

## Round 6 seven-element subsets

`mms_sevens` proves MMS for every `n ≥ 28`. The finite-window theorem
reduces the proof to six consecutive sizes. Each sign tree branches on
whether the sum of a chosen seven-element subset is nonnegative. At every
leaf, an exact integer combination of the known inequalities rules out
a counterexample.

| Size | Sign-tree nodes | Checked modules |
| ---: | ---: | ---: |
| 29 | 8569 | 55 |
| 30 | 5485 | 34 |
| 31 | 2447 | 15 |
| 32 | 1639 | 12 |
| 33 | 823 | 5 |
| 34 | 627 | 5 |
| **Total** | **19590** | **126** |

The checked-in modules contain the whole proof. On a cold build,
`python3 experiments/round6_regions.py 29 7 --check-jobs 4` checks the
first size with at most four fresh modules per batch. The same command
works for sizes 30 through 34 with Elan on the shell path.
[Seven-element theorem](lean/MMSConjecture/Sevens.lean) · [Certificate checker](lean/MMSConjecture/BlockCertificate.lean) · [Module generator and bounded build](experiments/round6_regions.py)

Together with the earlier theorems, this covers every subset size up to seven whenever `n ≥ 4k`. The full build and 355-declaration axiom audit passed. Independent kernel checks passed for the seven-element theorem and the project. [Full build](experiments/round6_sevens_build.log) · [Axiom and kernel audit](experiments/round6_sevens_axioms.log)

## Round 6 eight-element subsets


### Complete eight-element theorem

`mms_eights : MMS_k8` proves that every list of at least 32 integer weights
with nonnegative total has at least $\binom{n-1}{7}$ nonnegative
eight-element subsets. The finite-window theorem reduces this statement
to sizes 33 through 39. The even-size proof covers 34, 36 and 38, the
pair-group proof covers 39, and the signed-pool certificates cover 33,
35 and 37. [Eight-element theorem](lean/MMSConjecture/Eights.lean) · [Finite-window equivalence](lean/MMSConjecture/Extension.lean)

| Size | Positive counts checked | Cases settled by counting alone | Sign-tree nodes | Exact dual rows |
| ---: | ---: | ---: | ---: | ---: |
| [33](lean/MMSConjecture/Size33K8.lean) | 5–28 | 12 | 2446 | 5275 |
| [35](lean/MMSConjecture/Size35K8.lean) | 5–29 | 8 | 8339 | 23325 |
| [37](lean/MMSConjecture/Size37K8.lean) | 5–31 | 15 | 9052 | 21030 |

The proof fixes the number of strictly positive weights. At most four
positive weights are covered by the sparse-support theorem. At the upper
end, the subsets consisting entirely of positive weights already reach
the target. For a remaining count, the proof partitions the eight-element
subsets by how many positive weights they contain. Each certificate allocates
a portion of each such layer to counting arguments or to a sign tree.
It checks these allocations against the number of distinct subsets in
the layer. [Two-pool averaging](lean/MMSConjecture/Averaging.lean) · [Reduction to positive-entry counts](lean/MMSConjecture/PoolFinish.lean)

The counting arguments use two types of families. In a collection of
cyclic windows, a positive entry occurs at least a certified number of
times and a nonpositive entry occurs at most a certified number of times.
These degree bounds force a minimum number of nonnegative windows. A
second family groups entries into equally sized blocks, may omit
nonpositive entries, and applies an already proved two- or four-element
MMS theorem to the block sums. Independent permutations of the two
sign pools turn both bounds into counts for the original weights.
[Mixed windows](lean/MMSConjecture/PoolMixed.lean) · [Smaller-subset block bounds](lean/MMSConjecture/PoolBlocks.lean)

Where these bounds leave a deficit, the sign tree branches on sums of
groups of positive and nonpositive entries. At each leaf, Lean verifies
an integer combination of the signed inequalities and the count of
subsets forced to be nonnegative. The LP solver supplies candidate
coefficients. The final proofs use exact arithmetic. [Sign inequalities](lean/MMSConjecture/PoolSignGeometry.lean) · [Kernel interpreter](lean/MMSConjecture/PoolWide.lean)

The three compact JSON files replay independently and regenerate all 431
size-specific Lean modules byte for byte. The full Lake build passed.
The axiom audit covered 838 declarations, including all 131 from Round 5.
The independent kernel checker accepted each new size and the complete
solution. The protected definitions and targets matched the Round 5 commit.
[Certificate replay](experiments/round6_support.py) · [Fresh sign-tree search](experiments/round6_support_search.py) · [Lean generator](experiments/round6_support_lean.py) · [Build and kernel checks](experiments/round6_complete8_build.log) · [Axiom audit](experiments/round6_complete8_axioms.log)

To replay or regenerate the certificates from the repository root, run

```sh
python3 experiments/round6_support.py experiments/round6_support_{33,35,37}.json
python3 experiments/round6_support_lean.py experiments/round6_support_{33,35,37}.json --output experiments/target/reproduced
python3 experiments/round6_support_search.py experiments/round6_support_33.json --positive 14
```

### Earlier eight-element checkpoints

`mms_eights_even` proves MMS for all even sizes from 32 onward. Pairing the
weights reduces each case to the four-element theorem on half as many
groups. This covers three of the seven sizes in the exact window for
`MMS_k8`, namely 34, 36 and 38. [Even-size theorem](lean/MMSConjecture/Eights.lean) · [Individual audit](experiments/round6_even_sizes.log) · [Full build](experiments/round6_even_build.log) · [162-declaration audit](experiments/round6_even_axioms.log)

At size 39, group the weights into 16 pairs and seven singles. Consider the
1820 choices of four pairs, each with multiplicity 33, and the 11760
choices of three pairs and two singles, each with multiplicity 13. Lean
proves that at least 43680 of the 212940 weighted choices have
nonnegative sum. Since 43680/212940 equals 8/39, averaging over all
assignments of the 39 weights to groups gives the required number of
distinct eight-element subsets.

The proof checks a 5529-node sign tree with 2765 leaves. Across the leaves
it verifies 37865 integer-weighted rows. A packed digit representation counts
unions of products of dominance boxes. Lean also proves that sorting pair
sums and single weights within their own groups preserves the count.
[Size 39 theorem](lean/MMSConjecture/Size39K8.lean) · [Grouping and averaging](lean/MMSConjecture/GroupScheme.lean) · [Certificate checker](lean/MMSConjecture/GroupSchemeCertificate.lean) · [Reproduce the search](experiments/round6_groups.py)

This settles four of the seven sizes in the exact eight-element window. The remaining sizes at this checkpoint are 33, 35 and 37. The full build and the 222-declaration axiom audit passed, as did independent kernel checks of the size theorem and the project. [Full build](experiments/round6_odd39_build.log) · [Axiom and kernel audit](experiments/round6_odd39_axioms.log)


### Positive entries at size 33

For 33 integer weights with nonnegative total, the eight-element MMS bound
holds whenever at most 10 or at least 23 entries are strictly positive.
The sparse-support theorem covers zero through four positive entries.
With at least 29, the eight-element subsets consisting entirely of positive
entries already meet the target. The remaining twelve counts in these two
ranges have separate counting certificates. [Theorem](lean/MMSConjecture/Support33K8.lean)

Each certificate lists collections of eight-element subsets. Their coverage
of the positive and nonpositive entries guarantees a minimum number with
nonnegative sum. Averaging over permutations within the two sets of indices
then bounds the number of distinct subsets. The certificate checks how much
of each layer it uses, where a layer consists of the subsets with a specified
number of positive entries. Lean checked the combined theorem and its twelve
counting certificates. [Counting proof](lean/MMSConjecture/PoolMixed.lean) · [Integer certificates](experiments/round6_support_33.json) · [Independent arithmetic replay](experiments/round6_support.py)

## Round 6 quadratic bound

`mms_quadratic_three : MMS_QuadBound 3` proves MMS for every positive integer
$k$ whenever $n\ge 3k^2$. The previous coefficient was $33/10$. The exact
theorems for $k\le 8$ handle the small subset sizes. The omission argument
covers every $k\ge 9$. [Universal quadratic theorem](lean/MMSConjecture/QuadraticThree.lean) · [Omission proof](lean/MMSConjecture/QuadraticOmission.lean)

Suppose fewer than the required number of subsets have nonnegative sum.
Every one of the largest $k$ entries then belongs to a negative $k$-subset.
After removing such a subset, the divisible-size theorem supplies at least
$D=\binom{n-2k}{k-1}$ nonnegative subsets that omit that particular entry.
The proof adds this loss over all $k$ entries. A subset taking $j>2$ of them
requires a correction of at most $j-2$ times the largest tail weight.
Its $\binom j3$ triples cover that correction. The total number of marked
triples over all $k$-subsets is exactly
$Q=\binom k3\binom{n-3}{k-3}$. [Counting omitted positions](lean/MMSConjecture/QuadraticCharge.lean) · [Weight inequalities](lean/MMSConjecture/QuadraticWeights.lean) · [Counting marked triples](lean/MMSConjecture/QuadraticTriples.lean)

Put $T=\binom{n-1}{k-1}$ and $H=\binom{n-2k+1}{k-1}$. The weighted count
gives the desired contradiction from two inequalities,
$T\le D+H$ and $kT+Q\le(2k-2)H$. Lean proves both for every $k\ge9$ and
$n\ge3k^2$ using cubic binomial estimates and polynomial inequalities in the
nonnegative integers $k-9$ and $n-3k^2$.
[Binomial budgets](lean/MMSConjecture/BinomialQuadratic.lean)

The full Lake build passed. The independent kernel accepted the quadratic
theorem and the complete solution. The axiom audit checked all 863 public
theorems, including the 131 original ones. It found only `propext`,
`Classical.choice` and `Quot.sound`.
[Build and kernel checks](experiments/round6_quadratic_three_build.log) · [Axiom audit](experiments/round6_quadratic_three_axioms.log)

## Round 5 linear threshold below one million

Lean proves **MMS whenever $n\ge326{,}512k$**. The coefficient is over 2,118 times smaller than the Round 4 coefficient. Relative to the $10^{46}k$ reference, the ratio is about $3.06\times10^{40}$. [Linear theorem](lean/MMSConjecture/EdgeAccounting.lean) · [Reproduce the integer search](experiments/round5_constants.py)

* **Edge multiplicity.** The proof assigns 34 colors to 52 inverse labels. Each of the 18 merged pairs requires incompatible edge dimensions. Lean checks each incompatibility in integer arithmetic and proves that a color and an oriented edge recover the original label. A separate 21-color table works within either orientation. In the cover, the candidate starts have an interior margin. Their shifted starts and the anchors therefore agree on the integer lift whenever they agree modulo $n$. Each slot can coincide with at most one anchor in each of the two blocked-edge roles. This gives a reserve of $30k^2$ per orientation, $60k^2$ combined. [Dimension and color certificates](lean/MMSConjecture/SlotColors.lean)
* **Short steps.** The $2k$ and $3k$ tilings share their first edge. Four distinct slot formulas suffice for every eligible pair. They use six inverse labels per orientation, accounting for the two parities in the $3k$ tiling. At most $13k$ cuts fail the combined short-step condition for large $k$.
* **Disjoint errors.** Each end of a local transverse interval draws its seed errors from its own neighborhood. For an interval at distance $40k$ through $81k$, the sufficient inequalities become $20\delta+2\alpha+10\varepsilon<k$ and $36\delta+\alpha+15\varepsilon<k$. The cover only invokes them inside windows of length $46k$. [Local transverse proof](lean/MMSConjecture/CyclicIntervals.lean)
* **Sliding windows.** Place a $46k$ window at every stride of $2k$. Each cut belongs to at most 23 test windows. With $k\ge98{,}000$ and $\delta=\lfloor k/52\rfloor$, at most $1773k$ cuts fail the endpoint condition. At most 147,108 sliding windows fail the joint budget. Among 163,256 layers the survivors provide four groups of 4,015 candidates and room to separate the inner blocks. These form two disjoint intervals. One contains fewer than $k$ obstructed $2k$-steps and supplies the cover. For $k<98{,}000$ the $3.3k^2$ theorem suffices.

The final build and independent kernel check pass. The axiom audit covers all 131 public theorems, including the 105 Round 1–4 theorems, and reports only `propext`, `Classical.choice` and `Quot.sound`. [Final build and kernel check](experiments/round5_build.log) · [Final axiom audit](experiments/round5_axioms.log)

## Round 5 small sizes and quadratic theorem

Lean proves **MMS for $k=4$ at every $n\ge16$ and for $k=5$ at every $n\ge20$**. The extension theorem reduces the calculation to $n=17,18,19$ and $n=21,22,23,24$, respectively. The sign trees have 7, 5, 5, 33, 23, 17 and 13 nodes in that order. At each leaf, the solver supplies integer coefficients for a linear combination of subset sums. Lean checks both the subset counts and the identity expressing that combination as a nonnegative multiple of the total sum plus nonnegative multiples of adjacent sorted differences. A suffix table counts each family of coordinatewise smaller subsets, and inclusion-exclusion counts their union. The LP solver proposes the certificates. The Lean proofs use integer arithmetic throughout. [Four-element theorem](lean/MMSConjecture/Fours.lean) · [Five-element theorem](lean/MMSConjecture/Fives.lean) · [Certificate search and generator](experiments/round5_small.py)

For every positive $k$, Lean proves **$10n\ge33k^2$ implies MMS**. The coefficient is 3.3. Two cubic binomial estimates, each deleting about $k$ entries, give lower bounds $(544k+320)/(1000k)$ for $D/T$ and $(738k+370)/(1000k)$ for $V/T$. The proof combines the two singleton inequalities while retaining their shared variable $C$. After eliminating the maximum entry’s weight, the resulting polynomial must be negative in a counterexample. Lean proves it is nonnegative on all sixteen subintervals of $0\le C/B\le1$. [Binomial estimates](lean/MMSConjecture/BinomialQuadratic.lean) · [Polynomial certificate](lean/MMSConjecture/SingletonPolynomial.lean) · [Quadratic theorem](lean/MMSConjecture/Quadratic.lean)

## Round 5 first linear checkpoint

Lean proves MMS for every positive $k$ and every $n\ge 3{,}382{,}932k$. This improves the Round 4 coefficient by a factor of 204.52. The proof at commit `95092c4` keeps the existing multiplicity of 52 and the reserve of $120k^2$. It changes how the cover uses the clean windows. [Linear proof](lean/MMSConjecture/EdgeAccounting.lean) · [Window and bridge lemmas](lean/MMSConjecture/Cover.lean) · [Parameter search](experiments/round5_constants.py)

Under a counterexample assumption, fewer than $2k$ starts have a nonnegative interval of length $2k$. Otherwise the blocked-edge count alone supplies all the required edges. Divide the circle into two disjoint bands of length $36{,}771\cdot46k$, allowing unused cuts at the end. One band contains fewer than $k$ obstructed starts.

For $k\ge500{,}000$, set $\delta=\lfloor k/58\rfloor$. Across the circle, at most $3018k$ cuts fail the endpoint condition and at most $53k$ fail the short-step condition. In the selected band at most 19,825 disjoint windows of length $46k$ fail the transverse budget. This leaves 8,473 ordered clean windows for each side of the cover. Inside each clean window, fewer than $k/2$ cuts fail the endpoint condition in its inner block of length $2k$. For any left and right candidate, these two blocks exclude fewer than $k$ residues together. Fewer than $k$ further residues encounter a nonnegative step in the band. One of the $2k$ residues therefore gives a strictly decreasing path between the inner blocks. Local transverse negativity at the two ends completes the connection. The original column accounting applies to the selected candidates. For smaller $k$, the existing quadratic bound suffices.

The first Round 5 checkpoint audited 111 theorems. The small-size and quadratic checkpoint audited 126, including all 105 prior theorems. [Bonus build and kernel check](experiments/round5_bonus_build.log) · [Bonus axiom audit](experiments/round5_bonus_axioms.log)

## Round 4 exact small sizes

Lean proves MMS for every $n\ge12$ with $k=3$. Only $n=13,14$ need separate certificates. For each size, a single branch on the sign of a triple gives two cases. A nonnegative triple forces every triple with coordinatewise smaller sorted indices to be nonnegative. Lean counts these families and checks the resulting inequalities against the total sum. [Triple certificates](lean/MMSConjecture/Triples.lean)

For $3\le k\le8$ and all $4k<n<5k$, an exact Python sweep found the star count to be the minimum among weights taking at most three distinct values. After sorting and centering, each such vector is specified by two prefix lengths and one mixing parameter. The sweep checks every open interval between sign changes using rational arithmetic. Ties can only increase the count. For $k=8$, this covers all seven sizes $33$ through $39$ within the stated weight class. The unrestricted $k=8$ target remains open here. [Reproduce the sweep](experiments/round4_small_k.py)

## Round 4 quadratic theorem

Lean proves MMS for every $k\ge1$ and every $n$ satisfying $2n\ge7k^2$. The coefficient falls from 3.8 to **3.5**. The proof separates the qualifying sets that meet the first $k$ entries exactly once (count $I$) and those whose unique entry in that prefix is the maximum (count $J$). Both families have weight at most $C=x_1+x_{k+1}+\cdots+x_{2k-1}$, while arbitrary sets can have weight $B=x_1+\cdots+x_k$. Their signed masses yield two inequalities with discounts $I(B-C)$ and $J(B-C)$. Under the counterexample assumption, the first forces a lower bound on $x_1/B$ and the second contradicts the binomial estimates. The finite certificate handles $k\ge4$. The exact binomial remainder criterion settles the extra case $(n,k)=(32,3)$. [Singleton proof](lean/MMSConjecture/Quadratic.lean) · [Binomial estimates](lean/MMSConjecture/BinomialQuadratic.lean) · [Remainder criterion](lean/MMSConjecture/Deletion.lean)

At $k=1000$ the two capacity inequalities alone allow normalized values below one at coefficients 3.2 and 3, even with exact binomial ratios. These are feasibility checks on the inequalities. A proof at those coefficients still needs additional information about the weights or their qualifying subsets. [Exact-rational experiment](experiments/round4_quadratic.py)

## Round 4 linear theorem

Lean proves MMS for every $n\ge691{,}876{,}098k$. This reduces the Round 3 coefficient by a factor greater than 2.1 million. The proof uses two cut conditions. An endpoint cut must supply many usable pairs. An intermediate cut used only to advance the prefix sum needs one usable pair. For $k\ge100000$, at most $2964k$ cuts fail the endpoint condition with $\delta=\lfloor k/56\rfloor$, and at most $53k$ fail the short-step condition. If the packed window contains $\alpha$ endpoint failures and $\varepsilon$ short-step failures, the sufficient inequality is $36\delta+2\alpha+28\varepsilon<k$. The two aligned endpoint blocks are disjoint, so their combined charge is at most $\alpha$. Packing with this weighted budget takes 20,754 windows with 8,322 candidates per side, giving $20754(4\cdot8322+49)=691876098$. The quadratic theorem covers the remaining small $k$. [Joint-window proof](lean/MMSConjecture/Cover.lean) · [Linear theorem](lean/MMSConjecture/EdgeAccounting.lean)

The Lean proof uses a universal multiplicity cap of 52. A separate polyhedral reduction and exact enumeration give **21 clockwise and 34 combined** for these labeled slot occurrences. For example, $k=16$ already attains both maxima. A cap of 30 for the combined orientations would therefore require changing the accounting or the slots. [Reproduce the enumeration and packing costs](experiments/round4_constants.py)

To see why a finite check suffices, fix the target edge dimensions $(a,b)$ and write $u=a$ clockwise or $u=k-a$ after reflection. The inverse formulas for $(i,j)$, covering all slot types, are

$$
(u,b),\quad(k-b,u),\quad(2(k-b)-e,u),\quad(2u+e,k-b),\quad
(2b+e,u-2b-e),\quad(i,k-b-i)\text{ with }i=2(k-u-b)-e,\quad(2k-u-b,u),
$$

where $e\in\{0,1\}$ selects the inverse of a halving operation. The starting cut is then unique modulo the period. At any integer witness, fix every active orientation, slot, half choice and sum branch. Their common feasible region in $(k,a,b)$ is a pointed polyhedron: use $1\le a,b<k$, $2\le i<k$, $1\le j<k$, and the chosen inequality $i+j\le k-1$ or $i+j\ge k+1$. After substitution every coefficient of $a,b$ has absolute value at most two and every constant has absolute value at most three. Consequently each two-by-two minor in the $a,b$ columns has absolute value at most eight. Cramer's rule bounds the $k$ coordinate of every vertex by $3\cdot3\cdot8=72$ (the nonzero integer determinant in the denominator has magnitude at least one). Each extreme recession ray has an integer generator given by the cross product of two active facet normals, with $k$ coordinate at most eight. Express the witness as a convex combination of vertices plus a nonnegative combination of at most three such generators. Subtract the integer part of each ray coefficient times its generator. This leaves an integer point in the same region with $k\le72+3\cdot8=96$. Every originally active slot still contributes there. For $k<3$ there are no eligible pairs, and enumeration through 96 attains the maxima above. This reduction is separate from the kernel-checked MMS bound.

### Single-budget checkpoint

Lean proves MMS whenever $n\ge 8{,}869{,}068{,}000k$, an improvement by a factor of over 164,000 on the Round 3 coefficient. The theorem holds for every positive $k$, including every residue class of $n$. [Linear proof](lean/MMSConjecture/EdgeAccounting.lean)

Write $Y$ for the surviving sums, $G$ for the unblocked rows, $g$ for the number of blocked rows, and $h$ for the maximum loss from any unblocked row. The new estimate is $3k\le 4|Y|+2g+8h$ when $2g+4h<k$. Orient $a\to t$ when $t-a\in B$. Inside $G\setminus Y$ every row has at most $h$ outgoing edges, so the sign-cover property gives $|G\setminus Y|\le 2h$. Inside $C=G\cap Y$ every row misses at most $|Y|+h-|B|$ outgoing edges. Counting the two orientations, allowing for the $2|B|-k$ mutual neighbors of each row, gives $|C|\le 2|Y|+2h-k$. Adding the inequalities and using $|G|\ge k/2-g$ proves the estimate. [Row-wise theorem](lean/MMSConjecture/RestrictedSumset.lean)

The majority-direction map charges each failed image to a distinct input. The resulting row bounds are $g=2\delta+3\beta$ and $h=4\delta+2\beta$. The layers used to join the forward and reverse seeds occupy disjoint blocks inside one packed window. Their combined loss is at most the window's total budget $\beta$. Together the inequalities require $36\delta+32\beta<k$. The inverse slot labels distinguish the branch and parity only where the slot's two dimensions require them. There are 26 labels per orientation. The reserve bound stays at $120k^2$ per column. [Transverse proof](lean/MMSConjecture/CyclicIntervals.lean) · [Slot labels](lean/MMSConjecture/LinearIntervals.lean)

The certificate uses $\delta=\lfloor k/53\rfloor$, $\beta=\lfloor k/100\rfloor$, 7,884 candidates on each side and 280,800 packed windows. Its coefficient is $280800(4\cdot7884+49)$. For $k<100000$ the existing quadratic theorem suffices. [Parameter search](experiments/round4_constants.py) · [Build and kernel check](experiments/round4_build.log) · [Axiom audit](experiments/round4_axioms.log)

## Round 3 quadratic theorem

For every positive integer $k$, MMS holds whenever $5n\ge 19k^2$. The coefficient is **3.8**, down from the repository’s previous **5.96**. Both integer targets, `MMS_QuadBound 4` and `MMS_QuadBound 5`, follow. The theorem includes the endpoint and every residue class of $n$. [Lean proof](lean/MMSConjecture/Quadratic.lean) · [Finite binomial certificate](lean/MMSConjecture/BinomialQuadratic.lean)

Two counts sharpen the argument. First, each qualifying set omitting the maximum has weight at most $B-a+x_{k+1}$, where $B=x_1+\cdots+x_k$ and $a=x_1$. Under the contradiction hypothesis that fewer than $\binom{n-1}{k-1}$ sets qualify, at least $D=\binom{n-2k}{k-1}$ qualifying sets omit that maximum. This cancels the $-a$ in the signed sum over sets meeting the first $2k-1$ entries. Second, sets using at least two of the first $k$ entries have signed mass at least $(k-1)\binom{n-k-1}{k-2}B$. Since each set has weight at most $B>0$, at least $(k-1)\binom{n-k-1}{k-2}$ of these multi-hit sets qualify. Subtracting that count tightens the estimate for sets meeting the first $k$ entries exactly once. Third-order binomial inequalities give a finite certificate for $k\ge4$. The existing cubic theorem handles $k=1,2,3$.

[Round 3 build](experiments/round3_build.log) · [Round 3 axiom audit](experiments/round3_axioms.log)

## Round 3 linear proof

**Initial density bootstrap proved.** For every cyclic group of order $k$, suppose $A$ and $B$ each contain at least one of $x,-x$ for every $x$. After at most $k^2/10000$ pairs are deleted from $A\times B$, the remaining sums cover at least $3k/5$ residues. With up to $k^2/148$ deletions they cover at least $320k/629$ residues. The latter estimate drives the strongest linear bound. The proof uses direct counting. It holds for composite orders and includes the self-inverse residues. [Lean theorem](lean/MMSConjecture/RestrictedSumset.lean)

Let $Y$ be the surviving sums. At least $0.49k$ elements $a$ of $A$ have translates $a+B$ missing at most $k/100$ elements from $Y$. Call them good rows. Direct an edge from row $a$ to row $t$ when $t-a\in B$. Each pair has an edge in at least one direction. Some good row reaches at least half the good rows. Write $P$ for those neighbors. Every row in $P$ misses at most $|Y|+2k/100-|B|$ outgoing edges into $P$, by comparing its translate to the first row's translate. Each row has exactly $2|B|-k$ mutual neighbors in the whole group. Counting edges in both directions inside $P$ gives $|P|\le 2(|Y|+2k/100-|B|)+2|B|-k$. Since $|P|\ge 0.245k$, this implies the claimed density.

**Cyclic transfer and local estimates proved.** The cyclic family has the uniformity and regularity needed to turn a local count of $k(k-1)^2$ nonnegative double intervals into MMS. In the clockwise slot construction, a given edge can occur at most 60 times over the entire circle. The estimate uses the slot index, branch and parity and accounts for wraparound. Given the lifted restricted-sum reachability hypothesis, the $2k$ and $3k$ steps transfer the initial density into a single window, losing at most two window budgets. Given transverse negativity for good cuts at distances from $L$ to $2L+k$, a good cut in each window of length $k$ extends the conclusion to all larger distances. [Transfer and transverse lemmas](lean/MMSConjecture/CyclicIntervals.lean) · [Slot multiplicity](lean/MMSConjecture/LinearIntervals.lean)

**Transverse inequality proved for the actual slots.** Define a failed pair at a cut to be an invalid pair or one whose replacement slots contain a nonnegative edge. A good cut has at most $k\delta$ failed clockwise pairs and at most $k\delta$ failed reflected pairs. Suppose each window of $k$ cuts contains at most $\beta$ bad cuts and $148(12\delta+5\beta)\le k$ with $33966\beta<11k$. Then the prefix sum decreases strictly between any two good cuts at distance at least $40k$ inside the interval. This conclusion is independent of its total length. The proof chooses directions by the majority sign of the gaps, aligns two consecutive windows for the second step, and charges every deleted pair to failed slots or bad cuts. The forward and reflected seed sets meet for lengths from $40k$ to $81k$. Splitting at intermediate good cuts covers the larger lengths. [Transverse theorem](lean/MMSConjecture/CyclicIntervals.lean)

**Global cover.** Each stride-$2k$ column either has a nonnegative $2k$ interval or has an entire column of bad candidate endpoint cuts on one side. For a fixed slot shape and one blocked-edge shape, a column can intersect the charged starts at most twice, including across the cyclic seam. [Cover lemmas](lean/MMSConjecture/Cover.lean)

The packing lemma finds a clean window from a global budget of marked cuts. Every cyclic weighting has an integer prefix-sum lift whose increment over one period is the total weight. Each lifted double-interval weight equals the weight of its actual translated pattern. [Packing lemma](lean/MMSConjecture/Cover.lean) · [Weight transfer](lean/MMSConjecture/CyclicWeights.lean)

**Unconditional linear theorem.** For every positive integer $k$, MMS holds for $n\ge 1457206520158080\,k$. A blocked column charges $(k-1)^2$ jobs, with at most two charges per reserved positive edge. For each remaining column, one whole side consists of bad cuts. Removing the visits to reserved edges costs at most $120k^2$ visits per column. All the remaining visits charge positive edges with multiplicity at most 120 over the whole circle, including the reflected slots. This yields the required $k(k-1)^2$ distinct labeled nonnegative edges. The proof packs clean windows and uses the quadratic result for $k<10^{12}$. [End-to-end proof](lean/MMSConjecture/EdgeAccounting.lean)

The final parameters are $\delta=\lfloor k/2336\rfloor$ and $\beta=\lfloor k/3088\rfloor$, with 420,660 candidate cuts per side and 865,998,720 packed windows. Their packing cost is $865998720(4\cdot420660+49)=1457206520158080$. The first linear checkpoint with $C=419908824373842000000$ remains exported. The exact parameter search minimizes the threshold within the integer reciprocal budgets and packing formula used by this certificate. Publication priority and optimality among all MMS proofs are unverified. [Reproduce the constant search](experiments/round3_constants.py)

The clean build and kernel audit cover all 90 public theorems, including all 60 from Rounds 1 and 2. Both strongest bounds depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Build](experiments/round3_build.log) · [Axiom audit](experiments/round3_axioms.log)

## Round 2 quadratic theorem

For every positive integer $k$, MMS holds whenever $25n\ge149k^2$. The coefficient is **5.96**, so the integer target `MMS_QuadBound 6` holds. This reduces the $8$ of Chowdhury, Sarkis and Shahriari by **25.5%**. The 2026 paper by Džavoronok also lists $8k^2$ in its account of published bounds. A targeted literature search found no stronger universal quadratic coefficient. Priority remains unconfirmed. [Rational theorem](lean/MMSConjecture/Quadratic.lean#L386) · [Integer target](lean/MMSConjecture/Quadratic.lean#L391) · [CSS paper](https://arxiv.org/abs/1309.2212) · [Džavoronok, introduction](https://arxiv.org/html/2605.22708v1#S1)

Write $T=\binom{n-1}{k-1}$, let $B$ be the sum of the largest $k$ weights and let $a$ be the largest weight. Suppose fewer than $T$ subsets qualify. Deleting a negative subset through $a$ and trimming to a multiple of $k$ leaves at least $D=\binom{n-2k}{k-1}$ qualifying subsets off the star. The first moment of the star then gives $35a\le10B$. Next consider sets containing exactly one of the top $k$ entries. Summing their weights gives $35C\ge24B$ for their maximum weight $C$. The first $2k-1$ entries therefore sum to $U=B+C-a\ge49B/35$. The signed sum over all sets meeting this prefix is at least $DU$. Since $35D\ge25T$ and $25\cdot49=35^2$, it is at least $TB$. But fewer than $T$ sets qualify and every set has weight at most $B$, with $B>0$. This contradiction proves the theorem.

The sharper coefficient comes from keeping the second and third differences in Pascal's identity when bounding the binomial losses. All inequalities are finite, including their endpoints. The existing cubic theorem supplies the cases $k=1,2,3$. The earlier $41/6$ and integer-seven results remain exported. [Finite binomial estimates](lean/MMSConjecture/BinomialQuadratic.lean#L123) · [Earlier rational theorem](lean/MMSConjecture/Quadratic.lean#L397) · [Integer seven](lean/MMSConjecture/Quadratic.lean#L402)

The clean build finished with zero warnings. The audit covers all **60 public theorems**, including all 42 from Round 1. Both sharp quadratic theorems report exactly `[propext, Classical.choice, Quot.sound]`. [Build output](experiments/round2_build.log) · [Complete axiom output](experiments/round2_axioms.log)

## Round 2 linear proof investigation

The displayed clockwise construction in the supplied preprint fails its length-$3k$ implication at $k=2$, $i=j=1$. Its five distinct legal edges have starts $0,1,4,5,6$, and each consists of its start and the point two places later. Give positions $0,1,2,3,5$ weight $-1$, position $4$ weight $5$, position $6$ weight $-7$, and positions $7,8$ weight $-1$. All five edge sums are negative, while the first six weights sum to zero. The witness concerns the displayed local lemma. [Preprint construction](ref/pokrovskiy/MMSConstruction.tex#L23) · [Lean witness](lean/MMSConjecture/LinearIntervals.lean#L115)

The replacement construction uses at most 15 clockwise slots per pair. For $2\le i<k$, $1\le j<k$, $i+j\ne k$, every slot is a genuine double interval. If all its weights are negative, the intervals of lengths $2k$, $3k$, and $4k$ are negative. Depending on the sign of the inner interval of length $j$, the construction also proves negativity for length $4k+j$ or $5k-j$. A slot number, its branch, and the parity of $i$ uniquely recover the triple $(v,i,j)$ from the edge on the integer lift. [Validity](lean/MMSConjecture/LinearIntervals.lean#L31) · [Size](lean/MMSConjecture/LinearIntervals.lean#L40) · [Injectivity](lean/MMSConjecture/LinearIntervals.lean#L45) · [Five interval inequalities](lean/MMSConjecture/LinearIntervals.lean#L85)

For the proposed repeated growth step, if $A,B\subseteq\mathbb Z/k\mathbb Z$ and $|A|+|B|\ge k+d$, then deleting pairs from $A\times B$ costs at least $d$ pairs for every residue missing from the resulting sumset. Thus a density excess of $k/20$ and a deletion budget of $k^2/1000$ leave at most $k/50$ residues missing. The result applies to every modulus and uses an elementary count. It requires an initial density excess. [Cyclic sumset theorem](lean/MMSConjecture/RestrictedSumset.lean#L79)

**Linear gap at the Round 2 checkpoint.** The supplied first growth step starts with two sets of density at least one half. This gives $d=0$ in the proved lemma. A bootstrap to strictly larger density, the cyclic cover and reachability estimates for the replacement slots (including discarded pairs), and their transfer to the global edge count were still open at that checkpoint. Round 3 proves the unconditional linear threshold above.

## Exact minimum with few positive coordinates

Let $p$ be the number of **strictly positive** coordinates of an integer vector of length $n$ with nonnegative total. For $p,k\ge1$ and $pk\le n$, the exact minimum number of nonnegative $k$-subsets is

$$
\binom{n-1}{k-1}+\binom{p-1}{k}.
$$

Lean proves both the lower bound for every qualifying vector and the existence of a vector attaining it in the original `Fin n → Int` model. For example, at $n=33,k=8$, the exact minimum is 3,365,856 for **each** fixed support size $p=1,2,3,4$. The proof allows arbitrary magnitudes, repeated values and zero coordinates. At $n=73,k=8,p=9$, the minimum exceeds the ordinary MMS target by exactly one. See `MMSConjecture.fixed_positive_minimum` below.

**Proof.** Separate the $p$ positive weights from the $q=n-p$ others. Look at subsets using $s>0$ positives and $t=k-s$ others. Arrange the $p$ positives on a circle and make one row from each cyclic window of $s$ positives. Give each row its own disjoint group of $t$ nonpositive entries. This is possible when $pt\le q$. Each positive occurs in $s$ rows. If fewer than $s$ rows have nonnegative sum, the negative-sum rows collectively cover every positive at least once, and use each nonpositive entry at most once. Their total must therefore be at least the whole vector's nonnegative total. This contradicts their negative sums.

Independently averaging the two pools gives at least $\binom{p-1}{s-1}\binom{q}{t}$ nonnegative subsets in that layer. The hypothesis $pk\le n$ supplies room for every layer. Every all-positive subset already qualifies, contributing the extra $\binom{p-1}{k}$ above the star count. For equality take one coordinate $qk+k^2+1$, $p-1$ coordinates of weight 1 and $q$ coordinates of weight $-k$. Exactly the subsets containing the large coordinate and the all-positive subsets avoiding it qualify.

**Prior work.** Manickam and Miklós explicitly discuss the low-support case $n=mk+1$. Chiaselotti, Infante and Marino study the minimum for a prescribed number of *nonnegative* entries and identify a gap in an earlier claimed formula. The layer bound here also applies to a chosen nonnegative pool with a complementary nonpositive pool. The primary sources checked establish related cases. Priority of the precise two-pool inequality and the general exact formula remains unverified. [Manickam and Miklós, §3](https://www.researchgate.net/publication/284572884_On_the_number_of_nonnegative_partial_sums_of_a_nonnegative_sum_in_Combinatorics_Eger_1987_Colloq) · [Chiaselotti, Infante and Marino, Remark 1.1](https://arxiv.org/pdf/math/0610977)

## Unrestricted results and remaining targets

- **Divisibility.** MMS holds whenever $n,k>0$ and $k\mid n$. In particular $n=4k$ is settled for *every* $k$. The unrestricted statement in the assignment allowing $n=0$ fails at $(0,1)$ under the protected definitions.
- **Small sizes.** MMS holds for $k=1,n\ge1$ and for $k=2,n\ge6$. The extension from $n$ to $n+k$ reduces an exact $4k$ threshold to the $k-1$ sizes strictly between $4k$ and $5k$. For $k=8,9,10$ these are respectively $33\ldots39$, $37\ldots44$ and $41\ldots49$. The equivalences are proved. The unrestricted cases in those windows are unresolved here. [Manickam and Miklós, Lemma 4](https://www.researchgate.net/publication/284572884_On_the_number_of_nonnegative_partial_sums_of_a_nonnegative_sum_in_Combinatorics_Eger_1987_Colloq)
- **General upper bound.** MMS holds when $n\ge k+k(k-1)(k+(n\bmod k))$, in particular when $n\ge k+k(k-1)(2k-1)$. The argument counts nonnegative subsets containing a maximal coordinate, then finds more among the residual entries after deleting a negative subset containing that maximum. Its cubic worst-case growth is weaker than the published $8k^2$ theorem. [Chowdhury, Sarkis and Shahriari](https://arxiv.org/abs/1309.2212)
- **Below the conjecture threshold.** For $k\ge3,\ 2k<n<3k$, take three entries $n-3$ and all others $-3$. The total is zero and a subset qualifies exactly when it contains at least two of the three positive entries. In particular the condition $pk\le n$ cannot be dropped even at $n=3k-1,p=3$. At $n=3k+1$, taking three entries $-(n-3)$ and the others 3 yields exactly $\binom{3k-2}{k-3}$ fewer qualifying subsets than MMS requires.
- **Round 1 objectives.** Both the full conjecture and an improved universal linear constant were open at that checkpoint. The cyclic construction used in the sparse proof depends on identifying the sign pools. Above $pk=n$, the singleton-positive layer runs out of disjoint negative slots. Pokrovskiy's double-interval example at $n=5(k-1)$ separately rules out recovering the $4k$ threshold by adjusting constants in that construction alone. With the other published parameters fixed, the bad-vertex count on line 65 of the local proof requires $C_0\ge C_1(C_3+4C_2)/(\epsilon_0\epsilon_1)=110(28+4\cdot10^{16})10^{27}$. Changing $C_0$ alone therefore leaves the same order of magnitude. The layer argument above uses a different incidence construction but requires sign information. [Pokrovskiy, discussion](ref/pokrovskiy/MMSDiscussion.tex) · [Averaging proof](ref/pokrovskiy/MMSAveraging.tex)

## Compiled search

The deterministic Rust runs used exact unsigned 128-bit counts. Both reproduced byte-for-byte. Independent grouped dynamic programming in Python verified the count, total weight and target for all 218 saved row winners. Evaluation counts include repeated proposals.

| Run | Parameters | Evaluations | Findings |
|---|---|---:|---|
| Structured weights | $k=8,9,10,12,15,20$, all $3k-1\le n\le4k+2$ | 397,516 | 17 parameter pairs below target, all below $4k$. The minimum found equals the target at all 18 tested pairs at or above $4k$. |
| Fixed positive support | Same six $k$, $n=3k-1,4k,4k+1,4k+2$, each $p=2,3,4,5,6$ | 36,000 | Eight rows below target, all at $3k-1$. None of the 90 rows at or above $4k$ fell below target. |

The structured search enumerated all two-level multiplicities and perturbed up to six exceptional entries against two background groups. It centered each raw vector as $x_i\gets n x_i-\sum_j x_j$. The fixed-support search used independently variable integer entries on both sides, with equal positive and negative total magnitude. It used near-equal, dominant-positive and irregular-negative starting shapes, then transferred mass between coordinates of the same sign. Counts came from a negative-subset histogram and enumeration of the positive masks. Brute force on small vectors checked that counter before the search. A heuristic minimum at $p=5$ or 6 near $4k$ supplies only experimental evidence.

| $k$ | Structured run, all $n$ below target | Fixed-support run, all $(n,p)$ below target |
|---:|---|---|
| 8 | 23, 25 | (23,3) |
| 9 | 26, 28 | (26,3), (26,6) |
| 10 | 29, 31, 32 | (29,3) |
| 12 | 35, 37, 38 | (35,3) |
| 15 | 44, 46, 47 | (44,3), (44,6) |
| 20 | 59, 61, 62, 63 | (59,3) |

For example, at $n=25,k=8$, three weights $-22$ and twenty-two weights 3 have total zero. The search gives 319,770 qualifying subsets against a target of 346,104. All experimental minima and below-target counts, including weights and evaluations, are in the raw logs. [Rust source](experiments/search_mms.rs) · [Structured log](experiments/search.log) · [Fixed-support log](experiments/support_search.log)

## Public theorem inventory

The module imported by the library root is [Solution.lean](lean/MMSConjecture/Solution.lean). The following locations give the declaration line. All names belong to `MMSConjecture`.

| Declaration | File and line | Statement |
|---|---|---|
| `MMSConjecture.count_step` | [Averaging.lean:119](lean/MMSConjecture/Averaging.lean) | Split the count according to inclusion of the first weight. |
| `MMSConjecture.binom_gt` | [Averaging.lean:232](lean/MMSConjecture/Averaging.lean) | A binomial coefficient vanishes when the lower index exceeds the upper. |
| `MMSConjecture.count_weights` | [Averaging.lean:275](lean/MMSConjecture/Averaging.lean) | Identify counting on a list of weights with the canonical index count. |
| `MMSConjecture.mms_of_uniform_incidence` | [Averaging.lean:288](lean/MMSConjecture/Averaging.lean) | Transfer a local lower bound using uniform edges and the numerical incidence identity. |
| `MMSConjecture.int_sum_perm` | [Averaging.lean:340](lean/MMSConjecture/Averaging.lean) | Permuting integer weights preserves their sum. |
| `MMSConjecture.mms_of_regular_hypergraph` | [Averaging.lean:372](lean/MMSConjecture/Averaging.lean) | Transfer MMS from a positive-degree regular k-uniform hypergraph. |
| `MMSConjecture.layer_of_incidence` | [Averaging.lean:440](lean/MMSConjecture/Averaging.lean) | Independent averaging on two pools transfers a local lower bound to one layer. |
| `MMSConjecture.countAt_replicate` | [Counterexamples.lean:5](lean/MMSConjecture/Counterexamples.lean) | Exact thresholded count for identical weights. |
| `MMSConjecture.binom_ratio` | [Counterexamples.lean:29](lean/MMSConjecture/Counterexamples.lean) | Adjacent-binomial ratio as an exact multiplication identity. |
| `MMSConjecture.not_mms_between_two_three` | [Counterexamples.lean:59](lean/MMSConjecture/Counterexamples.lean) | Disproof for every k ≥ 3 and 2k < n < 3k. |
| `MMSConjecture.not_mms_three_mul_sub_one` | [Counterexamples.lean:75](lean/MMSConjecture/Counterexamples.lean) | Disproof at 3k−1 for k ≥ 3. |
| `MMSConjecture.three_negative_deficit` | [Counterexamples.lean:79](lean/MMSConjecture/Counterexamples.lean) | Binomial identity giving the exact 3k+1 deficit. |
| `MMSConjecture.not_mms_three_mul_add_one` | [Counterexamples.lean:98](lean/MMSConjecture/Counterexamples.lean) | Disproof at 3k+1 for k ≥ 3. |
| `MMSConjecture.linear_bound_ge_four` | [Counterexamples.lean:117](lean/MMSConjecture/Counterexamples.lean) | Every valid integer linear constant is at least 4. |
| `MMSConjecture.sublistsOfLen_length` | [Defs.lean:42](lean/MMSConjecture/Defs.lean) | Number of fixed-size sublists (pre-existing). |
| `MMSConjecture.kSubsets_length` | [Defs.lean:53](lean/MMSConjecture/Defs.lean) | Number of fixed-size index subsets (pre-existing). |
| `MMSConjecture.mms_of_divisible_remainder` | [Deletion.lean:151](lean/MMSConjecture/Deletion.lean) | Deletion criterion for 2 ≤ k and 0 < m, with k dividing m, m+k ≤ n and k(k−1)(n−m) ≤ n−k. |
| `MMSConjecture.mms_remainder_bound` | [Deletion.lean:215](lean/MMSConjecture/Deletion.lean) | Unrestricted sufficient threshold retaining the remainder of n modulo k. |
| `MMSConjecture.mms_cubic_bound` | [Deletion.lean:239](lean/MMSConjecture/Deletion.lean) | Residue-independent cubic threshold. |
| `MMSConjecture.mms_of_dvd` | [Divisibility.lean:76](lean/MMSConjecture/Divisibility.lean) | MMS for positive n and k with k dividing n. |
| `MMSConjecture.mms_four_mul` | [Divisibility.lean:111](lean/MMSConjecture/Divisibility.lean) | MMS at n = 4k for every positive k. |
| `MMSConjecture.mms_one` | [Divisibility.lean:114](lean/MMSConjecture/Divisibility.lean) | MMS for singletons on a nonempty ground set. |
| `MMSConjecture.not_mms_zero_one` | [Divisibility.lean:117](lean/MMSConjecture/Divisibility.lean) | The empty-ground-set exception at k = 1. |
| `MMSConjecture.mms_add_k` | [Extension.lean:101](lean/MMSConjecture/Extension.lean) | Extend MMS at m to m+k for 0 < k ≤ m. |
| `MMSConjecture.mms_window_iff` | [Extension.lean:150](lean/MMSConjecture/Extension.lean) | Reduce a fixed-k conjecture to the open window (4k,5k). |
| `MMSConjecture.mms_k8_iff` | [Extension.lean:166](lean/MMSConjecture/Extension.lean) | Reduce the protected k=8 target to sizes 33 through 39. |
| `MMSConjecture.mms_k9_iff` | [Extension.lean:170](lean/MMSConjecture/Extension.lean) | Reduce the protected k=9 target to sizes 37 through 44. |
| `MMSConjecture.mms_k10_iff` | [Extension.lean:174](lean/MMSConjecture/Extension.lean) | Reduce the protected k=10 target to sizes 41 through 49. |
| `MMSConjecture.countAt_perm` | [Order.lean:5](lean/MMSConjecture/Order.lean) | Permutation invariance at any counting offset. |
| `MMSConjecture.nonnegKSubsetCount_perm` | [Order.lean:27](lean/MMSConjecture/Order.lean) | Permutation invariance for the original Fin-indexed count. |
| `MMSConjecture.list_weights` | [Order.lean:33](lean/MMSConjecture/Order.lean) | Recover a list by reading its coordinates in index order. |
| `MMSConjecture.mms_of_sorted` | [Order.lean:41](lean/MMSConjecture/Order.lean) | Descending lists of weights suffice. |
| `MMSConjecture.mms_list_iff` | [Order.lean:55](lean/MMSConjecture/Order.lean) | Equivalence of the original and list formulations. |
| `MMSConjecture.removable` | [Pairs.lean:33](lean/MMSConjecture/Pairs.lean) | One weight can be removed from a nonempty nonnegative-total list while preserving a nonnegative total. |
| `MMSConjecture.mms_pairs` | [Pairs.lean:64](lean/MMSConjecture/Pairs.lean) | MMS for pairs from n=6 onward. |
| `MMSConjecture.sparse_layer` | [SparseSupport.lean:173](lean/MMSConjecture/SparseSupport.lean) | Sharp-star layer lower bound when p disjoint t-sets fit in the nonpositive pool. |
| `MMSConjecture.sparse_pool_sharp_bound` | [SparseSupport.lean:276](lean/MMSConjecture/SparseSupport.lean) | Star count plus the all-positive bonus, for a sign partition with room for disjoint groups. |
| `MMSConjecture.sparse_pool_bound` | [SparseSupport.lean:304](lean/MMSConjecture/SparseSupport.lean) | Ordinary star bound under the same pool-capacity condition. |
| `MMSConjecture.sparse_pool_attainment` | [SparseSupport.lean:330](lean/MMSConjecture/SparseSupport.lean) | Explicit sign-partitioned witness attaining the claimed sharp count. |
| `MMSConjecture.mms_sparse_positive_sharp` | [SparseSupport.lean:390](lean/MMSConjecture/SparseSupport.lean) | Sharp lower bound in the original indexed model. |
| `MMSConjecture.mms_sparse_positive` | [SparseSupport.lean:430](lean/MMSConjecture/SparseSupport.lean) | MMS for every weighting whose strictly positive support satisfies pk ≤ n. |
| `MMSConjecture.fixed_positive_minimum` | [SparseSupport.lean:437](lean/MMSConjecture/SparseSupport.lean) | Exact finite-indexed minimum at fixed positive support, including an attaining weighting. |

## Kernel audit

Lean 4.34.0 built the project successfully. The audit imports the solution and checks all 42 public theorems, including the two original counting lemmas. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. One theorem uses none. The protected definition and target files received no edits. [Verification source](lean/MMSConjecture/Verify.lean) · [Build log](experiments/build.log) · [Axiom log](experiments/axioms.log)

From the problem folder, the reproduction commands are

```sh
rustc -O experiments/search_mms.rs -o experiments/search_mms
experiments/search_mms > experiments/search.log
experiments/search_mms --support > experiments/support_search.log
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build > ../experiments/build.log 2>&1
lake env lean MMSConjecture/Verify.lean > ../experiments/axioms.log 2>&1
```

Exact build output

```text
✔ [11/15] Built MMSConjecture.Deletion (997ms)
✔ [12/15] Built MMSConjecture.Extension (757ms)
✔ [13/15] Built MMSConjecture.Solution (495ms)
✔ [14/15] Built MMSConjecture (478ms)
Build completed successfully (15 jobs).
```

Exact axiom output

```text
'MMSConjecture.count_step' depends on axioms: [propext, Quot.sound]
'MMSConjecture.binom_gt' depends on axioms: [propext, Quot.sound]
'MMSConjecture.count_weights' depends on axioms: [propext, Quot.sound]
'MMSConjecture.mms_of_uniform_incidence' depends on axioms: [propext, Quot.sound]
'MMSConjecture.int_sum_perm' depends on axioms: [propext, Quot.sound]
'MMSConjecture.mms_of_regular_hypergraph' depends on axioms: [propext, Quot.sound]
'MMSConjecture.layer_of_incidence' depends on axioms: [propext, Quot.sound]
'MMSConjecture.countAt_replicate' depends on axioms: [propext, Quot.sound]
'MMSConjecture.binom_ratio' depends on axioms: [propext, Quot.sound]
'MMSConjecture.not_mms_between_two_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.not_mms_three_mul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.three_negative_deficit' depends on axioms: [propext, Quot.sound]
'MMSConjecture.not_mms_three_mul_add_one' depends on axioms: [propext, Quot.sound]
'MMSConjecture.linear_bound_ge_four' depends on axioms: [propext, Quot.sound]
'MMSConjecture.sublistsOfLen_length' depends on axioms: [propext]
'MMSConjecture.kSubsets_length' depends on axioms: [propext]
'MMSConjecture.mms_of_divisible_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_four_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.not_mms_zero_one' does not depend on any axioms
'MMSConjecture.mms_add_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_k8_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_k9_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_k10_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.countAt_perm' depends on axioms: [propext, Quot.sound]
'MMSConjecture.nonnegKSubsetCount_perm' depends on axioms: [propext, Quot.sound]
'MMSConjecture.list_weights' depends on axioms: [propext, Quot.sound]
'MMSConjecture.mms_of_sorted' depends on axioms: [propext, Quot.sound]
'MMSConjecture.mms_list_iff' depends on axioms: [propext, Quot.sound]
'MMSConjecture.removable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.sparse_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.sparse_pool_sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.sparse_pool_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.sparse_pool_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_sparse_positive_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.mms_sparse_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMSConjecture.fixed_positive_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
```
