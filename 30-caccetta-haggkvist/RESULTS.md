# The triangle Caccetta–Häggkvist problem

**Every finite oriented graph on $n\ge1$ vertices with minimum out-degree at least $1453n/4292$ contains a directed triangle.** For a simple digraph the same condition forces a directed cycle of length two or three. The Lean theorem also has a weighted form. The threshold **1453/4292 ≈ 0.338536812675** is below both 0.33859 and the $1/2.9534$ attributed to Sereni and Volec. [Public theorems](lean/CaccettaHaggkvist/Solution.lean) · [Seymour and Spirkl, following Theorem 3.1](https://web.math.princeton.edu/~pds/papers/bipch/paper.pdf#page=7)

The [exact obstruction](experiments/ch6_products_obstruction.json) at **4231691/12500000 = 0.33853528** includes the optional union inequalities. It rules out any strict certificate in these six-vertex systems at that threshold or lower, including 0.3385. The gap between this obstruction and the theorem is **0.0000015327**. Whether the union rows improve the optimum inside that gap remains open. The exact certificate, its validity interval and reproduction commands are in the final section.

## Earlier Lean proof at 13551/40000

**Every oriented graph on $n\ge1$ vertices in which each vertex has at least $13551n/40000$ outgoing neighbors contains a directed triangle.** For a simple digraph, the same minimum out-degree forces a directed cycle of length two or three. The [public Lean theorems](lean/CaccettaHaggkvist/Solution.lean) use the exact fraction **13551/40000 = 0.338775**. At 40,000 vertices this requires 13,551 outgoing neighbors per vertex, one fewer than the 0.3388 benchmark.

The [integer certificate](experiments/ch6_record_338775.json) has strictly negative score on all 6,583 triangle-free six-vertex classes. An [exact feasible distribution at 0.33875](experiments/ch6_regular_33875.json) rules out any certificate from the stipulated degree, witnessed and Gram constraints at or below that value, including every threshold in the 0.337s.

Hladký, Král’ and Norin credit Rémi de Joannis de Verclos, Jean-Sébastien Sereni and Jan Volec with a six-vertex bound of 0.3388 obtained in March 2014. Volec’s lecture slides state the stronger 0.3386 bound for the same oriented-graph problem. Seymour and Spirkl credit Jean-Sébastien Sereni and Jan Volec with the unpublished improvement in the form $1/2.9534\approx0.338593$. The theorem name `beat_volec2014` refers specifically to the requested comparison with 0.3388. The later reported threshold is lower than 13551/40000. [HKN, §5.2](https://arxiv.org/pdf/0908.2791) · [Volec, slides 56–57](https://www.sambuz.com/doc/semidefinite-method-and-caccetta-h-aggvist-conjecture-ppt-presentation-997377) · [Seymour and Spirkl, after Theorem 3.1](https://web.math.princeton.edu/~pds/papers/bipch/paper.pdf#page=7)

## Earlier five-vertex result at 3419/10000

The original proof shows that every oriented graph on $n\ge1$ vertices with out-degree at least $3419n/10000$ at each vertex contains a directed triangle. For simple digraphs the conclusion is a directed cycle of length two or three.

### Why the five-vertex certificate applies to every order

Assume a smallest triangle-free counterexample $G$, and write $c=3419/10000$. Sample five vertices independently with replacement. The graph induced on the five **positions** is oriented and triangle-free even when two positions hold the same vertex. Taking the sum over all $n^5$ tuples makes every identity below exact.

* Fix up to three root positions. Multiply a rooted flag function on one group of fresh positions by the same function on a disjoint group. Summing over those two groups gives a square. An unused fifth position just multiplies the result by $n$.
* Fix the first four vertices. Multiply the fifth vertex's contribution to the first vertex's degree inequality by a nonnegative integer depending on those four vertices.
* Among the first four positions choose a nonempty list of parents $P$. Let $S$ be their common out-neighborhood and $D$ the vertices that send no arc to a parent. Use the inequality below only on configurations containing a witness $w$ such that each parent is $w$ or points to $w$.

For these configurations,

$$
  |D\setminus S| + c|S| \ge cn .
$$

Indeed, a parent excludes itself from $S$. When $S$ is nonempty, minimality gives a vertex $u\in S$ with fewer than $c|S|$ successors in $S$. Every successor of $u$ belongs to $D$, since a return arc to a parent closes a triangle. Subtracting the internal successors from the global out-degree of $u$ proves the inequality. When $S$ is empty, every successor of the witness belongs to $D$. This argument allows repeated roots. It requires no estimate on the total number of arcs in $S$.

The SDP searches for a sum of these expressions with negative coefficients on every five-position graph after averaging over relabelings. Its ten Gram blocks give 169 integer square factors. All degree and induction multipliers are nonnegative integers. The largest coefficient in the independent exact check, summed over all 120 permutations and with the denominator cleared, is **−1,000,495,695,311,106**, at ternary graph code **19597**. All 317 classes pass. Multiplying through by the common positive scale preserves the sign.

With these integer factors held fixed, each orbit coefficient has the form $A-cB$ with $B\ge0$. The exact strict lower endpoint is $124553440858775/364307657802808$, approximately 0.341890811766. Graph code 3459 attains the endpoint. This is the limit of this particular rounded certificate. The exported Lean theorem uses the simpler 3419/10000.

### How Lean checks the five-vertex calculation

The finite-sum lemmas are in [BlowupDensity.lean](lean/CaccettaHaggkvist/BlowupDensity.lean). The induction on the size of the common neighborhood is in [Neighborhood.lean](lean/CaccettaHaggkvist/Neighborhood.lean). The generated flag blocks check the Gram matrix entries against the integer row dot products. [FlagData.lean](lean/CaccettaHaggkvist/FlagData.lean) proves that the total score is nonnegative in a smallest counterexample.

To check the opposite sign efficiently, the generator builds a spanning tree of each relabeling orbit using swaps of adjacent positions. Along the tree it moves the excess score from each child to its parent, leaving score −1 at the child. The negative orbit sum is enough to make the root negative too. The four transfer functions are stored as packed integers in [FlagFlow.lean](lean/CaccettaHaggkvist/FlagFlow.lean). Any such transfers preserve the sum over tuples, because swapping two positions is a bijection. Their construction needs no trust. The kernel checks the adjusted score on all $3^{10}=59049$ assignments of the ten edge trits, accepting a cyclic assignment or a strictly negative score. This arithmetic check uses ordinary definitional reduction, split into 243 chunks. The graph-sum argument is in [FlagProof.lean](lean/CaccettaHaggkvist/FlagProof.lean).

The public statements are in [Solution.lean](lean/CaccettaHaggkvist/Solution.lean). The project uses Lean 4.34.0 and its standard library. The build, the three theorem type checks and the standalone Lean checker passed. The axiom audit for each export lists exactly `propext`, `Classical.choice` and `Quot.sound`. The two frozen files match baseline `987b087`.

### Five-vertex and preliminary six-vertex searches

| Experiment | Result |
|---|---|
| Enumeration at 3, 4, 5 and 6 vertices | 6, 32, 317 and 6,583 isomorphism classes |
| Five vertices, pure degree and Gram constraints | Exact integer certificate at 0.345. Solver slack changes sign between 0.3440 and 0.3445 |
| Five vertices with witnessed common-neighborhood induction | Exact integer certificates at 0.342 and 0.3419. Solver slack changes sign between 0.3418 and 0.3419 |
| Selected six-vertex blocks | Negative numerical coefficient bound at 0.3419. The trials at 0.3418 and 0.3400 returned positive values and the solver marked both inaccurate |

The sign changes are numerical observations. The six-vertex experiment lifts each five-vertex certificate block separately, adds the full unrooted three-flag Gram matrix, and adds selected two- and four-root Gram matrices. This smaller relaxation leaves the full six-vertex optimum undetermined. The untested directions include distinguishing the full four-vertex flags at a labeled root pair, which the selected experiment groups by adjacency counts.

### Reproducing the five-vertex certificate

From the repository root, run the independent integer verifier and all requested Lean checks with

```sh
experiments/verify.sh
```

The checked-in JSON fixes the exact certificate. To regenerate its Lean tables and check for differences, run

```sh
python3 experiments/gen_lean.py
git diff --exit-code -- lean
```

To repeat the search and round a fresh certificate, use

```sh
python3 experiments/ch_sdp.py -n 6 --count
python3 experiments/ch_sdp.py --mode pure .344 .3445 .345 .34649 .3477
python3 experiments/ch_sdp.py --mode induction .3418 .3419 .342 .345 .34649
python3 experiments/ch_round.py induction .3419 experiments/fresh.json --scale 100000000
python3 experiments/ch_check.py --critical experiments/fresh.json
OPENBLAS_NUM_THREADS=1 python3 experiments/six_selected.py .3400 .3418 .3419
```

The recorded search used Python 3.14.9, NumPy 2.4.6, SciPy 1.17.1, CVXPY 1.9.1 and Clarabel 0.11.1 on arm64. Solver versions may change the rounded rows. The independent checker uses only Python's standard library and exact integers. [Exact check](experiments/exact-ind3419.log) · [Five-vertex search](experiments/induction-boundary.log) · [Selected six-vertex search](experiments/selected6.log) · [Lean audit](experiments/verify.log)

## Earlier six-vertex system with minimum out-degree inequalities

The six-vertex Gram, minimum out-degree and witnessed common-neighborhood inequalities together **cannot certify any threshold at or below 0.3388**. There is an explicit feasible distribution at $c=847/2500=0.3388$. It assigns positive integer weights to 42 triangle-free six-vertex graphs, divides by their sum 999,999, and assigns zero to the other 6,541 classes. This is a distribution on small graphs. Whether it can arise by sampling a single large counterexample is a separate question. The signed degree equalities in the later system exclude this distribution.

To see the obstruction, suppose a certificate gave a negative averaged score on each of the 6,583 graphs. Its weighted average over the 42 graphs would then be negative. But the score is a sum of Gram squares and nonnegative multiples of degree and neighborhood expressions. The exact checks below make the weighted average of each such term nonnegative. Both signs cannot hold. Lowering $c$ increases each degree expression and each neighborhood expression outside the common neighborhood. Inside that neighborhood the expression stays zero. Thus the same weights work for every smaller $c$.

The [independent checker](experiments/ch6_check.py) uses the [42 integer weights](experiments/ch6_obstruction.json), the ternary graph convention, and Python's standard library. It never reads the search tables or calls the SDP solver. It visits all 720 vertex orders of each support graph and checks triangle-freeness. For every graph on the first five ordered positions, it separately checks the degree of the first root, then each possible number of parents from one through five whenever a witness exists. Every parent subset and choice of witness is covered by relabeling. Two witnesses for the same parents give the same expression.

| Exact check at 847/2500 | Result |
|---|---|
| Degree rows occurring on the support | 1,944; smallest integer sum 14,389 |
| Witnessed rows occurring on the support | 4,296; smallest integer sum 73 |
| Unrooted Gram matrix | Rank 3 |
| Non-arc and arc two-root Gram matrices | Rank 27 each |
| Four-root Gram matrices | Eight have rank 12 each; the other 24 vanish |

The integer sums in the table omit the common divisor $2500\cdot720\cdot999999$. For each Gram matrix the checker uses all flag pairs, checks symmetry, and uses fraction-free symmetric elimination to verify positive semidefiniteness. Flags absent on the support give zero rows and columns. The two-root check uses the unsplit matrix, so it also covers the antisymmetric root-swap block.

The [C++ generator](experiments/ch6_build.cpp) produced all 6,583 host classes, 35 unsplit Gram blocks, 1,429 degree rows and 4,718 witnessed rows after identifying equivalent markings. To find the obstruction, the [search](experiments/ch6_sdp.py) kept hosts in which each third vertex has different relations to the ends of any non-arc. This left 42 hosts. A feasible distribution on that restricted support extends to the full system by zeros, so computing the full optimum was unnecessary. Its precise value remains undetermined.

Run the exact check from the repository root:

```sh
python3 experiments/ch6_check.py experiments/ch6_obstruction.json
```

To regenerate the search tables and repeat the search:

```sh
mkdir -p lean/.lake/ch6
clang++ -std=c++17 -O3 experiments/ch6_build.cpp -o lean/.lake/ch6/build
lean/.lake/ch6/build > lean/.lake/ch6/tables
python3 experiments/ch6_sdp.py .3388 --face --minimum-degree
python3 experiments/ch6_round.py lean/.lake/ch6/face-0.3388.npz .3388 lean/.lake/ch6/rounded.json
cmp experiments/ch6_obstruction.json lean/.lake/ch6/rounded.json
```

The table SHA-256 is `2d47d85293b82dc1d21b14bf8cae43201b34085dbdead31a6402e01f3fd6460a`. The checked-in witness SHA-256 is `760c968b20eeb6e6f367f2b5dd4b3e21e1a094dd9f88ee7bd4cba788867daac3`. Solver versions and floating-point implementations can select different feasible weights. The checked-in witness can be verified independently of those choices.

## Exact out-regularity and witnessed induction

[OutRegularBlowup.lean](lean/CaccettaHaggkvist/OutRegularBlowup.lean) proves that a six-position contradiction for exactly regular, triangle-free graphs satisfying the witnessed neighborhood inequalities suffices for **every finite order**. The theorem is `Density.regular_witness_implies_target`. Its hypothesis `RegularWitnessBound p q` is the contradiction that the six-position score must prove. The companion `weighted_CH_of_regular_witness` allows arbitrary natural vertex weights of positive total mass, including zero weights.

The proof duplicates each vertex of an order-`m` counterexample `q` times, then retains exactly `p*m` out-neighbors of each clone. Every retained arc projects to an original arc. The induction counts available labels in the original graph. In a nonempty common out-neighborhood, the label of any parent is missing. A counterexample induced on that neighborhood would therefore use fewer labels, regardless of its number of clones. [The signed degree sum](lean/CaccettaHaggkvist/OutRegularBlowup.lean) vanishes for every integer multiplier. The degree equalities and witnessed inequalities apply to the same graph.

There is a three-vertex explanation for why the earlier 42 hosts cannot satisfy the strengthened constraints. Let `e` be the probability of an empty triple and `i` the probability of precisely two arcs with a common head, in an ordered sample. Exact out-degree density `c` gives

```text
e - i = (1 - 3c)².
```

Indeed, for each triangle-free triple, count one minus the number of arcs, plus the number of outgoing forks (two arcs from a common tail), plus the number of directed paths of length two. This count is 1 on an empty triple, −1 on the two-arc common-head type, and zero on the four remaining types. The three expected counts are respectively 6c, 3c² and 6c², using out-regularity. These are degree identities on at most three positions, hence also follow from the six-position degree equations by summing over unused positions. Both probabilities vanish on the old face, forcing c = 1/3. This argument only restricts the support of a feasible distribution.

The default six-position model uses 1,429 signed degree equalities and 4,718 witnessed inequalities. Use `--minimum-degree` to reproduce the original relaxation. The five-position comparison (`ch_sdp.py --regular --mode induction`) returned positive minimum witnessed slack at 0.3388 and at each of the six lower requested thresholds. With exact-degree rows the computed five-position slack changed from +4.52 × 10⁻⁷ at 0.3417 to −2.89 × 10⁻⁷ at 0.3419. Clarabel marked the five-position solves `optimal_inaccurate`. These numerical values locate the observed sign change. The exact threshold export uses the six-position certificate.

### Full-host obstruction at 0.3385

The [integer distribution](experiments/ch6_regular_obstruction.json) at 677/2000 has positive weight on **all 6,583 hosts**. The independent verifier reconstructs the rows by permuting each host directly. With `regular: true`, it requires every degree sum to vanish. It checked 30,535 degree rows, 72,038 witnessed rows and all 35 unsplit Gram blocks. The total weight is 160000000000031568000000000000000. The least witnessed sum is 12584297405744000000000000000. To reproduce the check, run

```sh
python3 experiments/ch6_check.py experiments/ch6_regular_obstruction.json
```

The same thinning argument extends each full-support obstruction to **every smaller nonnegative rational threshold**. Independently keep each arc with probability `t`, where `t = c_new / c_old`. The resulting six-host distribution has nonnegative rational weights and total mass one. Conditional on the old five-vertex pattern and all its retention decisions, a tested outgoing arc survives independently with probability `t`. Summing over compatible old patterns therefore changes the regularity constant to `t*c_old`.

For the Gram condition, condition on the old root type and its retained root arcs. The deletions in the two flag extensions are independent, since the sets of arcs tested in those extensions are disjoint outside the fixed roots. The resulting Gram matrix is a sum of congruences of old Gram matrices with nonnegative weights. This argument uses unsplit labeled Gram matrices and applies at root sizes zero, two, and four.

For a witnessed row on the retained roots, the same witness exists before deletion. The common out-neighborhood can only shrink, and the allowed set can only grow. If the test vertex originally lay inside the common out-neighborhood, its old contribution was zero and it remains allowed. If it originally lay outside, its allowed indicator can only increase and the threshold subtracted from it can only decrease. Conditioning on the five-root retention decisions and summing the old inequalities proves the new one. Hence the requested grid values 0.3385, 0.3380, 0.3375, 0.3370, 0.3360, and 0.3350 all admit exact feasible distributions. No strictly negative certificate of the stipulated form can exist at those values. I also constructed the six grid distributions separately from the 271/800 witness and ran the independent integer verifier on each. All 30,535 degree sums were zero, every witnessed sum was nonnegative and every unsplit Gram matrix passed. Reproduce any grid point, for example 0.3375, with

```sh
python3 experiments/ch6_thin.py experiments/ch6_regular_33875.json .3375 lean/.lake/ch6/grid3375.json
python3 experiments/ch6_check.py lean/.lake/ch6/grid3375.json
```

### First six-position certificate below 0.3388

The [integer square factors and linear multipliers](experiments/ch6_strict.json) certify a strictly negative six-position averaged score at **338799 / 1000000**. This is 0.000001 below 0.3388. The certificate uses 2,030 integer squares across 35 Gram blocks. Of the 1,429 degree multipliers, 512 are negative and 917 positive. It also uses 4,714 positive witnessed multipliers. The largest exact score is **−152387324340222392464920150977277833344**, on canonical host 878886. Lean independently evaluated that host at representative index 6,433 and obtained 120 times the Python value. The factor 120 clears the five-root labeling denominator. To repeat the independent check from scratch, run

```sh
python3 experiments/ch6_verify_exact.py experiments/ch6_strict.json
```

This checker uses the Python standard library. It enumerates the triangle-free classes by vertex extension, visits all 720 orders per class and reconstructs the marked five-vertex rows. The numerical full-host solve at 0.3388 ended with Clarabel status `NumericalError`. Its dual vector nevertheless yielded the displayed integer certificate after square-factor rounding and exact checking. The strict threshold keeps those square factors and reoptimizes the signed degree and nonnegative witnessed multipliers. The full Lean build passed all 6,583 class checks, and the public oriented, weighted and digraph statements passed the axiom audit. The standalone Lean checker accepted the public solution module.

With the square factors and the linear multipliers fixed, each class score has the form $qA-pB$. The independent check with `--interval` recovers the two integer coefficients by evaluating each class twice. The lower endpoint is $45487530545291499579856865519474018269/134261168455908311745024267772202319872$, attained at host 252. The upper endpoint is $15701475529191862061932884286554248651/46344403119137817271747521667001221120$, attained at host 839479. All scores are negative on the open interval between the endpoints, approximately $(0.33879885799019926,0.3387998220373664)$. The selected 0.338799 is the only six-decimal threshold in this interval.

The same independent integer verifier also accepted the stronger [full-host obstruction at 0.33875](experiments/ch6_regular_33875.json). Run `python3 experiments/ch6_check.py experiments/ch6_regular_33875.json` to reproduce it. Together with the strict certificate, this bounds the supremum of feasible thresholds for this relaxation below by 0.33875 and above by the exact lower endpoint of the final certificate interval (about 0.3387749984). The obstruction applies to the degree equalities, the scalar witnessed inequalities and the ordinary Gram blocks checked here. Volec’s slides also display inequalities that multiply a rooted neighborhood bound by a square of a linear combination of flags. One such inequality actually cuts off the 0.33875 distribution. Fix three roots forming a transitive triangle and use all three as parents, with the bottom vertex as witness. Multiply their neighborhood sum by the square of the sum of a four-vertex flag function over a fresh vertex. Both factors are nonnegative on the regularized graphs. After expanding the square, the [integer calculation](experiments/ch6_witness_square.py) gives −7515768735464006093787136000000 on the feasible distribution. Run `python3 experiments/ch6_witness_square.py experiments/ch6_regular_33875.json` to check this example. This shows why feasibility for the stipulated rows leaves stronger six-vertex systems open. [Volec, slides 55–57](https://www.sambuz.com/doc/semidefinite-method-and-caccetta-h-aggvist-conjecture-ppt-presentation-997377)

### Kernel-checked classification

`Canon6.checked` verifies the full extension tables in Lean. Each new vertex contributes one ternary digit per existing vertex. For each extension of a canonical parent, the table either points to a directed triangle or supplies a sequence of vertex swaps and the index of the resulting representative. The order-five to order-six check covers 317 × 243 = 77,031 extensions. The preceding nontrivial layers cover 18, 162 and 2,592 extensions. The resulting representative list contains 6,583 graphs. `Canon6.canonical_sample` applies the table to tuples sampled with replacement as well as to tuples of distinct vertices.

`Canon6.bound_of_classes` proves the reduction from negative integer scores on those representatives to the all-orders target. Its proof averages over the 720 permutations, uses the integer Gram squares at root sizes zero, two and four, and applies both the signed degree identities and the witnessed rows on the same regular graph.

[An independently checked compact certificate](experiments/ch6_strict_compact.json) uses the same threshold and retains 3,289 linear multipliers and 1,868 integer squares. Its largest exact score is −3641899756261414. Commit `0cfee18` used the full 0.338799 certificate in Lean. Reproduce the pruning with `python3 experiments/ch6_sparsify.py experiments/ch6_strict.json lean/.lake/ch6/compact.json --divisor 100000000000`, then run the independent checker on that output.

### The stronger certificate at 13551/40000

A second full-host search used floating-point QR to select degree equations and flag columns in each Gram block. The recovered dual assigns zero weight to omitted degree equations and embeds the selected square factors in the full flag spaces. The numerical solver terminated via its callback. Rounding, retuning the linear multipliers and pruning yielded [an exact certificate](experiments/ch6_record_338775.json) with 1,661 integer squares across all 35 blocks and 2,848 nonzero linear multipliers. Of the 1,296 degree multipliers, 620 are negative and 676 positive. The other 1,552 multipliers weight witnessed inequalities and are positive. The Python verifier independently reconstructs the full six-vertex enumeration and tests the resulting integer coefficients.

The largest averaged integer score is **−317381160878407723**, on graph code **617919**, representative 4825. The exact open interval for these fixed integers is

$$
\left(\frac{2969239560724872399142}{8764636041544851785967},
      \frac{2555462825773151163625}{7543244964176413752023}\right)
$$

or approximately $(0.3387749983742069, 0.3387750017279416)$. Hosts 25096 and 2473235 respectively attain the endpoints. The exact optimum over all certificates of the specified form remains open.

[GateScore6.lean](lean/CaccettaHaggkvist/GateScore6.lean) proves that its cached three-vertex scores, tests for inactive four-vertex Gram blocks, and lookup of the five-root linear terms agree with the original sum. The kernel then evaluates the signed score on each of the 6,583 representatives. [Certified6.lean](lean/CaccettaHaggkvist/Certified6.lean) combines their negative scores with the nonnegative sum on a regularized counterexample. It also proves the weighted conclusion for every natural vertex-weight function of positive total weight.

The [kernel audit](experiments/verify-ch6.log) covers the three original public theorems, the three requested six-vertex exports and the weighted theorem. Each public export uses exactly `propext`, `Classical.choice` and `Quot.sound`. The build uses Lean 4.34.0 and its standard library. Both frozen specification files match commit `987b087`.

### Reproducing the six-vertex calculation

From the repository root, `experiments/verify.sh` checks the frozen files, the integer certificates, the Lean build, the public theorem statements and the standalone kernel replays. `CH6_JOBS=4` is the default number of certificate modules built or replayed together. A clean run takes substantially longer than an incremental build.

With the six-vertex search tables in `lean/.lake/ch6/tables`, the following commands reconstruct the first strict certificate at 0.338799. The recorded search used the full host set. Different solver versions may return a different dual vector.

```sh
python3 experiments/ch6_sdp.py .3388
python3 experiments/ch6_round_dual.py lean/.lake/ch6/regular-full-0.3388.npz .3388 lean/.lake/ch6/rounded-dual.json --scale 10000000000
python3 experiments/ch6_tune_linear.py lean/.lake/ch6/rounded-dual.json .338799 lean/.lake/ch6/tuned.json
python3 experiments/ch6_verify_exact.py lean/.lake/ch6/tuned.json
```

To repeat the 0.338775 search and rounding, use

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 experiments/ch6_reduced.py .338775
python3 experiments/ch6_round_dual.py lean/.lake/ch6/reduced-0.338775.npz .338775 lean/.lake/ch6/dual338775.json --scale 1000000000
python3 experiments/ch6_tune_linear.py lean/.lake/ch6/dual338775.json .338775 lean/.lake/ch6/tuned338775.json
python3 experiments/ch6_sparsify.py lean/.lake/ch6/tuned338775.json lean/.lake/ch6/compact338775.json --divisor 10000000
python3 experiments/ch6_verify_exact.py lean/.lake/ch6/compact338775.json --interval
```

At revision `43f2ae3`, the following commands regenerate the historical 0.338775 Lean tables.

```sh
python3 experiments/gen_canon6.py
python3 experiments/gen_flag6.py experiments/ch6_record_338775.json
python3 experiments/gen_batch6.py
python3 experiments/gen_linear6.py experiments/ch6_record_338775.json
python3 experiments/gen_gate6.py experiments/ch6_record_338775.json
python3 experiments/gen_score_checks6.py
git diff --exit-code -- lean
```

### Witnessed products on the six-vertex hosts

For fixed roots, each witnessed sum is nonnegative on the graph supplied by the regularization argument. Its individual summands can be negative. Summing independently over the test vertices gives a product of the witnessed sums. When two flag extensions are present, their two independent sums give an integer square. [WitnessProducts6.lean](lean/CaccettaHaggkvist/WitnessProducts6.lean) proves these inequalities for sampling with replacement, including repeated roots. The proofs cover all eight choices of root count, number of witnesses and flag extension size.

The [product table builder](experiments/ch6_mul_build.cpp) enumerates the same 6,583 hosts. For each permutation it drops terms with a test vertex inside its common out-neighborhood. If exactly $a$ of the remaining $k$ test positions are allowed, the contribution is $(q-p)^a(-p)^{k-a}$. Parents may have a witness anywhere among the roots. Permuting the roots and permuting identical roles among the tests gives the following block counts.

| Roots | Witness factors | Flag extension size | Blocks after symmetry |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 1 |
| 3 | 1 | 1 | 25 |
| 2 | 2 | 1 | 8 |
| 1 | 3 | 1 | 1 |
| 4 | 2 | 0 | 1,413 |
| 3 | 3 | 0 | 211 |
| 2 | 4 | 0 | 18 |
| 1 | 5 | 0 | 1 |

All 1,678 blocks were checked on the old 0.33875 distribution. The [independent integer calculation](experiments/ch6_mul_primal.py) reconstructs labeled hosts and tests every parent multiset, including the ones identified by symmetry in the numerical model. Its exact moments match the compiled table for every retained block. Five labeled three-root weighted Gram matrices fail the positive-semidefinite test. Four labeled four-root scalar products also have a negative sum. Every other family passes on this distribution. The transitive-triple square singled out in the previous round evaluates to −7515768735464006093787136000000 in both implementations.

To build the numerical tables and repeat the independent cross-check from the repository root, run

```sh
work=lean/.lake/ch6
mkdir -p "$work"
c++ -O3 -std=c++17 experiments/ch6_build.cpp -o "$work/base-build"
"$work/base-build" > "$work/tables"
c++ -O3 -std=c++17 experiments/ch6_mul_build.cpp -o "$work/mul-build"
"$work/mul-build" "$work/products.txt" "$work/products.bin"
python3 experiments/ch6_mul_check.py experiments/ch6_regular_33875.json --all-moments
```

The [numerical solver](experiments/ch6_mul_sdp.py) accepts `single` for the 26 single-witness Gram blocks or `all` for all 1,678 blocks. Use `--split` to separate even and odd flags under a root transposition that preserves the parent multiset. The ordinary Gram blocks and five-root rows are present in both modes. The [integer score checker](experiments/ch6_mul_verify.py) uses Python's standard library and reconstructs all host scores independently of the solver tables.

#### Why an enriched obstruction also applies at smaller thresholds

Suppose a rational distribution of six-vertex hosts satisfies all the ordinary and witnessed-product constraints at density $c$. Let $0<c'\le c$. Independently retain each arc with probability $c'/c$. This gives another rational distribution on the same hosts, now with degree parameter $c'$. Conditioning on the five other positions leaves the tested arc's retention independent, proving all degree equalities. At zero density, the empty host has all the required properties.

To check products, fix the roots and the retention decisions for their internal arcs. Any witness in the retained root graph is also a witness in the original root graph. For one test vertex let $L$ and $L'$ be its old and new contributions after dividing by the respective denominators. Then $L'=L+D$ with $D\ge0$ pointwise. If the vertex was inside the common out-neighborhood, deleting a parent arc can only change its contribution from zero to $1-c'$. Otherwise it stays outside, the allowed indicator can only increase, and the subtracted threshold decreases.

Expand the product of the $L+D$ factors. For each term, move every test position carrying $D$ into the root set. Condition on the enlarged old root graph and the relevant internal retention decisions. Their coefficient is nonnegative. The remaining tests carry old witnessed factors. The two flag extensions have independent retention decisions given the shared roots, so their conditional expectations give the same real flag function on both sides of the square. Each resulting expression is an old product on the same six positions. With no remaining witness factors it is an ordinary Gram form or a nonnegative host weight. With five roots and one remaining witness it is an original scalar row. Integrating over root patterns proves positivity even though individual $L$ values can be negative.

For the optional scalar union inequality, deletion shrinks both the union of out-neighborhoods and the common in-neighborhood. These sets were disjoint before deletion. A vertex leaving the union is therefore allowed. At every other vertex the normalized contribution stays the same or increases. Thus an obstruction that satisfies the source-containing union rows also preserves these rows under thinning.

#### Exact score at 0.33858

At $16929/50000$, the rounded certificate had strict negative score on every host. Rescaling, rounding again and dropping terms while preserving a negative margin produced the compact certificate preserved at commit `d6debfc`. It contains 1,635 ordinary square factors, 478 weighted square factors and 1,470 scalar product multipliers. There are 1,294 signed degree multipliers and 2,661 nonnegative five-root witnessed multipliers.

The independent verifier reconstructs all 6,583 hosts and visits every permutation. Its maximum exact score is **−2425060234484930143172533156111824800**, on host **613493**. The compiled table calculation gives the same maximum. Clearing denominators, the host scores as functions of the threshold are integer polynomials of degree at most five. The strict open interval for this certificate is approximately $(0.3385799972831681,0.3385800008699166)$. Its exact endpoints are the unique real roots of the following polynomials in the specified rational intervals. Each coefficient list starts with its constant term.

| Endpoint | Host | Coefficients | Isolating interval, in units of $10^{-21}$ |
|---|---:|---|---|
| Lower | 625928 | 2295699105990826748705, −7567287701468742303338, 2325543322442193475200, −4187555487051264043, 291605998418638338, −23155116473755200 | (338579997283168092812, 338579997283168092813) |
| Upper | 613493 | −1510001963855094006719, 4459239161836480129873, 1905385882475511632, −719165109281297709, 175234845125875473, −11577558236877600 | (338580000869916587273, 338580000869916587274) |

Run the standard-library verifier from the repository root.

```sh
git show d6debfc:experiments/ch6_record_alltime.json > lean/.lake/ch6/historical33858.json
python3 -S experiments/ch6_mul_verify.py lean/.lake/ch6/historical33858.json --interval
```

It counts polynomial roots by exact Sturm arithmetic and checks the root counts for every host in the two endpoint intervals and the interval between them. Clarabel's dual search terminated via its callback. The integer checks establish the signs independently of its numerical stopping rule.

#### The two single-witness families suffice at 0.33856

The [single-witness certificate](experiments/ch6_single_record.json) uses one-root and three-root weighted squares, together with the ordinary Gram blocks and five-root rows. Its scores are affine in the threshold. The independent checker obtains maximum **−10627738734834472** at host **622767**, using every one of the 6,583 hosts. The exact strict interval for these integer factors is

$$
\left(\frac{23365996206667578864234}{69015820556471784385171},\frac{18154904818515207736987}{53623891825173975488040}\right).
$$

Run `python3 -S experiments/ch6_mul_verify.py experiments/ch6_single_record.json --interval` to reproduce the interval. The lower endpoint is attained by host 7174453 and the upper endpoint by host 622726.

At 0.33854, a [positive distribution for the single-witness system](experiments/ch6_single_obstruction.json) satisfies every ordinary row and both single-witness Gram families. The full system has a strictly negative certificate at that same threshold and at 1453/4292. Since thinning extends the single-witness obstruction downward, the full system improves the single-witness system’s possible threshold by at least $0.33854-1453/4292\approx0.0000031873$. The two actual rounded certificates differ by approximately 0.0000231873. Verify the separation with

```sh
python3 -S experiments/ch6_check.py experiments/ch6_single_obstruction.json --reduced-psd
python3 -S experiments/ch6_mul_primal.py experiments/ch6_single_obstruction.json --single
```

#### Exact obstruction at 4231691/12500000

The [positive host distribution](experiments/ch6_products_obstruction.json) at $4231691/12500000$ satisfies the ordinary constraints, the 1,678 additional blocks and all 2,787 additional source-containing union rows. The singleton union rows coincide with the original witnessed rows. The ordinary verifier checked 30,535 signed degree rows and 72,038 witnessed rows. Every degree sum was zero. The smallest union sum was 2800322094881540661837843701171875000000000000000000000 in the certificate's integer units. The checks include singular positive-semidefinite Gram matrices. The [exact PSD test](experiments/ch6_psd.py) proves these using integer null vectors, elimination and a diagonal-dominance bound on the remaining Schur complement.

Together with thinning, the distribution rules out strict certificates at 4231691/12500000 and every smaller rational in this system. It gives a lower limit on the six-vertex calculation. The conjectured graph threshold is a separate question. Reproduce the obstruction checks with

```sh
python3 -S experiments/ch6_check.py experiments/ch6_products_obstruction.json --reduced-psd
python3 -S experiments/ch6_mul_primal.py experiments/ch6_products_obstruction.json --union
```

#### Reproducing the 0.33858 search

Build the two host tables with the C++ commands above. The following commands run the full SDP, recover the integer factors and prune them. Different numerical linear algebra libraries can produce different dual vectors. The exact checker evaluates the resulting integer certificate independently.

```sh
work=lean/.lake/ch6
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 experiments/ch6_mul_sdp.py .33858 all
python3 experiments/ch6_mul_round.py "$work/products-all-0.33858.npz" .33858 all "$work/full.json" --scale 1000000000
python3 experiments/ch6_mul_prune.py "$work/full.json" "$work/compact.json" --divisor 100000
python3 -S experiments/ch6_mul_verify.py "$work/compact.json" --interval
```


#### Full product certificate at 0.33854

At $16927/50000$, the full system gives the strict integer certificate archived at commit `13b5c07`. After pruning it contains 1507 weighted and scalar product blocks. The independent verifier and the compiled host table agree on the maximum score, **−100091953576245902662828380145070400** on host **878845**. Every other host has a score at most this large. The exact validity interval is the interval between the following algebraic roots, in order. The coefficient lists start with the constant term.

| Host | Integer polynomial coefficients | Isolating interval in units of $10^{-21}$ |
|---:|---|---|
| 7174453 | 3784674243447667465062, −11179432124978527392028, 104350674024538063, −35598706310358582, 10033494530086006, −931539982027200 | (338539999807214021103, 338539999807214021104) |
| 878845 | −1289353802380842213691, 3427783729534855771480, 1124808410621823810894, −46133275820134902, 11590954454505392, −931539982027200 | (338540000076454313445, 338540000076454313446) |

```sh
git show 13b5c07:experiments/ch6_record_alltime.json > lean/.lake/ch6/historical33854.json
python3 -S experiments/ch6_mul_verify.py lean/.lake/ch6/historical33854.json --interval
```

The numerical search used `ch6_mul_sdp.py .33854 all --split`, dual rounding scale $10^9$ and pruning divisor $10^5$. The floating-point solver terminated via its infeasibility callback. The exact integer checks establish the result.


For the preceding obstruction at 217/641, run `ch6_mul_sdp.py 217/641 all --split`, then apply `ch6_mul_correct.py --pooled` to the solver output and convert the corrected probabilities with `ch6_mul_rational.py --scale 100000000000000000000`. In the preceding 0.33852 search, the first rational projection of the uncorrected solver output failed an exact ordinary Gram test. The correction adjusts probabilities in directions that preserve the affine degree equations. The resulting integer distribution passes both independent checks.

#### Compacting product certificates

A repeated factor in $W(P)^2 F^2$ can be put inside each copy of the flag sum. Averaging over the order of the enlarged flag gives an ordinary square on the same six positions. For mixed products, the two witness factors can contribute a symmetric cross term to an ordinary or single-witness Gram matrix. The compression program uses a small semidefinite optimization to choose how much of each cross term to absorb. It refactors the new matrices into integer squares. Every accepted reduction ends with a strict exact score check.

For example, the following sequence reduces the 0.33854 certificate from degree five to degree two. It leaves 717 product blocks. The standard-library verifier obtains a maximum of −12318068148650034298063473 on host 623253. This auxiliary calculation demonstrates that terms with three or more witnesses are dispensable at this threshold.

```sh
work=lean/.lake/ch6
git show 13b5c07:experiments/ch6_record_alltime.json > "$work/seed33854.json"
python3 experiments/ch6_mul_fold.py "$work/seed33854.json" "$work/folded.json" --scale 100000
python3 experiments/ch6_mul_prune.py "$work/folded.json" "$work/folded-small.json" --divisor 10000
python3 experiments/ch6_mul_absorb.py "$work/folded-small.json" "$work/mixed.json" --scale 10000
python3 experiments/ch6_mul_prune.py "$work/mixed.json" "$work/mixed-small.json" --divisor 10000
python3 experiments/ch6_mul_linear.py "$work/mixed-small.json" .33854 2000 "$work/quadratic.json" --max-witnesses 2
python3 -S experiments/ch6_mul_verify.py "$work/quadratic.json" --interval
```

The 499/1474 distribution was obtained by combining approximate host probabilities from neighboring thresholds, projecting them onto the new degree equations, and applying the pooled correction. Its ordinary and product checks both use only the integer JSON.


The exact obstruction at 4231691/12500000 was reached by continuing strictly feasible probabilities through nearby thresholds. The following search uses the same rounded threshold sequence. The exact verification above requires only the checked-in distribution.

```sh
work=lean/.lake/ch6
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 experiments/ch6_mul_sdp.py 282/833 all --split --threads 3
python3 experiments/ch6_mul_correct.py "$work/products-all-split-0.3385354141656663.npz" 499/1474 all "$work/start499.npz" --pooled
python3 experiments/ch6_mul_correct.py "$work/start499.npz" 1063/3140 all "$work/strict1063.npz" --pooled
python3 experiments/ch6_mul_correct.py "$work/strict1063.npz" 1909/5639 all "$work/strict1909.npz" --pooled
prev="$work/strict1909.npz"
for c in .33853524 .33853528; do
  next="$work/strict-$c.npz"
  python3 experiments/ch6_mul_correct.py "$prev" "$c" all "$next" --pooled
  prev="$next"
done
python3 experiments/ch6_mul_rational.py "$prev" "$c" "$work/positive-final.json" --scale 100000000000000000000
python3 -S experiments/ch6_check.py "$work/positive-final.json" --reduced-psd
python3 -S experiments/ch6_mul_primal.py "$work/positive-final.json" --union
```


The 0.33854 proof passed `lake build` (492 jobs), `lake env lean CaccettaHaggkvist/Verify.lean` and `lake env leanchecker CaccettaHaggkvist.Solution`. All nine public theorems and `Canon6.weighted_six` report exactly `propext`, `Classical.choice` and `Quot.sound`. The original six-vertex classification and regularization proof are unchanged.

#### Exact certificate at 1453/4292

The [integer certificate](experiments/ch6_record_alltime.json) gives the threshold **1453/4292 ≈ 0.3385368126747437**. At one million vertices it requires 338,537 outgoing neighbors per vertex. The threshold $1/2.9534$ requires 338,593. Seymour and Spirkl attribute that earlier bound to Jean-Sébastien Sereni and Jan Volec. [Seymour and Spirkl, following Theorem 3.1](https://web.math.princeton.edu/~pds/papers/bipch/paper.pdf#page=7)

The certificate has 1,649 ordinary square factors in 35 Gram blocks, 1,426 signed degree multipliers and 1,131 nonnegative witnessed linear multipliers. It uses 32 of the 1,678 enriched blocks. There are 25 three-root single-witness Gram blocks, one one-root single-witness Gram block, four two-root double-witness Gram blocks, and two four-root scalar products. The 30 weighted Gram blocks contain 447 integer squares. On root type 151 the scalar product uses parent sets {0,1,2} and {0,1,3}. On root type 49 it uses {0,1,2} and {0,3}. Eleven distinct rooted types suffice for the additional Lean lookup tables.

The [independent standard-library verifier](experiments/ch6_mul_verify.py) reconstructs all 6,583 hosts and counts all 720 orders of their six positions. Its largest integer score is **−19795229696110170704686**, on host **7174453**. [Verify.lean](lean/CaccettaHaggkvist/Verify.lean) checks the same host and the exact factor of $5!=120$ used by the Lean score to clear the five-root labeling denominator. The certificate SHA-256 is `c30c308aaf56c5e82dd69b320b5681e26a57a240f18ff01a1201903ca46a4f63`.

With the integer factors held fixed, each host score is a quadratic polynomial in the threshold after clearing positive denominators. The exact open validity interval has the following endpoints. Each is the unique root of the listed polynomial inside its rational isolating interval. The interval columns give the numerators over $10^{21}$. Coefficients start with the constant term.

| Endpoint | Host | Integer coefficients | Isolating interval numerators |
|---|---:|---|---|
| Lower | 4762300 | 59556713688097710770409489, −175923963043755126592299030, 209695263812905164152 | (338536812667564100600, 338536812667564100601) |
| Upper | 103639 | −67726489783312120446898183, 200056541823778966991863901, −124282702691271243664 | (338536812690977651283, 338536812690977651284) |

The direct floating-point feasibility run at 1453/4292 ended with a numerical error. The successful search started from a separating dual at 759/2242. It folded repeated witness factors into squares, absorbed mixed factors, retained two pure products, and adjusted the positive weights of groups of square factors at 1453/4292. Rounding the resulting factors produced the checked integers. The trials at 0.3385368 gave a positive objective for the grouped adjustments. That outcome leaves the full system at 0.3385368 unresolved.

Use the two C++ table builders documented above before running this numerical reconstruction. The final command also works by itself on the checked-in JSON, without numerical libraries or the C++ tables.

```sh
work=lean/.lake/ch6
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 experiments/ch6_mul_sdp.py 759/2242 all --split --threads 3
python3 experiments/ch6_mul_round.py "$work/products-all-split-0.3385370205173952.npz" 759/2242 all "$work/dual759.json" --scale 1000000000
python3 experiments/ch6_mul_prune.py "$work/dual759.json" "$work/small759.json" --divisor 100000
python3 experiments/ch6_mul_fold.py "$work/small759.json" "$work/fold759.json" --scale 100000
python3 experiments/ch6_mul_prune.py "$work/fold759.json" "$work/fold759-small.json" --divisor 10000
python3 experiments/ch6_mul_absorb.py "$work/fold759-small.json" "$work/mixed759.json" --scale 10000
python3 experiments/ch6_mul_prune.py "$work/mixed759.json" "$work/mixed759-small.json" --divisor 10000
python3 experiments/ch6_mul_linear.py "$work/mixed759-small.json" 759/2242 2000 "$work/quad759.json" --max-witnesses 2
python3 experiments/ch6_mul_linear.py "$work/quad759.json" 759/2242 2000 "$work/two759.json" --scalar-limit 2
python3 experiments/ch6_mul_rescale.py "$work/two759.json" 1453/4292 "$work/rescaled1453.json" --band 1
python3 experiments/ch6_mul_prune.py "$work/rescaled1453.json" "$work/record1453.json" --divisor 10000
python3 -S experiments/ch6_mul_verify.py experiments/ch6_record_alltime.json --interval
```

To regenerate the Lean inputs from the checked-in certificate, run the following after building the search tables. The finite host classification is independent of the certificate.

```sh
cert=experiments/ch6_record_alltime.json
for generator in flag6 linear6 gate6 product_data product_cache product_gate product_evidence; do
  python3 "experiments/gen_$generator.py" "$cert"
done
python3 experiments/gen_product_kernel.py
python3 experiments/gen_score_checks6.py
python3 experiments/gen_product_record.py "$cert"
git diff --exit-code -- lean
```

The [witness-product lemmas](lean/CaccettaHaggkvist/WitnessProducts6.lean) first sum over the extension vertices. This gives a square multiplied by one or more nonnegative neighborhood sums. The [kernel identity](lean/CaccettaHaggkvist/ProductKernel6.lean) proves that the fast integer evaluator computes the same score after summing over all 720 orders. The [class checks](lean/CaccettaHaggkvist/ClassChecks6.lean) cover every six-position graph that can occur. The [all-orders argument](lean/CaccettaHaggkvist/Certified6.lean) samples with replacement, so it also applies when positions coincide or the graph has fewer than six vertices.

The final Lean build completed 402 jobs. All nine public exports and the weighted theorem passed `#print axioms` with exactly `propext`, `Classical.choice` and `Quot.sound`. The standalone checker accepted `CaccettaHaggkvist.Solution`. Rerunning the certificate generators preserved every one of the 400 source-file hashes under `lean/CaccettaHaggkvist/`.

The [verification transcript](experiments/verify-ch6-products.log) includes the independent integer checks, the public axiom reports and the standalone replay of all 401 built project modules, including every six-vertex score shard. The replay used hard links to the project's compiled objects and checked its reported module names against the source tree. The two frozen specification files match commit `987b087`. The original classification and `OutRegularBlowup.lean` match commit `43f2ae3`.
