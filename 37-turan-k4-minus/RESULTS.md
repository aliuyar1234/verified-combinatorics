# Turán density of the broken tetrahedron

## Round 2

The seven-vertex certificate gives **π(K₄⁽³⁾⁻) ≤ 286799357/1000000000 = 0.286799357**. It improves the exact fraction of Falgas-Ravry and Vaughan by **2246341818029/25200000000000000**, approximately **0.0000891405483345**. All 8,157 host inequalities hold strictly. The tested seven-vertex program also has an exact obstruction at 0.28671. The lower bound from actual constructions is 2/7. Lidický and Volec report a stronger upper bound of **0.286504** from eight vertices. [Falgas-Ravry and Vaughan, Proposition 16 and ancillary certificate](https://arxiv.org/abs/1110.1623) · [Lidický and Volec, Tables 2 and 3](https://arxiv.org/html/2610.33850v1)

| Certificate | Exact upper bound | Evidence |
| --- | ---: | --- |
| Falgas-Ravry and Vaughan | 7229590138218029/25200000000000000 ≈ 0.2868884975483345 | Published maximum reconstructed |
| New factors and 38 signed degree rows | 28688848221/100000000000 = 0.28688848221 | Lean and independent integer checks |
| Full joint program including anchored Hessians and weighted subset induction | 286799677/1000000000 = 0.286799677 | Independent integer checks and the finite proof below |
| Sparse ordinary matrices, signed degrees, degree floors and ceilings, local curvature | **286799357/1000000000 = 0.286799357** | Unconditional Lean proof and independent integer checks |

### What the optimization established

CSDP optimized all 14 ordinary positive-semidefinite matrices from scratch. The program also allowed nonnegative multiples of the published matrices, signed degree differences, degree floors and ceilings, three local curvature directions, three four-root anchored Hessian matrices, three families of proper-subset inequalities and one two-root subset-square matrix. For a putative counterexample, the trial value is a lower bound on the maximizing density. The ceiling **0.28688849** follows independently from the signed-degree certificate. At the maximizer, conditional degrees share its unknown density up to the finite transfer error.

At trial 0.2865, the first full separation gave an all-host score of 0.28683874700978607. Moving the trial to 0.2868 tightened the degree floor. The following run used trace penalty 10⁻⁷ and a rolling pool of 1,500 hosts. After every solve the program checked all 8,157 hosts and priced the omitted linear constraints.

| Solve | Active linear columns | Restricted score | Maximum over all 8,157 hosts | Hosts at or above 0.2868 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 206 | 0.286796781070 | 0.425728477719 | 98 |
| 2 | 214 | 0.286798008105 | 0.299868312810 | 4 |
| 3 | 214 | 0.286798023557 | 0.286798023545 | **0** |

The standard-library verifier independently enumerates free seven-vertex graphs by adding edges, matches the published class list and scores all 41,111,280 labelings with integers. A separate calculation using complementary flags returns the same ordinary Gram sums. For the full certificate, the 18 integer factor matrices use denominator 10¹³. The rooted terms have 13 signed degree multipliers, 24 floors, 24 ceilings, 105 local curvature multipliers and 21 subset multipliers. The exact affine cutoff is **7618173909244474713231429137/26562700513851090000000000000 ≈ 0.2867996763082122**. The all-host score in the table uses the trial fixed at 0.2868. To get a density theorem at a different threshold, the verifier solves the threshold-dependent inequalities again.

As a separate numerical cross-check, removing every ceiling, subset term and anchored Hessian also gave zero host violations at trial 0.2868. Its last restricted score was 0.2867981557895617 and its all-host maximum was 0.28679815576442413.

The certificate used by Lean was obtained by refitting the ordinary matrices and the degree and curvature terms, then fitting nonnegative weights on individual Cholesky and eigenvector squares. This final LP minimizes the maximum host score without the SDP trace penalty. The refit kept **674 nonzero square columns out of 1,930** and **48 rooted multipliers**. These comprise 13 signed differences, 17 floors, two ceilings and 16 curvature multipliers. The first ordinary block is zero. Refitting the archived seed reproduced every integer factor and rooted multiplier exactly. Its rounded result has exact affine cutoff **868689244901899783095721669/3028909331621940000000000000 ≈ 0.2867993557393**. At the stated threshold the minimum normalized slack is **11455717127990574993/1400000000000000000000000000**.

### Exact obstruction for the seven-vertex program

The file `experiments/data/k4m_primal.json` assigns positive rational weights to 406 free seven-vertex graphs. Their total weight is one. Their average edge density is **28671/100000 = 0.28671**. The distribution bounds what these constraints can prove. The construction lower bound for the Turán density remains 2/7.

The independent standard-library verifier rebuilds the moments from all 2,046,240 labelings of the support. For every supported labeled five-root pattern, the conditional degree is exactly 28671/100000. This also checks the stronger system in which every conditional degree equals a single unknown density. Every degree ceiling, floor, local curvature inequality and proper-subset inequality holds. The 14 ordinary moment blocks and the anchored Hessian blocks are positive semidefinite, including all four anchor choices for each four-root type. For each supported six-root type the full local Hessian on the five directions eᵢ − e₅ is positive semidefinite. This covers every balanced six-root direction. Missing flags and root types have identically zero rows. The two-root subset-square moment is positive semidefinite at both endpoints 2/7 and 0.28688849, and hence throughout this interval by linearity. Positive semidefiniteness is checked with integers. A proposed integer square factor is accepted only if the exact residual has nonnegative diagonal entries that dominate the absolute off-diagonal row sums. The fallback checks successive fraction-free Schur complements and verifies that every zero pivot has a zero remaining row. The numerical solver plays no role in the verifier.

All these conditions hold simultaneously from **2/7** through **0.28671**. For each trial strictly below 0.28671 in this interval, the objective exceeds the trial. Averaging against the distribution contradicts any proposed certificate with nonpositive scores on every host. At 0.28671 the same argument excludes a certificate with a strictly negative score on every host. In particular, the tested seven-vertex program cannot certify **0.2865**. The distribution also shows that a proof based on these scores needs a threshold of at least 0.28671. The exact optimum between this obstruction and 0.286799357 remains open.

### From finite tables to arbitrary graphs

Suppose a weighted counterexample exists and choose one with the fewest base vertices. On its base graph, maximize the ordered cubic edge count at integer mass M, taking M to be a multiple of the starting mass. Scaling the initial weights preserves their strictly positive normalized gap. Increasing M therefore preserves a lower bound for that gap. Every proper restriction has fewer base vertices and satisfies the desired bound at every choice of weights.

* **Ordinary squares.** Sample all seven positions independently from the M clones. Condition on the roots. The two disjoint extensions are independent with the same law, so their expected product is a square. The sampled graph is free, including when positions coincide.
* **Degrees and local curvature.** A one-unit transfer bounds the difference between any two supported ordered link degrees by 2M. Their weighted mean is the maximizing cubic divided by M. The error in a signed degree, floor or ceiling is at most 2/M after normalization. For local curvature, add the direction coefficients at repeated root vertices. If each affected root has weight at least the sum of the absolute coefficients, both moves are feasible and the second difference gives the required sign. The chance of hitting a smaller weight is bounded by a constant times n/M. The constant depends on the finite row.
* **Proper subsets and subset squares.** The common root of the pair neighborhoods is always omitted. For any fixed roots, weighted induction gives the subset inequality exactly, including at the maximizing weights. For the two-root square, the subset depends only on the two roots. The next two samples evaluate the same signed one-point flag independently. Its squared conditional mean multiplies this nonnegative subset inequality.
* **Anchored Hessian squares.** Fix four roots, including the anchor a. Let F(x) be one integer factor column of the rooted one-vertex flag matrix, with |F| ≤ B. Take k additional independent samples Xᵢ and form the balanced integer direction d = Σᵢ F(Xᵢ)(1_{Xᵢ} − 1_a). If the anchor and all k samples have weight at least 2kB, both moves by d are feasible. The second difference then gives −tri(d,d,w)/M ≥ 0. Averaging also over the anchor, the probability of the exceptional event is at most 2kB(k+1)n/M, and the absolute normalized quadratic expression is at most 4k²B². Expanding the quadratic expectation gives k(k−1) copies of the desired two-extension contribution plus k diagonal contributions. Each diagonal contribution is at most 2B². First choose k large compared with the reciprocal of the initial gap, then choose the multiple M large. Both the diagonal error and the exceptional-event error can be made smaller than any prescribed positive tolerance. This argument also covers repeated sampled vertices and a root-dependent F.

The sum of these finitely many errors can be made smaller than the counterexample's fixed positive gap. The resulting expected score contradicts the verified negative host scores. This is the finite mathematical argument for the full certificate at 0.286799677.

### The Lean check

The public finite conclusion is **10⁹ × orderedEdgeCount(H) ≤ 286799357 × n³** for every free graph on n vertices. Each edge contributes six ordered triples. The asymptotic theorem uses the usual denominator n(n−1)(n−2). The weighted theorem applies the same bound to integer vertex weights and their total mass. `beat_frv2013` proves the frozen headline target. `beat_frv2013_exact` also checks the strict comparison with the unrounded ancillary fraction.

The formal weighted induction applies to all nonnegative integer weights on every proper subset. The maximizing cubic, one-unit transfer, degree-floor and degree-ceiling estimates, and local curvature estimate are formalized. For the signed-degree-only certificate, M = n(2Ln² + 1) suffices, where L bounds the signed multiplier. For the curvature certificate the integer mass is chosen relative to the starting weighted counterexample and the sum of the proved row error bounds.

`StrongGate.fastScore_eq` identifies the grouped expression with the semantic score for every seven-vertex graph. `StrongRecord.semantic_score_eq` identifies the actual cached number with that score on every catalog index, with no table-agreement hypothesis.

The formal evaluator partitions the 5,040 permutations into 70 splits for the one-root terms, 105 for the three-root terms, 21 for the five-root terms and 21 for the degree terms. Each host supplies a checked relabeling witness for each split. The shared tables contain 15, 1,106, 22,682 and 150 patterns respectively. Integer Gram entries are checked against factor rows using a packed multiplication with proved digit bounds. A proved row-size bound certifies every omitted square column is zero. The local curvature sum further groups the labelings by the last vertex. Its contribution for each of the 106 six-vertex root types is a linear combination of the 15 possible edges through that vertex. Checking those coefficients once leaves seven six-root witnesses per host. The two independent computations agree on the largest scaled curvature score, **−8248116332153213994960000000000**.

### Verification record

The independent Python verifier exited 0 on the sparse and full certificates. It reconstructed the published maximum and checked every one of the 41,111,280 labelings in each run. The rational obstruction verifier also exited 0. The sparse factors, rooted multipliers, Lean numeric tables and shard sources regenerated exactly.

With the pinned Lean 4.34.0 toolchain, `lake build`, `lake env lean TuranK4Minus/Verify.lean` and `lake env leanchecker TuranK4Minus.Solution` all exited 0. The axiom audit covered 46 declarations, including all eight public theorems in `Solution.lean`. Every dependency belonged to `propext`, `Classical.choice` and `Quot.sound`. The frozen definitions and targets matched commit `c6ac68c` byte for byte.

### Reproduce the exact checks

From the repository root, these commands require only the Python standard library, the shipped certificate files and the pinned Lean toolchain.

```sh
python3 experiments/k4m_verify.py experiments/k4m_degree_record.json --check-orbit-score
python3 experiments/k4m_verify.py experiments/k4m_curvature_record.json --check-orbit-score
python3 experiments/k4m_verify.py experiments/k4m_joint_record.json --check-orbit-score
python3 experiments/k4m_primal_verify.py experiments/data/k4m_primal.json
cd lean
lake build
lake env lean TuranK4Minus/Verify.lean
lake env leanchecker TuranK4Minus.Solution
cd ..
git diff --exit-code c6ac68c -- lean/TuranK4Minus/Defs.lean lean/TuranK4Minus/Targets.lean
```

For a fresh checkout with limited memory, `python3 experiments/k4m_build_checks.py --jobs 6` invokes Lake on six shard targets per batch and then builds the public library. The default build and the theorem audits above can then reuse the kernel-checked modules.

To reproduce the numerical optimization, first generate the hosts, permutation images and published scores using the commands under Round 1. Set `run` to that directory and `csdp` to an absolute path to a CSDP 6.2.0 executable. The converged run used CSDP commit `0dcf187` linked with OpenBLAS, with one BLAS thread. CSDP linked against Apple Accelerate failed inside the solver on this specific pool.

```sh
python3 experiments/k4m_tables.py "$run/hosts" "$run/images.bin" "$run/full" --full
python3 experiments/k4m_subset_gram.py "$run/images.bin" "$run/full"
mkdir -p "$run/sdp"
echo 'perturbobj=0' > "$run/sdp/param.csdp"
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 experiments/k4m_sdp.py \
  "$run/hosts" "$run/full" "$run/scores.npy" "$csdp" "$run/sdp" \
  --degree-ceiling --subset-gram --pool experiments/data/k4m_joint_pool.npz \
  --iterations 8 --rolling-hosts 1500 --trace-penalty 1e-7 --target .2868
python3 experiments/k4m_snapshot_fit.py "$run/hosts" "$run/full" "$run/scores.npy" \
  "$run/sdp/candidate-2.npz" "$run/fit.json" --trial .2868
python3 experiments/k4m_joint_export.py "$run/fit.json" "$run/full" "$run/full" \
  experiments/k4m_gram.json "$run/certificate.json" "$run/factors.json.bz2" --trial .2868 --target .286799677
python3 experiments/k4m_verify.py "$run/certificate.json" --check-orbit-score
```

The following command reconstructs the sparse Lean certificate from the archived integer seed. The local pricing used `--ceilings --all-local --price-grams 2` on the full solution's ordinary matrices. The final LP uses each individual square as a column and checks every candidate against every host.

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 experiments/k4m_sparse_fit.py \
  "$run/hosts" "$run/full" experiments/k4m_polish_seed.json \
  "$run/sparse.json" "$run/sparse-factors.json.bz2" --trial .2867996
python3 experiments/k4m_verify.py "$run/sparse.json" --check-orbit-score
```

The feasible distribution can be refitted from its support and checked independently as follows.

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 experiments/k4m_primal_search.py \
  "$run/hosts" "$run/full" experiments/data/k4m_primal.json "$csdp" \
  "$run/primal" "$run/distribution.json" --constant-degree --trial .28671
python3 experiments/k4m_primal_verify.py "$run/distribution.json"
```

The exact shipped integers are independent of the floating-point solver and BLAS version. Fresh directions can also be fitted on the entire host set with `k4m_joint_fit.py`. Its `--all-local`, `--auxiliary` and `--price-grams` options use violated rooted inequalities and negative eigenvectors of ordinary and auxiliary moment matrices to generate additional directions.

To regenerate the checked Lean tables in a fresh directory, use the following commands after generating the image file as above.

```sh
out="$run/generated"
mkdir -p "$out/GramTables" "$out/Routes"
d=experiments/k4m_degree_record.json
c=experiments/k4m_curvature_record.json
python3 experiments/k4m_degree_data.py "$d" "$out/DegreeData.lean"
python3 experiments/k4m_pack_gram.py "$d" "$out/GramTables"
python3 experiments/k4m_routes.py "$d" "$run/images.bin" "$out/Routes"
python3 experiments/k4m_gate5.py "$d" "$out/Gate5.lean"
python3 experiments/k4m_active5.py "$d" "$out/Routes/ActiveData.lean"
python3 experiments/k4m_fast_routes.py "$out/Routes" "$out/Routes/FastRouteData.lean"
python3 experiments/k4m_fast_gram.py "$out/GramTables" "$out/FastGram"
python3 experiments/k4m_joint_cache.py "$c" "$out/JointTables"
python3 experiments/k4m_joint_data.py "$c" "$run/images.bin" "$out/Routes" "$out/JointData"
for k in hosts shapes activity strong joint-shapes six; do
  python3 experiments/k4m_batches.py "$out" "$k"
done
```

---

## Round 1 archive

This archive describes the repository at commit `46124e6`.

The independently checked seven-vertex certificate gives **28688848288/100000000000 = 0.28688848288**. At the end of Round 1 the strongest unconditional density theorem exported by Lean was **1/3**. The record-level finite calculation passes exact integer checks, including strict inequalities in Lean for the supplied score rows. The formal identification of those rows with flag products on arbitrary sampled hypergraphs is outstanding. Neither headline record theorem is exported.

## Size of the improvement

Proposition 16 of Falgas-Ravry and Vaughan gives the printed upper bound 0.286889. The supporting file `anc/k4-.js` gives the stronger exact fraction **7229590138218029/25200000000000000 ≈ 0.2868884975483345**. Even the original certificate meets the numerical threshold in the frozen Lean target. The new rational bound improves the authors' exact fraction by about **0.00000001467**. This comparison establishes a difference between the two certificates. It does not settle publication priority for the extra digits. The conjectural value remains 2/7. [Proposition 16](https://arxiv.org/pdf/1110.1623) and [authors' source archive](https://arxiv.org/src/1110.1623).

| Certificate | Exact cutoff from host scores | Convenient strict threshold |
| --- | --- | --- |
| Published Gram factors | 7229590138218029/25200000000000000 | 0.286889 |
| Same factors, new nonnegative weights on 14 blocks | 120493165434016130400423731/420000000000000000000000000 | 0.28688849 |
| Reweighted factors, degree differences, degree floors and curvature | 10041097658835146416766248029/35000002642681600000000000000 | **0.28688848288** |

The first cutoff agrees exactly with the authors' claimed maximum. In the last row, a trial density enters some of the rooted terms. The verifier solves the resulting affine inequalities exactly. The strict validity interval consists of rationals greater than the stated cutoff, approximately **0.2868884828765780**. At the chosen threshold, the smallest normalized margin across all hosts is **119768542124759971/35000000000000000000000000000**.

## Which classes were checked

| Vertices | Isomorphism classes |
| ---: | ---: |
| 3 | 2 |
| 4 | 3 |
| 5 | 11 |
| 6 | 106 |
| 7 | 8,157 |
| 8 | 9,895,719 |

The C++ builder adds a vertex, rejecting a link as soon as it creates three triples on a four-set. It suffices to retain extensions in which the new vertex has maximum degree, since a maximum-degree vertex can always be deleted first. Sorting vertices by degree and minimizing over ties produces an isomorphism-invariant representative. The counts through order seven were unchanged when the maximum-degree pruning was added. The eight-vertex figure is the result of the C++ enumeration alone. The one-vertex builder emits its masks in colex order.

The independent Python verifier starts from the empty seven-vertex graph and adds **edges**. Every admissible graph can be reached this way. It uses lexicographic bit positions, compares the complete catalog with the published list up to isomorphism, reconstructs every Gram entry from factor rows, and sums over all **41,111,280** host labelings. The separate orbit-witness checker verifies all 285,495 single-edge additions to representatives. Of these, 74,479 add an edge already present, 133,516 have explicit forbidden witnesses, and 77,500 are relabelings of catalog entries. An independent seven-vertex list is also available in the authors' later codegree project. [Codegree verification data](https://honza.ucw.cz/proj/codeg-k4e/).

## Exact certificate argument

Write E for the indicator of an ordered edge. Fix a candidate rational c above the last cutoff. The row weights have common denominator S = 10¹³ in the winning certificate and 10¹⁰ in the ordinary certificate. The published Gram factors are exact integers after multiplication by 10⁷. The verifier checks that all 14 inner matrices in the authors' factorization are identity matrices. Each ordinary block is consequently a nonnegative multiple of a sum of squares.

The extra terms use an indicator f of a specified colored, induced root pattern. Its possible vertex relabelings preserve root colors. The color tuples for differences, floors and curvature are respectively (0,1,2,2,2), (0,1,1,1,1) and (1,1,−2,0,0,0). The certificate stores those patterns explicitly as masks. Each term below is averaged over the seven sampled positions.

* The signed degree row is f times the difference E(0,5,6) − E(1,5,6).
* The degree floor is f·(E(0,5,6) − c).
* The curvature row is f·(2E(0,2,6) + 2E(1,2,6) − E(0,1,6)).

The final nonzero root terms are 13 signed differences, six floors and two curvature inequalities.

For each host let I be its edge-density and all constant contributions, with the common denominator cleared. Let W be its nonnegative floor coefficient. If D is the common denominator for the constant terms, the local test is **I < c(D + W)**. The verifier checks each of these inequalities by integer multiplication. The minimum margin above is measured as (c(D + W) − I)/D.

Here is the finite argument that transfers those inequalities to graphs of arbitrary order.

1. Suppose an n-vertex free graph has ordered density greater than c. Choose M divisible by n. On the same base vertices maximize the ordered cubic form over nonnegative integer weights with sum M. A maximizer exists because the choice is finite. Uniform weights give the original density, so the maximizing weighted density is also greater than c. Write d(u) for the ordered weighted link degree and d(u,v) for the weighted codegree. Every codegree is at most M.
2. Moving one unit from a positive weight u to v changes the cubic by 3(d(v) − d(u)) − 6d(u,v). Optimality in both directions on the support gives |d(u) − d(v)| ≤ 2M. The weighted average degree is the cubic divided by M. Thus every positive-weight vertex satisfies d(u)/M² ≥ c − 2/M. A signed degree row has expected contribution at least −2|weight|/(SM). A floor row has expected contribution at least −2 weight/(SM).
3. For the curvature row take the direction with coefficients (1,1,−2) at the first three sampled roots. Add coefficients when two sampled roots are the same base vertex. If the three roots all have weight at least two, both steps are feasible. Adding the two optimality inequalities cancels the odd-degree terms and gives the stated nonnegative codegree combination, including repeated roots. A unit-weight base vertex is sampled with probability at most n/M in each position. On the remaining tuples the normalized codegree expression is at least −1. Thus the expected contribution of this row is at least −3n weight/(SM).
4. Sample seven positions independently with replacement from the M clones. Their pullback is free, even with repeated positions. Averaging over position permutations preserves this distribution. For an ordinary Gram column, conditioning on its roots leaves two independent extensions with the same distribution. The expected product is the square of their conditional mean. The sum of the edge term and the threshold term has strictly positive expectation.
5. Let η be the minimum verified normalized margin. Set C equal to twice the sum of the absolute signed-degree weights plus twice the sum of the floor weights plus 3n times the sum of the curvature weights. Choosing M = n(1 + ⌈C/(Sη)⌉) makes C/(SM) < η whenever n is positive, with the zero-error case immediate. For the shipped coefficients C equals 1,238,387,690 + 16,837,629n. The single choice **M = 36,681,492n** suffices for every n ≥ 1. The global score is greater than −η, whereas the local checks give at most −η. This contradiction proves the asserted all-orders inequality on paper. The graph on zero vertices satisfies it directly.

The winning certificate has no subset-induction coefficients or Hessian Gram coefficients. Its curvature terms need only the three-root direction. The packaged Lean development proves the cubic identities, the ordinary flag soundness implication, the arithmetic checks, and the general asymptotic corollary. The preceding combined argument for the record fraction has not been completed in Lean.


## What Lean establishes

* `Canon7.covers_free` proves that every graph of the frozen seven-vertex free type belongs to the catalog up to vertex relabeling and equality of edge membership. The proof starts at the empty graph, adds one edge at a time, checks every transition, and rules out the 140 forbidden labeled patterns using the frozen predicate. A base-2⁴¹ integer product evaluates a vertex permutation on an edge mask. Lean checks the product on all basis edges, proves the no-carry identity, and checks the complete transition table. `Canon7.of_representatives` exposes this result for arbitrary relabeling-invariant graph properties.
* `ScoreTable.checked` proves all 8,157 ordinary integer inequalities. `RootScores.checked` proves the corresponding inequalities at **0.28688848288**, including the extra constant and slope columns. The independent verifier matches every input column to the Lean data by isomorphism class. The degree and curvature variation identities have separate kernel proofs.
* `GramRecord.bound_of_host_scores` proves the ordinary **0.28688849** density bound **conditional on** a specific finite proposition. For every catalog index, the sum of the actual signed factors over all permutations of its graph must be nonpositive. The Lean evaluator contains the published factors themselves. Lean directly evaluates one labeled nonempty graph and proves end-to-end table agreement on the empty representative, including all 5,040 labelings.
* The outstanding proposition is named `GramRecord.TableAgreement`. It identifies that semantic permutation sum with the packed Gram numerator after threshold subtraction. `bound_of_table_agreement` turns a proof of that proposition into the frozen all-orders target. A direct attempt to decide the whole proposition exhausted the kernel recursion limit. The ordinary single-label test evaluates the actual factor sum. Running the same unoptimized calculation on all 41,111,280 labelings is the unresolved computational step. For the stronger bound the global degree and curvature error estimates must also be connected to the frozen target in Lean. The checked numerical rows alone do not discharge either obligation. `turan_k4minus_one_third` and its asymptotic corollary give the unconditional result that can currently be imported from `Solution.lean`.

## Numerical experiments

The baseline calculation reconstructs and re-scores the published factors. The optimizer can also rebuild the ordinary root-size 1, 3 and 5 pair tables directly. It enumerates all 5,040 orders of each host. Its full mode keeps distinct labeled-root flags. Its smaller mode keeps flags invariant under root automorphisms, which generally yields a weaker SDP.

At the trial value 0.286888484 the following maxima came from the LP on the published Gram blocks augmented with the indicated linear rows. They are floating-point screening results. Differences below solver tolerance cannot be assigned to an individual constraint family.

| Available extensions | Largest rescored floating-point value |
| --- | ---: |
| 14 Gram weights alone | 0.2868884891252 |
| Degree differences and floors/ceilings | 0.2868884829896 |
| Add local curvature inequalities | 0.2868884829388 |
| Add the tested neighborhood subsets | 0.2868884829388 |

The broader SDP experiments include ordinary Gram matrices, four-root anchored curvature Gram matrices, the (1,2,−3) and (1,1,−1,−1) local directions, and subset rows for unions of up to three neighborhoods sharing a root. For the anchored block the signed direction is the flag-weighted vertex measure minus its total mass at the distinguished root, giving the coefficient E(0,5,6) + E(0,4,6) − E(4,5,6). Its finite feasibility estimates were not needed by either verified certificate. The two-root subset-weighted square variant was not implemented.

Restricted full-matrix CSDP tests with 600–950 active hosts reached approximately 0.2857 on the restricted problems. All-host rescoring failed, even on the last iterate. This is why none of those iterates contributes a bound here. QR reduction followed by a centered Clarabel refit on the selected directions reached approximately 0.2868884828766 before integer rounding. The final certificate rounds this Clarabel solution to integer weights with denominator 10¹³. The pre-refit LP weights are preserved in `k4m_stationary_seed.json`. There was no certificate at 0.2865 or at 2/7. A strict uniform margin at 2/7 would itself conflict with the known lower-bound sequence if all error terms vanish.

For a future subset-induction certificate, minimality must be stated for **weighted base graphs**. Minimality in the number of vertices of an unweighted counterexample alone does not imply the weighted subset inequality. Likewise, scaling an integer maximizer does not justify assuming optimality at the new mass.

## Verification record

The standard-library Python record verifier exited 0, including a per-class comparison against all 14 Lean Gram input columns and both rooted input columns. The independent orbit checker exited 0. The C++ enumerator regenerated the same ordered seven-vertex mask list. All four generated Lean data files regenerated byte for byte.

With Lean 4.34.0, `lake build`, the public theorem audit in `Verify.lean`, and `lake env leanchecker TuranK4Minus.Solution` exited 0. The printed dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. Both frozen source files match commit `c6ac68c` byte for byte. These checks cover the unconditional and conditional theorems named above.

## Reproduction

Run the commands from this repository. The first two verifiers use only the Python standard library. The compressed data file is a copy of the published JSON, with SHA-256 **3d043d1c6edc5e518811e3f2f0b3c8401c7fc101c8e6b24cac94d962d3836ad4** after decompression. The verifiers check its hash and work offline.

```sh
python3 experiments/k4m_verify.py experiments/k4m_record.json \
  --lean-data lean/TuranK4Minus/ScoreData.lean --lean-roots lean/TuranK4Minus/RootData.lean
python3 experiments/k4m_check_orbits.py lean/TuranK4Minus/OrbitData.lean lean/TuranK4Minus/ScoreData.lean
python3 experiments/k4m_verify.py experiments/k4m_gram.json --lean-data lean/TuranK4Minus/ScoreData.lean

cd lean
lake build
lake env lean TuranK4Minus/Verify.lean
lake env leanchecker TuranK4Minus.Solution
cd ..
git diff --exit-code c6ac68c -- lean/TuranK4Minus/Defs.lean lean/TuranK4Minus/Targets.lean
```

Rebuild the enumeration, published scores, coefficient tables and numerical search using C++20, NumPy, SciPy and Clarabel. The runs here used Python 3.14.9, NumPy 2.4.6, SciPy 1.17.1, Clarabel 0.11.1 and CSDP commit `0dcf187`. Set `run` to a fresh temporary directory.

```sh
run=$(mktemp -d)
c++ -std=c++20 -O3 experiments/k4m_build.cpp -o "$run/build"
c++ -std=c++20 -O3 experiments/k4m_permute.cpp -o "$run/permute"
"$run/build" > "$run/hosts"
"$run/permute" < "$run/hosts" > "$run/images.bin"
bzip2 -dc experiments/data/frv-k4-minus.json.bz2 > "$run/frv.json"
python3 experiments/k4m_published.py "$run/frv.json" "$run/images.bin" "$run/scores.npy"
python3 experiments/k4m_tables.py "$run/hosts" "$run/images.bin" "$run/tables"
python3 experiments/k4m_correct.py "$run/hosts" "$run/tables" "$run/scores.npy" \
  "$run/candidate.json" --level 3 --target 286888484/1000000000
python3 experiments/k4m_export.py experiments/k4m_gram.json "$run/candidate.json" \
  "$run/tables" "$run/reconstruction.json"
python3 experiments/k4m_clarabel.py "$run/hosts" "$run/tables" "$run/scores.npy" \
  experiments/k4m_stationary_seed.json "$run/clarabel-refit.json"
"$run/build" 8 > /dev/null
```

The LP trial uses 0.286888484. Its exact check permits the seed threshold 0.286888483. The Clarabel fit uses that seed threshold. The final bound 0.28688848288 is selected from the refitted certificate’s exact validity interval. Weights may vary with solver version. To reproduce the committed integer calculations start from the shipped JSON. The optional full SDP run accepts a separately built CSDP executable.

```sh
python3 experiments/k4m_tables.py "$run/hosts" "$run/images.bin" "$run/full" --full
python3 experiments/k4m_sdp.py "$run/hosts" "$run/full" "$run/scores.npy" \
  /absolute/path/to/csdp "$run/sdp" --initial-hosts 600 --iterations 8
python3 experiments/k4m_search.py "$run/hosts" "$run/full" --seed "$run/scores.npy" --iterations 25
```

To regenerate the supplied Lean input tables from the exact data, write them into a temporary directory first and compare them with the committed files.

```sh
python3 experiments/k4m_lean_scores.py "$run/hosts" "$run/scores.npy" \
  experiments/k4m_gram.json "$run/ScoreData.lean"
python3 experiments/k4m_root_scores.py "$run/tables" experiments/k4m_record.json "$run/RootData.lean"
python3 experiments/k4m_closure.py "$run/hosts" "$run/images.bin" "$run/OrbitData.lean"
cmp "$run/ScoreData.lean" lean/TuranK4Minus/ScoreData.lean
cmp "$run/RootData.lean" lean/TuranK4Minus/RootData.lean
cmp "$run/OrbitData.lean" lean/TuranK4Minus/OrbitData.lean
python3 experiments/k4m_factors.py experiments/k4m_gram.json "$run/FactorData.lean"
cmp "$run/FactorData.lean" lean/TuranK4Minus/FactorData.lean
```
