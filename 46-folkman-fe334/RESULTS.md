# Edge Folkman number for triangles

**Lean 4.34.0 proves `Folkman.Solution.fe334_record : FolkmanUpper 652` without hypotheses.** The witness has 42,103 edges and 244,429 triangles. The theorem uses only Lean's standard distribution. The frozen graph definitions and benchmark targets are unchanged from `4d08ab1`.

## Kernel certificate for 652 vertices

The matrix acts on the 42,055 base edges. Each edge has one of 3,235 orbit indices and one of thirteen rotations. Let $Q=H+2I-49\Delta$ as defined below. The checker represents $Q$ by its weighted triangle incidences and ten class sums. It proves positivity over integer vectors directly in these edge coordinates.

* The witness is an integer upper triangular matrix $U$ whose diagonal is $D=2^{80}$. Each entry has absolute value at most $B=2^{81}$. The rotation action determines every row from thirteen slices per edge orbit. For every integer vector $x$, a positive integer multiple of $x$ is in the image of $U$. Lean proves this by triangular substitution.
* Multiply the sparse triangle rows of $Q$ by packed rows of $U$, adding the appropriate class sum. Each base-$2^{160}$ digit represents one output coefficient. Bounds on the inputs prevent carries between digits, and two bit masks simultaneously test the lower and upper bounds. Every coefficient of $QU$ strictly above the orbit-block diagonal has absolute value at most $E=2^{53}$.
* For each orbit the same products give a $13\times13$ diagonal block. Every block has quadratic form at least $M=2^{88}$ times the squared norm. Diagonal dominance proves this for 3,222 blocks. Exact Gram residuals certify the remaining thirteen. In the full congruence $U^{\mathsf T}QU$, each error entry is bounded by $NBE$, where $N=42{,}055$. The inequality $N^2BE\le DM$ pays for every row of errors. The triangular substitution then gives $x^{\mathsf T}Qx\ge0$.
* Lean verifies the triangle incidences, their multiplicities, the orientation of each reconstructed edge, and coverage of the graph's base edges. In an avoiding coloring every weighted triangle has zero energy. Two opposite signs in one class of size $b$ would contribute $2b$ to its class deficit, forcing $98b\le2N$. Every class violates that inequality. The existing apex proof finishes the argument for the ten class-pair colors.

The floating-point calculation only proposes the integer witness. It solves triangular systems in the seven Fourier modes and corrects the proposals with the residual of the physical integer product. The proof checks the submitted integers independently. The 103 binary files in `certificates/triangular652/` occupy 696,915,924 bytes. The factor files omit lower triangular prefixes and repeated sign-extension bytes. The group files contain subtotals for the class sums. The standalone command `python3 scripts/check_triangular652.py` reads these files, rebuilds the matrix from `weights652.txt`, and checks the thirteen exceptional pivots independently by fraction-free elimination.

From `lean/`, run `lake build`, `lake env lean Verify.lean`, and `lake env leanchecker Folkman Verify`. The namespace audit includes private declarations. A token-aware source scan distinguishes the declaration keyword `axiom` from `#print axioms`, and the proof hole `admit` from the word `admits` in the frozen lower-bound documentation.

The measured Lake build took 658.35 s for 460 jobs with eight Lean worker threads and zero warnings. Running `Verify.lean` separately took 1.09 s, and `leanchecker Folkman Verify` took 966.63 s with six worker threads. A fresh 650-by-650 principal-block pilot of the zero rotation mode took 19.63 s to build and 4.03 s to replay its packed row checks. Timings are wall-clock measurements on this machine.

## Round 2 construction and exact check

Delete the two 65-element sets with exponents 0 and 4 described below, and delete base labels 0, 157, 314, and 471. Keep 628. Add the published apex with its surviving neighbors, without translating the neighborhood. The 651 base vertices have 42,055 edges and 244,257 triangles. The apex adds 48 edges and 172 triangles. Multiplication by 53¹² fixes the residue classes modulo five. Its action yields 3,235 base-edge orbits and 18,789 base-triangle orbits, each of length 13. The checker independently enumerates the physical edges and triangles and exhausts them by orbit expansion.

The 18,789 triangle weights have denominator 10¹⁰. Seven numerators are negative. This is permitted because every individual triangle term vanishes on an avoiding sign coloring. Positivity of the entire quadratic form is tested independently of the signs of these weights.

Two exact checks passed. The original template argument gives a lower bound greater than 0.000415 for the lifted matrix. A second check proves the specific integer inequality used in Lean directly, as follows.

1. Group the base edges by their unordered pair of classes. The ten group sizes are 13 times (320, 325, 320, 328, 328, 323, 320, 325, 325, 321). Write Δ for the diagonal matrix of the group size at each edge minus the matrix with entry 1 for two edges in the same group and 0 otherwise. Twice its quadratic form is the sum of (xᵢ−xⱼ)² over ordered within-group pairs. For any two edges e,f in a group of size b, this sum is at least b(xₑ−x𝒻)². Lean proves this inequality over integers.
2. Let H here denote the weighted triangle matrix **before** dividing by 10¹⁰. The second certificate tests Q = H + 2I − 49Δ. Since 49b ≥ 200,000 for every group, positivity of Q gives 200,000(xₑ−x𝒻)² ≤ 2xᵀHx + 4‖x‖². For signs, disagreement gives 800,000 on the left. An avoiding coloring gives zero triangle energy and 4 × 42,055 on the right. Thus it agrees on every class pair. Lean checks the resulting apex obstruction for all 1,024 masks.
3. To verify positivity with adequate numerical clearance, change coordinates by D = I + SSᵀ/13, with S the twelve template columns on physical edges. This is invertible because its quadratic form is at least the squared norm. A separate Lean calculation verifies an integer right inverse up to a positive scalar for 13D. The change acts only in the constant rotation mode, where it is I + TTᵀ with T the template rows on edge representatives. The checker computes U = Q₀T directly from triangle incidence: the class Laplacian kills T, and the largest absolute entry of H₀T is 14. The constant-mode update is UTᵀ + TUᵀ + T(TᵀU)Tᵀ. The other six conjugate-paired modes retain their original coefficients. The verified lower bound for DQD/10¹⁰ exceeds 0.000414.
4. The checker uses thirteen integer phase pairs with scale P = 2²⁹. For every triple of offsets r,s,d it checks the real part of the sum over k of phase(kr) × conjugate(phase(ks)) × phase(kd). Its target is 13P³ if s=r+d modulo 13 and zero otherwise. Call the maximum absolute error E. The corresponding two-phase inner-product error is F relative to the scaled identity 13P². Lean independently checks E ≤ 52P² and F ≤ 26P. No trigonometric identities are needed.
5. Multiply each edge-orbit vector by the analysis frame with entries conjugate(phase(kr))/P. The average squared transformed norm differs from the physical squared norm by at most (F/P²)‖x‖². For each shift coefficient in the physical matrix the triple product gives a reconstruction error at most E/(13P³) per entry. Summing over the thirteen possible destination offsets gives a row-error bound equal to the maximum absolute physical coefficient row sum times E/P³. The extra constant-mode matrix synthesizes exactly because the zero-frequency phase is P. These bounds give the physical lower bound from the verified block lower bounds.
6. SciPy proposes triangular factors, rounded at scale 2²⁷. All acceptance calculations use integers or exact fractions. The checker verifies triangular support, integer coefficient bounds, every row norm against overflow, and the real and imaginary Gram residuals. It computes the lower triangular tiles once, compares the exact conjugate products with both halves of the proposed block, and allows ten units per column for the Fourier and Gram floors. The checker uses the exact phase and frame errors in the final bound.

**Earlier Fourier certificate.** The original formalization checks K₄-freeness, apex paths, orbit and weight coverage, and the implication `fe334_record_of_matrixBound`. The unconditional theorem above uses the integer triangular certificate for the physical matrix and reuses the apex contradiction. The following sparsification experiment concerns the earlier Cholesky factors.


**Sparsification measurement.** On frequency 1 of the centered 652 certificate, 82.56% of the lower-triangular complex entries survived rounding. Dropping entries with |Re|+|Im| below 0.00001 left 82.54% and increased the measured residual from 0.0000716 to 0.004589. The shift was 0.00055. At threshold 0.001 the residual exceeded 4. The failed 0.00001 trial can be reproduced by adding `--drop 1343` to the centered check. This experiment concerns these factors and this ordering.

## Round 2 scouting

* The new scan covers every multiple of five from 5 through 780. For 104 orders, reduction modulo two or three properly colors the base with at most three colors; a single apex adds at most one vertex color. Such a graph admits a triangle-avoiding edge coloring inherited from K₅. At the 52 remaining orders, the scan enumerates **all** multiplicative subgroups containing −1, including noncyclic ones. A K₄ prunes every overgroup. Among 979 K₄-free connection sets, 882 missed a third class on a representative edge. For 90 more, SAT produced an independently checked, non-class-constant avoiding base coloring invariant under translation by five. A stored 73-vertex quotient coloring gives a further nonrigid base at order 365. The checker tests every quotient triangle and verifies a disagreement within a base class pair. Six passed these filters, at base orders 265, 305, 635, 665, 685, and 775. Their rigidity remains open here. A nonrigid base can still merit a different arrowing argument.
* Keeping all five multiples of 157 and deleting exponents 0 and 6 gives a second verified 656 example. The certificate weights agree on negated triangles. The base admits the order-130 group generated by the order-65 action and negation. Negation conjugates translation by +157 to translation by −157, and does not preserve the published apex neighborhood. The checker uses 33 blocks for the order-65 subgroup. It makes no assumption of a cyclic action of order 130.
* The 591 construction deleting the three 65-orbits with exponents 0,4,8 has 177 edge orbits and 938 triangle orbits under its order-195 symmetry. Three edge orbits miss a third class. For each such edge there is a pentagon coloring in which flipping just that edge still avoids every monochromatic triangle: choose the missing class as the unique one whose two other edges agree. Full base rigidity therefore fails for this construction. One family of further deletions at 604, 617, 630, and 643 retained all twelve apex obstructions but the initial balanced weights failed the zero-frequency positivity test. These outcomes do not settle arrowing. A further 651-vertex weight search initialized from the winning 652 weights also failed to produce a positive block bound.

## Round 2 reproduction

From the repository root, use Python with NumPy and SciPy, and Lean 4.34.0 from the checked-in toolchain file. Floating-point libraries may return different factor proposals. The exact residual test decides acceptance.

```sh
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p tmp
python3 scripts/scan_five.py --solver "$(cd lean && lake env which cadical)"
python3 scripts/scout_punctures.py
python3 scripts/certify.py 656 --separation 6
python3 scripts/certify_puncture.py 652 4 certificates/weights652.txt 55
python3 scripts/certify_puncture.py 652 4 certificates/weights652.txt 55 --centered
python3 scripts/check_triangular652.py
python3 scripts/certify_puncture.py 653 6 certificates/weights653.txt 460
python3 scripts/certify_puncture.py 653 6 certificates/weights653.txt 200 --centered
python3 scripts/emit_round_two.py 652 4
python3 scripts/emit_weights.py 652 4 certificates/weights652.txt
python3 scripts/emit_basis.py 652 4
git diff --exit-code 4d08ab1 -- lean/Folkman/Defs.lean lean/Folkman/Targets.lean
! rg -n --glob '*.lean' '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' lean
(cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Folkman Verify)
```

The frozen-file comparison, token-aware scan, Lake build, namespace audit, and full replay passed. The audit covered 61,999 declarations under `Folkman.Solution` and printed the dependencies of the unconditional endpoint.

An earlier fault-injection run added 1,000 to the first 652 weight and was rejected by the signed-incidence check. The 653-vertex intermediate example deletes exponents 0 and 6 and three of the five multiples of 157.


The remainder records the previous round's 656 certificate and its literature comparison.

## Comparison with the literature

* Dudek and Rödl used the nonzero fifth powers modulo 941 as edge differences. Their graph has 88,454 edges and 707,632 triangles. Deleting the residues 0, 2, …, 160 gives the later 860-vertex example. Lange, Radziszowski and Xu also tried other deletions.
* The construction giving **786** starts with Lu's circulant on the additive group modulo 785. Two vertices are adjacent when their difference belongs to the multiplicative subgroup generated by 53. An extra vertex is adjacent to the 60 labels in Section 3.3 of the paper, reproduced in `scripts/candidates.py`. This gives 61,290 edges and 428,881 triangles. The reported cut upper bound 857,750 is strictly below 857,762. These are cuts on the graph of **edges** of the original graph. Each nonmonochromatic triangle contributes two crossing pairs of edges and each monochromatic triangle contributes zero. Thus the exact arrowing test is maximum cut strictly below twice the number of triangles. A largest bipartite subgraph of the original graph gives a *lower* bound on its largest triangle-free subgraph. Moreover, every graph has a cut containing at least half its edges, so the proposed strict half-edge extremal sufficient condition can never occur.
* **785** here is the base order. Every difference in the subgroup is a unit modulo 5. Map the vertices to their five residue classes and color the pairs around a pentagon red and its diagonals blue. This explicitly avoids monochromatic triangles on the base, including every induced subgraph of the base.
* The best published interval found in the search was **21 to 786**. The June 2026 revision of the recent paper below still calls 786 the record. The search did not locate a published 785 bound. Exoo's cubic residues modulo 127 remain a candidate.

Primary sources include [Lange, Radziszowski and Xu, Theorems 1–3 and Table 2](https://www.cs.rit.edu/~spr/PUBL/fe334mc12.pdf), [Bikov and Nenov, 2020](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf), [Hassan, Radziszowski and Van Overberghe, 2026](https://arxiv.org/abs/2605.16542), and [*Some remarks on Folkman graphs for triangles*, 2026 revision](https://arxiv.org/abs/2506.14942).

## Construction

Keep the extra vertex and all its surviving incident edges. Puncture only the base. Let D consist of the five multiples of 157 modulo 785. For the 781-vertex construction, delete D. For 716, also delete all residues 53^(12i) + 157j for 0 ≤ i < 13 and 0 ≤ j < 5. For 690, also delete the two 13-element orbits 53^(12i+1) and 53^(12i+2). For 664 use exponents 12i+j for j = 1, 2, 3, 4 as the additional four orbits in place of the two. For the strongest example, 656, keep the five multiples of 157. Delete the two sets {53^(12i+e)+157j : 0 ≤ i < 13, 0 ≤ j < 5} for e = 0 and 5. All these formulas are modulo 785.

| Order with extra vertex | Base edges N | Extra-vertex degree | Base triangles | Extra triangles | Verified lower bound c |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 781 | 60,450 | 59 | 420,420 | 263 | 1/2 |
| 716 | 50,765 | 53 | 323,440 | 210 | 1/100 |
| 690 | 47,086 | 52 | 288,405 | 202 | 3/200 |
| 664 | 43,498 | 52 | 255,021 | 202 | 11/1000 |
| **656** | **42,575** | **53** | **247,910** | **207** | **11/1000** |


The certifier indexes an edge orbit by the first edge found in sorted vertex order. To choose a triangle representative, move each of its three edges to its own representative and take the lexicographically least of the three translated triangles. Sort these representatives lexicographically. The certificate files contain one integer weight per representative in this order, with denominator 10¹⁰. For 781 and 716 the cyclic symmetry sends a base label x to ax + 157, with a equal to 53⁴ and 53¹², respectively. For 656 use the same symmetry as for 716. For 664 and 690 it sends x to 53¹²x. The orders are respectively 195, 65 and 13. All edge orbits have full length. On the five multiples of 157 in the 656-vertex example the vertex orbit has size five. There are no edges between these five vertices. A triangle stabilizer either fixes each vertex or permutes the three cyclically. The latter is impossible for orders 65 and 13. In the order-195 action its order-three subgroup fixes the classes modulo 5 individually, and each triangle has three different classes.

## Why the matrix certificate proves rigidity

Index real coordinates by the N undirected edges of the surviving base. Let B have one row per triangle with ones on its three edges. Let w be the rational triangle weights, and let dᵢ be the sum of weights of triangles through edge i. Put

    H = 3 Bᵀ diag(w) B − diag(d).

For a sign coloring x with no monochromatic triangle, each component of Bx is +1 or −1. Consequently xᵀHx = 0 exactly. This also explains why an approximate lower bound on an eigenvalue, without a verified error allowance, cannot finish this argument.

Let S have 12 columns, one for each undirected Hamilton cycle of the complete graph on the five residue classes. Its column is +1 on the edges whose class pair belongs to the cycle and −1 elsewhere. Put K = SSᵀ/N. The checker verifies a strictly positive lower bound c for H + K. The following estimates turn that bound into the required conclusion.

1. For a fixed edge and sign column σ, group its incident triangles by the third vertex class. The three total integer weights differ pairwise by at most 12. In each group, the coefficient in (Hσ)ᵢ is 3 times the triangle sign sum minus σᵢ. The three coefficients sum to zero and each has absolute value at most 4. For example, for a red edge there are two third classes giving triangle sign sum +1 and one giving −1. Subtracting the smallest group total shows that |(Hσ)ᵢ| ≤ η = 144/10¹⁰.
2. On the ten distinct row types of S, the 12-by-10 matrix of sign columns transposed has Gram matrix G satisfying G² = 24G. Each type occurs at least N/12 times. Both finite facts are checked. Hence the positive eigenvalues of SᵀS are at least 2N. Indeed, its kernel equals that for the ten types, and on the perpendicular complement the quadratic form dominates (N/12)G.
3. Write x = p + y with p in the column span of S and y perpendicular to it. Write p = Sb with the minimum-norm coefficients. Then ‖b‖ ≤ ‖p‖/√(2N). Since each column of HS has norm at most η√N, we get ‖Hp‖ ≤ √6 η‖p‖ ≤ 3η‖p‖. Also Ky = 0, so yᵀHy ≥ c‖y‖². Expanding xᵀHx = 0 gives c‖y‖² ≤ 9ηN, using ‖x‖² = N.
4. Each vector in the span of S is constant on each class pair. If even two coordinates of x on one class pair differed, their contributions to ‖y‖² would be at least (1−t)² + (−1−t)² ≥ 2. The checked constants satisfy 9ηN < 2c. This excludes every such disagreement.

Thus all base colors come from ten bits. For each of the 1,024 masks, Lean either exhibits a base triangle already monochromatic, or checks two alternating implication paths from the same extra-vertex edge, one for each possible color. A step uses an actual triangle with the extra vertex: if a spoke and a base edge have the same color, the other spoke must have the opposite color. Each path ends by forcing the starting spoke to have its opposite color. This completes the mathematical implication from the matrix test to arrowing.

## Exact matrix check

Write an edge as (e,r), where e is an orbit representative and r a cyclic offset. For a triangle with three such pairs (i,rᵢ), add 3w to the coefficient M[rⱼ−rᵢ,i,j] for every ordered pair of its edge positions. Subtract w on the three incidence diagonals. This represents H as a block circulant. On vectors of the form x[e,r] = exp(2πikr/h) v[e] the resulting matrix is the sum of M[d] times exp(2πikd/h), where h is the period. The h characters span all vectors, by the finite geometric-sum identity. Conjugate frequencies give the same positivity check. The sign columns have period b = 5 or 1 in the cyclic offset. The block of K vanishes unless k is divisible by h/b. Otherwise its block is the sum over 0 ≤ d < b of the phase times S[0] S[d]ᵀ/(bm), where m = N/h. This follows by summing the actual entries of SSᵀ/N. Cycling through all twelve sign columns makes the entries depend only on the offset difference.

For the 656-vertex witness the checker also multiplies every complex factor by its conjugate transpose and checks the entrywise residual independently of the square-root recurrence. Direct signed-incidence multiplication bounds the maximum component of 10¹⁰ Hσ by 12 over all twelve templates. The orbit audit expands the 3,814 triangle representatives and removes every expanded triangle exactly once from a separately enumerated triangle set.

The checker encloses each real and imaginary part of each phase within one unit of a fixed integer scale P. It uses Machin's identity, alternating rational Taylor sums for arctangent, and rational Taylor sums for sine and cosine. All accepting calculations use integer arithmetic or exact fractions. For order 656 there are 33 blocks of dimension 655. The checker uses a diagonal shift of 0.0275 and bounds the maximum residual row sum by 12437682872781/2147483648000000 (less than 0.0058). Each row's total absolute coefficient mass is below 250 for H and at most 12 for K. Replacing the phases therefore costs at most 2(250+12)/P per absolute row sum. Flooring each real and imaginary matrix contribution costs at most another 4m/P.

After subtracting a positive diagonal shift, the checker constructs a Gaussian-integer triangular factor with scale F. In column j it subtracts all earlier dot products. The integer square root leaves a diagonal residual at most 2 times the integer pivot plus one. Euclidean division by that pivot leaves each component of a subdiagonal residual smaller than the pivot, plus one unit for rounding to the F² scale. Hermitian symmetry bounds the reverse entries. Thus a uniform additional absolute row error is (2m+2)(maxPivot+1)/F². Bounds on intermediate products protect the signed 64-bit calculations from wraparound. The sum of these errors is strictly below the shift minus c in every block. By the Hermitian row-sum bound and nonnegativity of LL*, each exact block is bounded below by cI. The resulting conclusion is rigorous conditional on the ordinary arithmetic implementation and the reduction above.

## Lean interface to the outstanding arithmetic proof

The checked theorem `milestones_of_integerCertificate` derives all three frozen propositions `Beat786`, `Beat785` and `Le700` from `IntegerCertificate`. The latter quantifies over arbitrary symmetric **integer** edge values. Its inequality follows from the same projection estimate: for two edges e,f of the same class pair, (xₑ−x𝒻)² ≤ 2‖y‖². Consequently

    100000000 (xₑ−x𝒻)² ≤ 2 E_W(x) + 2592 ∑ᵢ xᵢ².

Here E_W is the weighted triangle energy with integer weights before division by 10¹⁰. Indeed c·10¹⁰ ≥ 100000000 and 18η·10¹⁰ = 2592. The existential lists in the Lean premise are instantiated mathematically by the actual weighted triangles and the 42,575 base edges once each. Lean checks that the energy is zero on an avoiding sign coloring, derives equality of colors on each class pair, constructs the ten-bit mask, and applies the extra-vertex obstruction. The outside-Lean argument establishes this premise with the stored weights. Generating and checking its proof term inside Lean remains open. Lean also checks the residue formulas for both the deletion and connection sets and the 60-label neighborhood used for the extra vertex.

## Other searches

A scan tested 116 symmetric cyclic multiplicative-subgroup candidates at odd orders 101 through 783 coprime to 15, requiring at least six common neighbors per edge and K₄-freeness. Fourier blocks and linear-program cuts searched for nonnegative weights on affine triangle orbits. None produced a strict positive arrowing certificate. This search covers only the stated family and filters. On Exoo's graph, unrestricted edge-color variables give 2,667 variables and 19,558 ternary clauses, plus one clause fixing a single edge by global color reversal. CaDiCaL 2.1.2 reported UNKNOWN after 120 seconds and 2,221,634 conflicts. This has no bearing on whether Exoo's graph arrows.

On the punctured 785 family the weight search initially balanced the three third-class totals at each edge orbit by least squares. It then raised the smallest eigenvalues of the symmetry blocks using triangle gradients projected back onto the balance equations. On 656 vertices the final weights were clipped to a small positive floor, rebalanced, and rounded to integers. Search tolerances are irrelevant when reproducing the certificate from the committed weights. Several further 651-vertex punctures did not pass the numerical test. Their arrowing status remains unresolved.

## Reproduction

Run from the repository root. The exact certificate checker requires Python 3 and NumPy. The exploratory spectral search also requires SciPy. The build uses only Lean's standard distribution.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/candidates.py 941
python3 scripts/candidates.py 786
python3 scripts/certify.py 781
python3 scripts/certify.py 716
python3 scripts/certify.py 690
python3 scripts/certify.py 664
python3 scripts/certify.py 656
python3 scripts/scan.py
mkdir -p tmp
python3 scripts/candidates.py 127 --cnf tmp/127.cnf
(cd lean && lake env cadical -t 120 ../tmp/127.cnf)
git diff --exit-code 4d08ab1 -- lean/Folkman/Defs.lean lean/Folkman/Targets.lean
(cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Folkman.Solution)
```

The frozen-file comparison, Lake build, full namespace audit, and `lake env leanchecker Folkman.Solution` all exited 0. The audit covered 92 declarations. Running leanchecker explicitly on the four new imported modules also exited 0. The 656-vertex certificate passed both integer residual checks. Increasing its first integer weight by 1,000 in a separate fault-injection run was rejected by the incidence-balance assertion.
