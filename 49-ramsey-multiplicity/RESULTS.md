# Ramsey multiplicity results, 29 November 2026

Lean 4.34.0 proves both frozen Parczyk targets, both Erdős targets and both K₅ stretch targets. The strongest K₄ witness has a complete exact C++ recount. Its specific 7,680-class arithmetic certificate is still outside Lean.

| Quantity | Best bound obtained here | Comparison with strongest explicit public fraction located | Verification |
|---|---:|---:|---|
| K₄ | 0.030138836535857076… | lower by about 9.006 × 10⁻¹² | Exact integer recount of every coarse assignment on the weighted matrix |
| K₄, compact witness | 1013294255057839 / 33620705806123008 ≈ 0.0301389941335883 | below the frozen 2025 target | Unconditional Lean theorem, reusing the Van Seters–Jothimani construction |
| K₅ | 38166257399267207 / 23148188657298440192 ≈ 0.001648779434292095 | lower by about 1.524 × 10⁻¹³ | Unconditional Lean theorem and full C++ recount |

Both improvements over the November comparators are small refinements of public constructions. Neither K₄ stretch threshold was reached. Both exact Ramsey constants remain unknown. This is a local computational research result with no claim of independent refereeing or absolute priority.

## Which bounds were current?

Parczyk, Pokutta, Spiegel and Szabó give the two fractions frozen in this repository. The decimals from those fractions are 0.03014485703574286… and 0.00170767380867475…. Their paper appeared online in 2024 and in the 2025 volume. The published text itself reports a subsequent McKay improvement for K₄. [Paper](https://doi.org/10.1007/s10208-024-09675-6) · [Authors’ graphs](https://doi.org/10.5281/zenodo.6602512)

The Technion announcement of 21 January 2026 gives K₄ below 0.030139 and K₅ below 0.001652. The RSA 2025 abstract credits Noam Feinstein and Chaim Even-Zohar. These are announced inequalities. The later explicit public witnesses below support sharper numerical comparisons. [Seminar](https://math.technion.ac.il/events/noam-feinstein/) · [RSA 2025](https://dmg.tuwien.ac.at/rsa2025/)

I checked the public tables, the linked construction repositories, recent submissions and their consolidation proposals. The strongest explicit K₄ fraction I located was Emirhan İnan’s 24 November witness. For K₅ it was nütz’s 27 November witness at probability 299/457. The consolidations retain asterisks for both. These self-hosted certificates, seminar announcements and the peer-reviewed 2025 bounds have different publication status. Checking the arXiv and web results did not establish an exhaustive priority history. [İnan’s certificate](https://doi.org/10.5281/zenodo.24517224) · [nütz’s proof](https://github.com/cybergenesis621/math/tree/a79071215ee6698489da598fcafd4ebf7d978997/proofs/world-records/erdos-c89b-k5-ramsey) · [K₄ comparison](https://github.com/teorth/optimizationproblems/pull/460) · [K₅ comparison](https://github.com/teorth/optimizationproblems/pull/461)

## K₄ construction and exact certificate

The 7,680 × 7,680 symmetric integer matrix in `research/witnesses/k4.u32le.gz` is row-major, with little-endian unsigned 32-bit entries and probability denominator 2²⁴. There are 192 groups of 40 consecutive labels. Every fine label in group a has probability mass h[a] / (40 Σh), where the 192 integers are in `k4.masses`. The diagonal gives the red probability for two distinct sampled vertices assigned to the same label.

Starting from İnan’s matrix, exact minimization of the single coordinate (0,2484) changed its numerator from 3241905 to 3305133. Both symmetric entries changed. I then optimized the 192 group masses and took one projected gradient step on the fractional coarse pairs, rounding back to the original grid. The mass search and gradient are floating-point discovery tools. The verifier reads only the frozen matrix and the integer masses.

The reduced fraction is

```text
11578447828143476957935441983670815186184961547502217096069098967326841858657090381309
/
384170364850290433466641643658998818671185573722921755464999863920087800592319119360000
```

The previously reported fraction was
73070278155526479765345578606645339095483962096083909137 /
2424455836135488232949728695296387575646833376892026880000.
Our counter independently reproduced that fraction on the original matrix with equal masses. It then counted the modified witness from scratch.

For each multiset of four coarse labels, the counter multiplies by its number of orderings. The four fine labels are independently summed, including when coarse labels coincide. A forbidden hard edge kills that color. A permitted hard edge contributes 2²⁴. If two positions have no fractional edge between them, their fine-label sums factor once the other two fine labels are fixed. Otherwise all six edges are fractional and the counter sums the fine-label products directly. For the final witness the red and blue integer sums are

```text
92461887925784509527483045221478420855590166439538440602671570041280195080506263285736
92793277324511121799484026517254622123369218320497032934434013435949274658007182815208
```

Their common denominator is (40 Σh)⁴ × 2¹⁴⁴. Each two-edge contraction is at most 40 × 2⁴⁸. The implementation splits larger products into 64-bit limbs with 128-bit accumulators. Before mass factors, a coarse sum is at most 24 × 40⁴ × 2¹⁴⁴, which fits the 256-bit intermediate. The weighted total uses arbitrary precision. Twelve synthetic controls compare both colors separately with literal ordered tuples, including nonuniform masses, repeated labels, mixed patterns and fully fractional blocks.

For any n ≥ 4, sample the n labels independently with the stated masses, then draw each undirected edge independently conditional on its labels. Every four distinct sampled vertices have the counted probability of being monochromatic. Linearity of expectation and finite averaging give a symmetric coloring with density at most the displayed fraction. The remaining formalization gap is evaluating this particular large weighted table in Lean. The general finite averaging theorem and the smaller 192-class K₄ witness are kernel-checked.

## K₅ construction and exact certificate

The 512-class construction is nütz’s balanced sign refinement of Pinho’s binary Cayley step graphon. We retained the signs and masks, changed the base probability from 299/457 to 123/188 and recomputed every probability-dependent certificate. The smaller fraction comes from optimizing the already disclosed one-parameter polynomial. This is a parameter refinement. The construction and polynomial belong to their original authors. [Pinho’s base](https://github.com/rpinho/math-certificates/tree/1d38853f31112da873c632fb3d3bd05519eb832a/c89b/round4) · [Sign lift and polynomial](https://github.com/teorth/optimizationproblems/pull/425)

The three red numerators are 0, 58 and 188 over 188. The Lean proof counts the signed quartic correction and combines it with the rooted base counts. A second C++ program enumerates every multiset of five labels, including repetitions, without orbit or polynomial assumptions. It multiplies by the multinomial factor. Both methods give the same total

```text
red     1649602729025291942248577142620160
blue    1549961695134960937337225392160768
sum     3199564424160252879585802534780928
denom   188^10 × 512^5
```

## What happened in the searches

For a balanced m-label binary template and one color, let Aⱼ be the number of ordered j-cliques with the first label fixed to a chosen root. For a vertex-transitive template and inner color densities hₛ with h₁ = 1, the outer t-clique density is

```text
m^(1-t) × Σ over set partitions π of [t] of A_|π| × ∏ over blocks B of h_|B|.
```

For a diagonal coin with color probability z, hₛ = z^(s choose 2). For infinite self-iteration remove the one-block partition from the sum and divide the remainder by m^(t−1)−1. The two colors have separate recurrences. A second template inside every part is handled by inserting its color-specific densities as hₛ. Literal tuple enumeration on the four-cycle checks the coefficients through t = 5.

| PPSS template | Simple | Independent fair diagonal | Infinite self-iteration |
|---|---:|---:|---:|
| K₄, 768 parts | 4551721/150994944 | 145744883/4831838208 | 8059150043913/267180871974913 |
| K₅, 192 parts | 2320651/1358954496 | 15975881/8589934592 | 25291622266634639333/13544487552573442614029 |

For each original template, the difference between the uniform-diagonal polynomial at p and at zero has Bernstein coefficient zero at index zero and strictly positive coefficients at every other index. Thus **every p in (0,1] makes the original bound worse** in this family. Self-iteration also worsens both. A two-level test with the published 192-vertex template inside each original part gives 32237187924341/1068725302198272, respectively 3446376429881611/1846757322198614016 for K₄ and K₅. This directly resolves the proposed universal strict improvement.

The C++ orbit search covered all twelve requested orders, plus additional cyclic, direct-product and dihedral cases. It ran 256 proposal steps per group and clique size, with random and structured starts. The seeded sweep’s best binary values were 0.0301464495283586 for K₄ at order 1536 and 0.00165129618443416 for K₅ at order 2048. These short runs provide no optimality information. The two logs list job, order, clique size, initial numerator and best numerator over order^t. The code updates affected clique counts by pinning one flipped edge and dividing a clique’s contribution by the number of its flipped edges. Literal small-group controls and direct final recounts check the deltas. The five-clique update still scans triangles in a common neighborhood with bitset intersections. Its worst case exceeds quadratic time per proposal.

Two continuous Cayley runs at each of 192, 384 and 768 parts reached a best floating value of 0.0301389358968. The strongest K₄ result came from the larger, unrestricted fractional block-pair refinement. All numerical search outcomes separate from the two frozen witnesses are exploratory.

## Lean proof provenance

`FiniteModel.lean` and `Lift.lean` adapt nütz’s pure Init proof at commit `a79071215ee6698489da598fcafd4ebf7d978997`. Changes include module separation, exposing the four-vertex marginalization lemma, the new probabilities, and regenerating the ground counts in `LiftCount.lean`. The new four-vertex argument specializes the averaging method and uses an edge-list permutation proof. `Blowup.lean` identifies the list-fold counts and binomial coefficients with the frozen definitions. `Cayley.lean` and the Clebsch row shards certify the compact Van Seters–Jothimani model by pinning a vertex and using relabeling symmetries. `Incidence.lean` gives the k-times-clique-count identity for a uniform clique family with a transitive relabeling action. [Original K₅ proof](https://github.com/cybergenesis621/math/blob/a79071215ee6698489da598fcafd4ebf7d978997/proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean) · [Compact K₄ model](https://github.com/lukevs/k4-ramsey/tree/2cf216ba885fbb1b2d1b2d4920efeaa6ba438842/lean/K4Ramsey/Constructions/Clebsch192)

The final clean build, frozen-file diff, source scan, declaration audit and standalone leanchecker each exited zero. The scan covered 17 Lean sources. The audit covered 750 declarations in the project namespaces and checked their transitive axiom dependencies.

## Reproduction

Run from the repository root. The Lean build and exact witness replays work offline. C++ needs a C++20 compiler with unsigned 128-bit integers. The K₄ counter also uses Boost.Multiprecision headers. The Python replay needs NumPy.

```sh
export PATH="$HOME/.elan/bin:$PATH"
git diff --exit-code 8c17cd6 -- lean/RamseyMult/Defs.lean lean/RamseyMult/Targets.lean
python3 - <<'PY'
import pathlib,re
p=re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b|Lean\.(ofReduceBool|trustCompiler)')
files=[x for x in pathlib.Path('lean').rglob('*.lean') if '.lake' not in x.parts]
assert files and not [(x,m.group()) for x in files for m in p.finditer(x.read_text())]
PY
(cd lean && lake build && lake env lean Verify.lean && lake env leanchecker RamseyMult.Solution)
mkdir -p tmp
c++ -O3 -std=c++20 -I/opt/homebrew/include research/recount_k4.cpp -o tmp/recount
python3 research/verify_k4.py tmp/recount
c++ -O3 -std=c++20 research/recount_k5.cpp -o tmp/k5-recount
tmp/k5-recount
```

For the discovery replays, SciPy is also required. The matrix hash and masses in the stored witness determine the certified result across platforms. The gradient and eigensolver can vary in their final rounding on different BLAS implementations.

```sh
mkdir -p tmp/search256 tmp/seeded
curl -fsSL https://zenodo.org/api/records/6602512/files/graphs.zip/content -o tmp/graphs.zip
python3 research/diagonals.py tmp/graphs.zip
c++ -std=c++20 -O3 -pthread research/cayley_search.cpp -o tmp/searcher
tmp/searcher --test
tmp/searcher 256 4 tmp/search256 | sort -n
tmp/searcher 256 4 tmp/seeded warm | sort -n
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for n in 192 384 768; do
  for seed in 7 42; do
    python3 research/cayley_weights.py "$n" "$seed" "tmp/cw-$n-$seed.npy"
  done
done
src=https://raw.githubusercontent.com/emirhaninan/ramsey-multiplicity-k4/397ce2b10940fc498e69b9a0c3b8df339354cf0c
curl -fsSL "$src/witness/c89_w3_D24.json.gz" -o tmp/k4best.gz
curl -fsSL "$src/code/k4struct.py" -o tmp/k4struct.py
python3 research/k4_refine.py tmp/k4best.gz
python3 - <<'PY'
import numpy as np,gzip,json
r=np.array(json.load(gzip.open('tmp/k4best.gz'))['red_probability_numerators'],dtype=np.uint32)
r.tofile('tmp/original.bin')
r[0,2484]=r[2484,0]=3305133
r.tofile('tmp/single.bin')
PY
tmp/recount tmp/original.bin 192 40 16777216
tmp/recount tmp/single.bin 192 40 16777216 - tmp/terms.bin
python3 research/k4_weights.py tmp/terms.bin tmp/rebuilt.masses
PYTHONPATH=tmp python3 research/gradient_step.py tmp/k4best.gz tmp/regenerated.bin
tmp/recount tmp/regenerated.bin 192 40 16777216 tmp/rebuilt.masses
```
