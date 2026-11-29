# Three-color parametric Rado numbers

**Round 3 proves the exact value in Conjecture 1.1 for every admissible pair with \(3\le b\le10\).** The unit-offset family \(a=bt+1\) with both parameters unbounded and the full conjecture remain open. Two new upper bounds cover genuinely two-parameter regions. A polynomial obstruction explains why fixed nonunit offsets resist integer-polynomial identity graphs. The earlier exact results at \(b=2\), at (49,31) and at (83,52) remain verified. Both Round 1 lower bounds cover their full original parameter domains. The lower bound for Conjecture 1.2 covers the full two-parameter region, including every admissible pair with \(b\ge a+2\). The 2025 paper proved that bound for \(b=a+1\) and odd \(a\ge7\). The paper already proved the full lower bound for Conjecture 1.1. [Ahmed, Zaman and Bright](https://arxiv.org/abs/2505.12085)

A lower bound supplies one coloring that works up to the integer before the predicted answer. An upper bound must show that every coloring fails at the predicted answer.

| Target | Result in this project |
|---|---|
| `Conjecture_1_1_Lower` | Kernel-checked in full by `conjecture_1_1_lower`. |
| `Conjecture_1_2_Lower` | Kernel-checked in full by `conjecture_1_2_lower`. |
| `Conjecture_1_1_Upper` and `Conjecture_1_1` | Exact for every admissible pair with second coefficient at most ten. A larger upper bound holds throughout the domain, with sharper bounds on two-parameter subregions. The exact result for arbitrary second coefficient remains unresolved. |
| `Conjecture_1_2_Upper` and `Conjecture_1_2` | No general proof or disproof. All legal pairs for \(a=3,5\) are kernel-checked. A necessary condition on any avoiding coloring is proved for every admissible pair. |

## Round 3. Exact values through the second coefficient 10

Lean proves the published formula for **every admissible pair with \(3\le b\le10\)**. The first coefficient has no upper limit. The earlier \(b=2\) result is outside the published domain. Write \(N=a^3+a^2+(2b+1)a+1\). The new exact statements are packaged by `conjecture_1_1_b_through_eight` and `conjecture_1_1_b_through_ten`. [Public statements](lean/RadoNumbers/Solution.lean)

| \(b\) | Exact admissible range | Affine starting values \(a_0\) | Additional finite cases | Lean theorem |
|---:|---|---|---|---|
| 6 | \(a\ge 11\) | 13, 17 | 11 | `exact_abb_b_six` |
| 7 | \(a\ge 11\) | 15, 16, 17, 18, 19, 20 | 11, 12, 13 | `exact_abb_b_seven` |
| 8 | \(a\ge 13\) | 17, 19, 21, 23 | 13, 15 | `exact_abb_b_eight` |
| 9 | \(a\ge 14\) | 19, 20, 22, 23, 25, 26 | 14, 16, 17 | `exact_abb_b_nine` |
| 10 | \(a\ge 17\) | 21, 23, 27, 29 | 17, 19 | `exact_abb_b_ten` |

Each row covers all coefficients in its stated range that are coprime to \(b\). Each affine certificate proves infinitely many values by writing \(a=bs+a_0\) with \(s\ge0\). A concrete certificate fills each listed gap. The kernel checks the edge equations, bounds and propagation proof. The new JSON inputs total 197.3 MiB. The 22 symbolic proofs use 398–642 vertices each. An independent Python implementation checked all 33 new certificates, including the compulsory endpoint edge. [Saved certificates](lean/RadoNumbers/Certificates) · [Independent replay results](experiments/round3_recheck.jsonl)

### What the fixed-coefficient proofs use

I decoded every vertex in the residue-one certificates, undid the shift, and used the common coordinate \(t=(a-1)/b\). The diagnostic also stores every vertex as an exact rational polynomial in \(a\). I regenerated the original 59,600 symbolic vertices at width 3 and tested each vertex and each ordered edge against their specializations. An edge counts as lifted if some triple of symbolic preimages is an actual edge before specialization. [Comparison script](experiments/abb_lift_diagnostic.py) · [Every vertex and its preimage count](experiments/round3_lift_diagnostic.json)

| \(b\) | Certificate vertices | Missing vertices | Individually lifted edges / certificate edges | Unlifted edges whose three vertices all have preimages |
|---:|---:|---:|---:|---:|
| 2 | 150 | 0 | 1,350 / 1,350 | 0 |
| 3 | 170 | 1 | 1,527 / 1,533 | 0 |
| 4 | 257 | 44 | 1,518 / 2,567 | 143 |
| 5 | 370 | 154 | 1,491 / 5,193 | 7 |
| 6 | 529 | 239 | 1,695 / 7,653 | 134 |
| 7 | 474 | 252 | 1,105 / 7,011 | 88 |
| 8 | 594 | 332 | 1,360 / 9,293 | 37 |
| 9 | 606 | 366 | 1,258 / 9,815 | 5 |
| 10 | 437 | 330 | 401 / 7,813 | 0 |

At \(b=2\), every edge lifts individually. The abstract symbolic graph still admits three colors, so those edge-by-edge choices cannot give a single consistent lift of the forcing graph. Specialization can identify distinct symbolic vertices and force them to have the same color. The original orthant started at \(b=3\), so the row at 2 is an algebraic comparison only. A separate integer feasibility test let each vertex of each of the four old graphs take *any* value in \([1,N]\). Z3 ruled out all four at \((19,6)\). At \((22,7)\) it ruled out the first three and reached its time limit on the fourth. These are solver diagnostics. [Realization test](experiments/abb_realization.py) · [Search outcomes](experiments/round3_search.jsonl)

At \(b=3\) the one missing vertex is \(9a-27\). At 4 the missing constants include 32. At 5 they include 45, 50, 70, 75 and 80. The cubic coefficients also vary within a single certificate. For example, the \(b=4\) core uses all of \(0,1/4,1/2,3/4,1\) in the \(a^3\) position. In the \(b=5\) core, 243 of 370 labels have zero constant coefficient as polynomials in \(a\). Thus many useful vertices lie in the same residue class modulo \(a\). The residue-one core has 529 vertices at 6 and 474 at 7. These counts describe the extracted proofs and give no monotone lower bound on proof size.

The successful fixed-coefficient search uses anchors \(X=h a^2+c_1a+c_0\) with \(X(r)\equiv0\pmod b\), where \(a=bs+r\). Constants include blocks \(jb^2\) and their neighbors \(jb^2\pm b\). The graph includes the translated columns \(aX/b+c\) and the endpoint. The coefficient \(h\) can range from 0 to \(b\). After finding an inconsistent graph, the generator trims it and emits a propagation proof without symmetry assumptions. [Block search](experiments/abb_block_search.py) · [Certificate construction](experiments/abb_trim.py) · [Search outcomes](experiments/round3_search.jsonl)

For example, these two commands regenerate the symbolic input for \(b=8,\ r=3\) using Python with python-sat and Lake on the path. Run them from the problem directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python experiments/abb_block_search.py 8 3 2 3
python experiments/abb_trim.py experiments/abb_block_8_3.json --extra 180
```

The saved proof input is sufficient for a Lean build. [Replay modules](experiments/round3_modules.py)

### Two mathematical obstructions

**Every sharp forcing graph must contain one particular ordered edge.** Let \(F=a(a^2+a+b+1)\). Extend the lower-bound interval coloring to \(N=F+ab+1\) by coloring \(N\) red. The only possible monochromatic triple is
\[
 (b^2,\;F+1,\;N).
\]
All three of these numbers are indeed red and satisfy the equation. To see why this triple is necessary, write the first input as \(bu\). A red first input requires \(b\mid u\). A second red input above \(F\) is therefore at least \(F+1\), and its output is at least \(F+1+ab=N\). Equality gives \(u=b\). The original interval proof excludes the other cases. Pulling this coloring back to any forcing graph identifies the required edge even when labels coincide. [Witness coloring and graph theorem](lean/RadoNumbers/Conj11Lower.lean)

This rules out **homogeneous integer cubics in \((a,b)\)** at the sharp endpoint even on \(a=bt+1\). More generally, suppose each vertex has residue \(b^3 c_i\) modulo \(a\), with \(c_i\) fixed as \(t\) varies. At fixed \(b\ge3\), take \(a\) larger than every \(|b^2-b^3c_i|\). None of those differences can vanish, so no vertex can equal \(b^2\). The necessary edge is missing. The quotient may vary arbitrarily. The same obstruction holds along any unbounded admissible sequence at fixed \(b\), including \(a=bt-1\). An unrestricted polynomial in \((b,t)\) can include \(b^2\) directly, so that larger class remains open on this slice. [Unit-offset obstruction](lean/RadoNumbers/HomogeneousObstruction.lean)

**For every fixed positive offset \(r\ge2\), no finite integer-polynomial identity graph can force the sharp endpoint over the whole region \(a=bt+r\).** Fix a sufficiently large \(t\). An in-range polynomial in \(b\) has degree at most three along this slice. Positivity and the upper bound on an unbounded set imply the same bounds eventually at every integer \(b\), since a polynomial has eventual constant sign. The graph can now be tested at a large multiple of \(r\). Although that pair is outside the coprime domain, its ordered polynomial identities still hold.

Write \(B\) for the polynomial variable and \(X=BQ\). Each identity gives \(Z-Y=(tB+r)Q\). Since \(r\ne0\), the constant and linear coefficients propagate divisibility by \(B\) and \(B^2\). Use those *formal* divisibility tests in the interval coloring. Give the sharp endpoint blue. In a possible blue edge whose output is the endpoint, the second input is divisible by the test value \(b\). The output \(Y+(bt+r)Q\) is then divisible by \(r\), while \(N\equiv1\pmod r\). The other cases follow from the interval inequalities. The two-parameter Lean theorem assumes bounds only at coprime specializations and even allows the coefficients in \(b\) to depend arbitrarily on \(t\). A cofinal version also covers negative nonunit offsets under its stated slope hypothesis. At \(r=2\), restricting the bounds to odd \(b\) still leaves this obstruction in \(\mathbb Z[b,t]\). Allowing integer polynomials in the new coordinate \((b-1)/2\) changes the class of labels and escapes this argument. [Two-parameter obstruction](lean/RadoNumbers/ProductObstruction.lean) · [Common-divisor coloring](lean/RadoNumbers/IntegerPolynomialObstruction.lean)

There is also a necessary modular-inverse witness **inside every sharp forcing graph**. Recolor only the endpoint blue. A monochromatic triple must end there, and both inputs are now blue multiples of \(b\) at most \(b(a^2+a)\). Writing the first input as \(bq\) shows that the second input equals \(as+1\) for some
\[
2b+1\le s<b(a+1),\qquad b\mid as+1.
\]
Thus \(-s\) is an inverse of \(r\) modulo \(b\) whenever \(a=bt+r\). This is an actual requirement on certificates for the exact endpoint. [Inverse witness theorem](lean/RadoNumbers/Conj11Lower.lean)

The identity \(ru-bv=1\) would prevent this common-divisor test, because an integer dividing both \(r\) and \(b\) would divide 1. It also gives \(au=b(tu+v)+1\). Using a proof for coefficient \(au\) would require a further argument controlling the color of the rescaled first input and the new endpoint. The obstruction leaves this modular-inverse parameterization and graphs whose size grows with \(b\) available.

### Upper bounds with both parameters unbounded

A forcing certificate for \((dT+r)X+cY=cZ\) can be used at the rational parameter \(T=u/k\) for all \(u\ge0\), \(k\ge1\). Replace each vertex \(p(T)\) by the integer \(k^3 p(u/k)\). The checked bound, with \(a=du+rk\) and \(b=ck\), is
\[
 R_3(ax+by=bz)\le a^3+k a^2+(2c+1)k^2a+k^3.
\]
It follows directly from the five coefficient identities and the four range comparisons in the original certificate. [Homogenization theorem](lean/RadoNumbers/HomogeneousUpper.lean)

| Two-parameter region | New upper bound | Previous cubic upper bound |
|---|---|---|
| \(b=5k,\ a\ge14k,\ 5\nmid ak\) | \(a^3+k a^2+11k^2a+k^3\) | \(a^3+25k a^2+175k^2a+125k^3\) |
| \(b=10k,\ a\ge29k,\ \gcd(ak,10)=1\) | \(a^3+k a^2+21k^2a+k^3\) | \(a^3+50k a^2+700k^2a+1000k^3\) |

In both rows \(a\) and \(k\) vary independently subject to the listed conditions. Choosing the residue certificate with \(a\equiv rk\pmod c\) makes \(u=(a-rk)/c\) integral. For \(k>1\) these bounds still exceed the proposed exact value. Across the larger domain including \(b=1\), the known exact value \(a^3+5a^2+7a+1\) already excludes a uniform replacement by \(a^3+a^2+O(ab)\). [Fivefold region](lean/RadoNumbers/ScaledSliceFive.lean) · [Tenfold region](lean/RadoNumbers/ScaledSliceTen.lean) · [Published one-coefficient result](ref/arxiv.tex)

**A short progression test.** At every positive scale \(q\), consider \(q\) times
\[
 b^2,\quad ab+b^2,\quad ab+2b^2,\quad(a+b)^2,\quad a^2+3ab+b^2.
\]
If these five points use at most two colors, one of five equations among them is monochromatic. Label the points \(A,B,C,D,E\). The triples \((A,A,B)\) and \((B,B,D)\) force \(A\) and \(D\) to share a color under the two-color assumption. Then \((A,D,E)\) and \((C,A,D)\) force both \(E\) and \(C\) to take the color of \(B\), contradicting \((C,B,E)\). Thus an avoiding three-coloring must use all three colors at every scale whose five points fit. [Lean proof](lean/RadoNumbers/FivePointReduction.lean)

At \((19,6),(22,7),(25,8)\), I included *every* fitting scale, the compulsory endpoint triple and every equation among those vertices. All three graphs still had avoiding colorings. The same happened on a symbolic \(a=bt+1\) graph using 105 scale formulas and 1,211 vertices. Additional block searches on the unit-offset family, including the even and odd parameter lattices, are recorded below. These tests leave both the full unit-offset family and unrestricted Conjecture 1.1 unresolved. [Five-point searches](experiments/abb_five_point_search.py) · [Search outcomes](experiments/round3_search.jsonl)

| Unit-offset lattice, \(t\ge2\) | Block width | Candidate vertices | Outcome |
|---|---:|---:|---|
| \(b=3+u\) | 1 | 18,145 | Avoiding coloring |
| \(b=3+u\) | 2 | 67,217 | Solver limit |
| \(b=4+2u\) | 1 | 53,964 | Avoiding coloring |
| \(b=4+2u\) | 2 | 306,895 | 25-minute time limit |
| \(b=5+2u\) | 1 | 53,549 | Avoiding coloring |
| \(b=5+2u\) | 2 | 372,324 | 25-minute time limit |

The width-two search on all \(b\ge3\) reached its per-round conflict limit after 159 iterations. The two width-two parity runs had no verdict after 25 minutes each. A separate search that started with the explicit interval coloring and allowed at most 24 vertex colors to change reached its conflict limit on all three width-two graphs. These results give no obstruction to an unrestricted integer-polynomial core on \(a=bt+1\). [Product block templates](experiments/abb_product_blocks.py) · [Color repair search](experiments/abb_repair_coloring.py)


## Round 2. Exact infinite families

Write \(N=a^3+a^2+(2b+1)a+1\). The following equalities concern the original equation \(ax+by=bz\). Here \(a\) has no upper limit.

| Second coefficient | Exact range | Lean theorem |
|---|---|---|
| 2 | Every odd \(a\ge7\) | `exact_abb_b_two` |
| 3 | Every \(a\ge4\) coprime to 3 | `exact_abb_b_three` |
| 4 | Every odd \(a\ge7\) | `exact_abb_b_four` |
| 5 | Every \(a\ge7\) coprime to 5 | `exact_abb_b_five` |

The last three rows together are `conjecture_1_1_b_through_five`, with the published coprimality and strict inequality as hypotheses. The first row is a separate family outside the published assumption \(b\ge3\). Its lower bound follows from the same interval coloring with the weaker assumption \(b\ge2\). The 2025 paper reported the \(b=2\) formula over a finite computed range in its observations table. [Ahmed, Zaman and Bright](ref/arxiv.tex)

### How the exact proofs work

In a fixed residue class, write \(a=bt+r\). A vertex can now be an integer polynomial in \(t\), including expressions such as \((a-r)/b\). This records integrality information that a graph of identities in \(\mathbb Z[a]\) alone misses. For \(b=3\), the two-round integer-polynomial closure in \(a\) admitted a coloring on 31,783 vertices and 8,309,217 triples. After splitting modulo 3, one closure iteration already found a contradiction in the residue class 2.

The saved concrete cores helped identify where to search. Each triple has the form \((bq,p,p+aq)\), so its last two vertices are equal modulo \(a\). In the (83,52) core, 381 vertices outside the multiples of 52 lie in the residue \(52^2\bmod83=48\). At (49,31), the residues 31 and \(31^2\bmod49=30\) account for 399 and 344 such vertices. This motivated searching around \(p=0,1,b,b^2,-1,-b\) modulo \(a\). Integer anchors have the form \(X=c_2a^2+c_1a+c_0\). If \(X(r)\equiv0\pmod b\), then \(aX/b\) is an integer polynomial in \(t\). Searching these differences produced forcing graphs for every required residue at \(b=3,4,5\). [Closure search](experiments/abb_closure.py) · [Residue search](experiments/abb_residue_search.py) · [Search records](experiments/round2_search.jsonl)

The certificates below use \(a=dt+r\), with \(t\ge0\) and the indicated starting coefficient \(r\). A single row proves the upper bound for infinitely many \(a\). Each triple carries five checked coefficient equalities, including the degree-four coefficient of \((dt+r)X+bY-bZ\). Coefficientwise bounds on each shifted cubic prove that its value lies between 1 and \(N\) for every \(t\ge0\). Different labels may evaluate to the same integer. [Polynomial checker](lean/RadoNumbers/SymbolicCertificate.lean) · [Array-valued interface](lean/RadoNumbers/ArrayCertificate.lean)

| \(b\) | \(a\), for every \(t\ge0\) | Vertices | Equation triples | Learned RUP clauses |
|---:|---|---:|---:|---:|
| 2 | \(2t+7\) | 150 | 1,350 | 7,802 |
| 3 | \(3t+4\) | 170 | 1,533 | 9,693 |
| 3 | \(3t+11\) | 267 | 2,841 | 27,630 |
| 4 | \(4t+9\) | 257 | 2,567 | 34,114 |
| 4 | \(4t+11\) | 226 | 2,364 | 15,456 |
| 5 | \(5t+11\) | 370 | 5,193 | 22,077 |
| 5 | \(5t+12\) | 377 | 4,706 | 17,231 |
| 5 | \(5t+13\) | 311 | 4,330 | 15,562 |
| 5 | \(5t+14\) | 356 | 5,133 | 15,289 |

Finite certificates fill the remaining coefficients. These are \(a=5,8\) at \(b=3\), \(a=7\) at \(b=4\), and \(a=7,8,9\) at \(b=5\). No finite gap remains at \(b=2\). The (49,31) finite proof separately covers a point where the strict parameter inequality holds by exactly one. [Certificate files](lean/RadoNumbers/Certificates) · [Boundary proof](lean/RadoNumbers/BoundarySlackOne.lean)

CaDiCaL supplied a propagation trace. The shared replayer assigns each vertex its three possible colors, forbids every monochromatic certified triple, and constructs ordinary Lean implications for the solver's deductions. The kernel checks each closed polynomial edge once and checks the final contradiction. As negative controls, a positive triple with a false equation and a zero triple with a true equation both failed at the edge check. A separate Python implementation recomputed the coefficient identities, bounds and RUP conflicts of all ten symbolic certificates. [Lean replayer](lean/RadoNumbers/FiniteCertificate.lean) · [Negative controls](experiments/round2_negative_control.log) · [Independent check](experiments/round2_recheck.jsonl)

The shifted cubic labels use four base-16,777,216 digits, starting with the constant coefficient. For example, the label 1 is the constant polynomial 1. All digits are exact natural numbers. To independently replay the coefficient checks and all RUP deductions, run `python3 experiments/abb_check_symbolic.py` from the problem directory. The inputs are the JSON files imported by Lean. [Independent checker](experiments/abb_check_symbolic.py)

### An upper bound for both parameters

For every \(1\le b\le a\), without a coprimality assumption, `abb_homogeneous_upper` proves
\[
 R_3(ax+by=bz)\le a^3+5a^2b+7ab^2+b^3 .
\]
Together with the full lower bound this determines the leading term \(a^3\) for each fixed admissible \(b\) as \(a\) grows. More generally the ratio to \(a^3\) tends to one along admissible pairs with \(b/a\to0\).

The proof uses a 40-vertex graph for \((T+1)X+Y=Z\). Its 184 triples have a 1,448-step RUP refutation. Write \(u=a-b\). Replace each cubic \(p_0+p_1T+p_2T^2+p_3T^3\) by the integer \(p_0b^3+p_1ub^2+p_2u^2b+p_3u^3\). The coefficient identities give \(aX+bY=bZ\). The upper envelope \(14+20T+8T^2+T^3\) gives the displayed bound. This homogenizes the cubic from the one-coefficient family studied by Chang, De Loera and Wesley. [Lean proof](lean/RadoNumbers/HomogeneousUpper.lean) · [Paper and Appendix](ref/cdw2022/RadoDraft.tex)

### Why unshifted integer polynomials cannot prove the exact endpoint

Fix \(b\ge2\). Suppose a finite list of polynomials in \(\mathbb Z[T]\) takes values in \([1,N(T,b)]\) for arbitrarily large positive integers \(T\), and the proposed triples satisfy \(TX+bY=bZ\) identically. **The abstract graph always has an avoiding three-coloring.** Lean proves this for integer cubics in `cofinal_integer_cubic_graph_three_colorable`. Any nonzero polynomial satisfying these bounds on an unbounded sequence has degree at most three, by its leading term. The kernel theorem even allows each vertex to have its own unbounded sequence of in-range specializations. [Lean obstruction proof](lean/RadoNumbers/IntegerPolynomialObstruction.lean)

To see the reason, choose a sufficiently large multiple \(A\) of \(b\). Each polynomial and its distance below the endpoint eventually have constant sign, so every vertex is still in range at \(A\). Apply the lower-bound color rule at \(A\), interpreting divisibility by \(b\) or \(b^2\) as divisibility of **every polynomial coefficient**. Give every vertex whose value equals the endpoint the blue color.

An identity has \(X=bU\) and \(Z=Y+TU\), with \(U\) an integer polynomial. Multiplication by \(T\) shifts coefficients, so coefficientwise divisibility survives the cancellation steps of the lower-bound proof even at this noncoprime test value. The interval inequalities exclude red and gray triples as before. In a blue triple, the first two inputs have values below the endpoint. The second input must have every coefficient divisible by \(b\). Consequently \(Z(A)=Y(A)+A U(A)\) is divisible by \(b\), whereas \(N(A,b)\equiv1\pmod b\). The endpoint cannot be its output. The remaining blue case is the ordinary lower-bound argument.

This also explains a limit of splitting the two-parameter domain. In any **finite** proposed cover of the full wedge by fixed graphs over \(\mathbb Z[a,b]\), fix an admissible second coefficient and let the first coefficient grow through coprime integers. Some graph would have to work on an unbounded subsequence. Specializing its second parameter gives precisely the graph ruled out above. The exact certificates in this project use the new integer parameter \(t=(a-r)/b\). Their vertex polynomials can have denominator \(b\) when written in \(a\). The obstruction leaves these residue-class certificates, parameter-dependent graphs and other proof methods available.

### Where the exact two-parameter search stands

After exchanging coefficient names, the 2022 two-parameter theorem requires \(b\ge a+2\). The 2025 conjecture assumes \(b<a\). The region in the Lean statements was used directly. For example, \((49,31)\) satisfies it while \(49/31<(1+\sqrt5)/2\).

Separate symbolic searches for \(a\ge2b\) and \(a<2b\) produced colorings on graphs of 69,193 and 74,360 vertices. The wider formulas on \(a=bt+1\) and \(a=bt-1\) also admitted colorings, with 27,232,421 and 23,060,574 triples respectively. These colorings concern the chosen graphs. Neither an exact upper bound nor an interval counterexample follows for general unbounded \(b\). [Two-parameter closure](experiments/abb_wedge.py) · [Product families](experiments/abb_product_region.py) · [Search records](experiments/round2_search.jsonl)

On the affine slice \(a=2b+1\), the integer-cubic graph and both half-integral residue grids were colorable. On the boundary orbit \((a,b)\mapsto(5a+3b-1,3a+2b)\), reducing polynomial identities modulo the exact slack-four equation yielded a colorable 101,037-vertex graph. The 98,549-vertex slack-one search exhausted its solver conflict limit. Neither outcome settles those infinite boundary families. [Affine-slice search](experiments/abb_ray_grid.py) · [Boundary quotient search](experiments/abb_boundary_symbolic.py)

## The full lower bound for Conjecture 1.2

Let \(N=a^3b\). The following coloring avoids every solution on \([1,N-1]\). Call the colors green, red and blue.

1. Color every multiple of \(a\) that is not divisible by \(a^2\) green.
2. For \(a\nmid n\), let \(s=n\bmod a\). Color \(n\) red when \(2s<a\) and blue otherwise. Since \(a\) is odd, complementary nonzero residues always have opposite colors.
3. For \(n=a^2v\), we have \(1\le v<ab\). Give \(n\) the two-color value defined below for \(v\).

To define that last value, let \(0\le r<b\) be the unique residue satisfying \(ar\equiv v\pmod b\). Coprimality gives its existence and uniqueness.

| Condition | Assign red precisely when |
|---|---|
| \(r=0\) | \(2v<ab\) |
| \(r>0\) | \(v<ar\), or \(v=ar\) and \(r\ge a\) |

All other entries are blue. In particular, for \(1\le u<b\), the value at \(au\) is red exactly when \(u\ge a\). The exact two-color Rado number in this range was already determined by Harborth and Maasberg. The construction here gives a self-contained Lean proof of the lower bound needed for the three-color lift. [Harborth and Maasberg, Theorem 1](https://www.cs.umd.edu/users/gasarch/TOPICS/RADO/RRR/all2colradofor.pdf)

**Why the two-color rule works.** Suppose \(X+Y=bu\) with \(0<u<b\), and let \(r,s\) be the residues for \(X,Y\). They are both zero or both positive with \(r+s=b\).

- If both residues are zero, two red inputs give \(X+Y<ab\), hence \(u<a\) and the output \(au\) is blue. Two blue inputs give \(X+Y\ge ab\), hence a red output.
- If both residues are positive, two blue inputs give \(X+Y\ge a(r+s)=ab\), again a red output. Two red inputs give \(X+Y\le ab\). Equality would require \(X=ar\), \(Y=as\) and both \(r,s\ge a\), contradicting \(b<2a\). Thus the output is blue.

**Why the lift works.** For an original solution, coprimality gives \(z=au\) and \(x+y=bu\). If \(z\) is green and both inputs are green, then \(a\mid x+y\), so \(a\mid u\). This contradicts the green rule at \(z\). Every remaining candidate for a monochromatic solution has \(a^2\mid z\), hence \(a\mid x+y\). Inputs outside the multiples of \(a\) have complementary, nonzero residues and opposite colors. If an input is divisible by \(a\), so is the other. Both must then be divisible by \(a^2\) to share the output's color. Divide the three entries by \(a^2\). The divided output is less than \(ab\), and coprimality writes the divided equation as \(X+Y=bU\) with output \(aU\) and \(0<U<b\). This is exactly the two-color problem just proved.

## The full lower bound for Conjecture 1.1

Put \(C=ba\), \(D=b^2a\), \(E=b(a^2+a)\), \(F=a(a^2+a+b+1)\). The last point below the conjectured Rado number is \(F+C\). The Lean proof uses the paper's partition in this equivalent form.

- An integer \(v\) is red if \(v>F\), or \(v\le C\) and \(b\nmid v\), or \(v\le D\) and \(b^2\mid v\).
- Of the remaining integers, multiples of \(b\) up to \(E\) are blue. All others are gray.

Write any solution as \(x=bu\), \(z=au+y\), with \(u,y>0\). The parameter hypothesis gives \(aC+D\le F\). Also \(b(a^2+a+2b+1)\le F\), because the difference is \((a-b)a^2+a^2+a-b-2b^2>0\). Consequently any solution below the claimed number satisfies \(x\le F\).

- **Red.** Red \(x\) must be at most \(D\) and divisible by \(b^2\). Thus \(b\mid u\), \(u\le C\), and \(au\ge C\). A red \(y>F\) would send \(z\) past \(F+C\), so \(y\le D\). Now \(C<z\le aC+D\le F\). A red \(z\) therefore satisfies \(z\le D\) and \(b^2\mid z\). Since \(b\mid au\), also \(b\mid y\). The red rule then gives \(b^2\mid y\), hence \(b^2\mid au\). Coprimality gives \(b^2\mid u\), so \(z=au+y>D\).
- **Blue.** All three entries would be divisible by \(b\). Coprimality gives \(b\mid u\), so \(b^2\mid x\). Since \(x\) is blue this forces \(x>D\), hence \(u\ge b(a+1)\). Then \(z>E\).
- **Gray.** A gray multiple \(x\) of \(b\) must exceed \(E\), and every gray \(y\) exceeds \(C\). Thus \(u\ge a^2+a+1\) and \(z>F\), where the coloring is red.

## An upper-bound reduction for Conjecture 1.2

For any positive scale \(q\), consider the two progressions
\[
\{qbi:1\le i\le a\},\qquad \{qaj:1\le j\le b\}.
\]
If their union uses at most two colors, there is already a monochromatic solution in \([1,qab]\). This is proved in Lean by adapting Harborth and Maasberg's binary progression argument. At \(q=a^2\), it follows that any counterexample to the three-color upper bound must use **all three colors** on the union of \(a^2b[1,a]\) and \(a^3[1,b]\). In fact, it must do so at each of the scales \(1\le q\le a^2\). [Harborth and Maasberg, Lemmas 5 and 8](https://www.cs.umd.edu/users/gasarch/TOPICS/RADO/RRR/all2colradofor.pdf)

Here is the binary argument. Write \(F(i)\) and \(G(j)\) for the colors on the first and second progressions. We have \(F(a)=G(b)\). Whenever \(F(i)=F(j)\) and \(i+j\le b\), the output \(G(i+j)\) must have the other color. The three values \(G(2),G(b-2),G(a)\) also cannot all agree, as their underlying numbers solve the equation.

Write \(c=F(1)\). If all of \(F\) has color \(c\), the pair \(a,b-a\) contradicts \(F(a)=G(b)\). Let \(p\) be the first index of the other color. The sums of two indices below \(p\) force \(G(s)\ne c\) for \(2\le s\le\min(2p-2,b)\). Hence \(2p\le b\), since otherwise \(2,b-2,a\) would all have that same color in \(G\). The pair \(p,p\) now gives \(G(2p)=c\).

If \(F\) never returns to \(c\), choose indices in \([p,a]\) summing to \(b\). They force \(G(b)=c\), in conflict with \(F(a)\). Otherwise let \(t>p\) be the first return. The pair \(1,t\) forces \(G(t+1)\ne c\). The pair \(p,t+1-p\) consequently forces \(F(t+1-p)=c\). By minimality this index is below \(p\), giving \(1\le2p-t<p\). Finally the pair \(t,2p-t\) forces \(G(2p)\ne c\), a contradiction.

## Why a fixed symbolic core cannot prove Conjecture 1.2

Take any finite family of nonzero polynomials in \(a,b\) and any list of triples satisfying \(a(X+Y)=bZ\) as polynomial identities. Evaluate at a point where \(a<0<b\) and none of the finitely many polynomials vanishes. Such points exist because the product of the polynomials cannot vanish on an open rectangle. Color each vertex by the sign of its value there. Whenever \(X,Y\) have the same sign, the identity makes \(Z\) have the opposite sign. The **abstract hypergraph itself is two-colorable**. This argument concerns the abstract list of edges, so specializing outside the original parameter domain is legitimate. Extra equations present only at concrete parameter values can still produce finite obstructions.

For the slice \(b=a+1\), choose \(-1<a<0\), avoiding all roots. Lean also proves the stronger formal-series version on affine slices. Substitute \(a=-T\), \(b=d-mT\) with \(d>0\), and color each nonzero series by its first nonzero coefficient. The constant coefficient of the output is zero. Coefficient comparison gives \(dZ_{i+1}=mZ_i-X_i-Y_i\). When the first nonzero coefficients of the inputs have the same sign, the output's first nonzero coefficient has the opposite sign. The theorem `affine_identity_graph_two_colorable` verifies that argument for arbitrary integer coefficient sequences.

**A size bound for any concrete forcing graph.** The following determinant argument is a mathematical deduction in this report. Its matrix step has not been formalized in Lean. If a non-two-colorable graph on \(k\) vertices is realized by positive numbers at coprime \((a,b)\), then \(\max(a,b)\le3^k\). In particular, even allowing arbitrary parameter-dependent vertex formulas, finitely many bounded-size graphs cannot cover all the requested parameters.

For each ordered edge \((i,j,h)\), make the row \(e_i+e_j-te_h\) of a matrix \(M(t)\), where \(t=b/a\). Outside the finite set of zeros of nonzero minors, the rank of the matrix and of every column deletion is constant. At a realized ratio, the positive kernel vector expresses every column as a combination of the others. If this ratio were outside the exceptional set, every column deletion would preserve rank also at a generic negative rational \(t\). Its rational kernel would then contain a vector nonzero in each coordinate simultaneously, since finitely many proper coordinate subspaces cannot cover a rational vector space. Coloring by the signs of that vector gives a two-coloring, contrary to the assumption. Thus a nonzero minor vanishes at \(b/a\). For a minor of order \(r\), the sum of the absolute coefficients of its determinant is at most \(3^r\), by the determinant expansion and a coefficient sum of at most three per row. Strip off any powers of \(t\). The rational root theorem bounds both \(a\) and \(b\) by \(3^r\le3^k\).

## Computations

CaDiCaL found the following deletion-minimal sets of vertices. Each remains UNSAT; deleting any one vertex admits a coloring. This test does not establish the least possible cardinality.

| Equation | Parameters in order | Core sizes in order |
|---|---|---|
| \(ax+by=bz\) | (4,3), (5,3), (7,3), (7,4), (7,5), (8,3), (8,5), (11,3) | 39, 49, 63, 75, 69, 84, 76, 119 |
| \(a(x+y)=bz\) | (3,4), (3,5), (5,6), (5,7), (5,8), (5,9) | 37, 33, 83, 95, 92, 100 |

Budgeted shrinking also returned UNSAT sets for the first equation at (11,4), (11,5) with 196 and 157 vertices, and for the second at (7,8), (7,9), (7,10), (7,11) with 235, 416, 193, and 292 vertices. Some individual deletion checks exhausted their budget. [All retained first-equation minimal cores](experiments/abb_cores.jsonl) · [Second-equation minimal cores](experiments/aab_full_cores.jsonl) · [Budgeted first-equation cores](experiments/abb_bounded_cores.jsonl) · [Budgeted second-equation cores](experiments/aab_bounded_cores.jsonl)

**Conjecture 1.1 boundary checks.** At (31,3), (31,19), (34,21), (49,31), (55,34), and (83,52), an induced subgraph was already UNSAT at the predicted endpoint. An independent Glucose run rebuilt its triples directly from the original equation and confirmed all six. The inequality in the conjecture has slack one at (49,31) and four at (83,52). At (83,3) one restricted graph was SAT, leaving the full endpoint undecided by that experiment. Ichikawa's later preprint reports checked first-equation computations through coefficient 60 and additional solver results through 81, using the opposite naming convention for the two coefficients. [Independent equation and solver replay](experiments/independent_recheck.jsonl) · [Ichikawa's November 2026 preprint, Sections 7–9](https://zenodo.org/records/23935587/files/Ichikawa_Rado_numbers_with_a_less_than_b.pdf)

**Conjecture 1.2 boundary checks.** Full-domain lazy SAT at (17,18), (17,19), (17,33) exhausted the initial twelve refinement rounds. The sparse graphs made of small multiples of powers of \(a\) were colorable, as were the tested graphs consisting of multiples of \(a^2,ab,b^2\). Adding the necessary three-color progression conditions to a search on multiples of \(a\) or \(b\) exhausted the per-call conflict budget for all three pairs. The follow-up full-domain runs fixed the colors of a pair forced to differ and included the progression conditions. The runs at (15,26), (17,18), (17,19), (17,33) all reached the 30,000-conflict per-call limit. A coloring on a restricted vertex set cannot be promoted to a counterexample on the interval. No full-interval counterexample was found. [Full-domain runs](experiments/aab_endpoint.jsonl) · [Full-domain follow-ups](experiments/aab_full_anchor.jsonl) · [Progression-constrained runs](experiments/aab_progression_endpoint.jsonl) · [Residue-band runs](experiments/aab_bands.jsonl)

**Top progressions below the endpoint.** For all six pairs with \(a=3,5\), a separate SAT check asked whether an avoiding coloring of \([1,N-1]\) could use all three colors on the top progressions with their common endpoint removed. All six queries were UNSAT. The general validity of that stronger structural observation remains unproved. At \(N\), the progression theorem requires a third color. An argument forcing a monochromatic solution when \(N\) introduces that color would still be necessary. [Extremal progression search](experiments/top_progressions_below.jsonl)

**Colorings below the endpoint.** Full SAT models were saved at (3,4), (3,5), (5,6), (5,7), (7,8), (9,10). All six models and the explicit lower-bound colorings passed an independent bitset reflection check of every possible sum. In the model for (9,10), all 720 multiples of 9 outside the multiples of 81 had the same color. At (7,8), 334 of 336 members of that layer had the same color. Thus the layer is a construction, and the solver can produce other avoiding colorings. [Models](experiments/aab_colorings.jsonl) · [Comparison and validation](experiments/aab_comparison.jsonl)

**Polynomial grids.** The first-equation search on \(b=3\) up to digit radius 12 found a coloring even on a 16,426-vertex identity graph. On \(a=2b+1\), cubics with common denominator 4 and digit radius 10 gave a colorable 10,144-vertex graph. For the second equation on \(b=a+1\), all tested polynomial identity graphs were SAT, including a 39,616-vertex graph in the variable \((a-1)/2\). The sign argument explains the second-equation outcomes for every digit radius. [First-equation fixed-denominator grid](experiments/abb_all_grid.jsonl) · [First-equation affine grid](experiments/abb_affine_grid.jsonl) · [Second-equation odd-parameter grid](experiments/aab_odd_grid.jsonl)

## Lean files and replay

- [Canonical definitions](lean/RadoNumbers/Defs.lean) and [conjectures](lean/RadoNumbers/Conjectures.lean) retain their original statements.
- [Conjecture 1.1 lower bound](lean/RadoNumbers/Conj11Lower.lean) and [Conjecture 1.2 lower bound](lean/RadoNumbers/Conj12Lower.lean) contain the full parameter proofs.
- [Upper-bound reduction](lean/RadoNumbers/Conj12UpperReduction.lean) and [symbolic obstruction](lean/RadoNumbers/SymbolicObstruction.lean) formalize the progression and affine-series results.
- [Finite cases](lean/RadoNumbers/FiniteCases.lean) proves exact values 109 and 186 for Conjecture 1.1 at (4,3) and (5,3). For Conjecture 1.2 it proves 108 and 135 at (3,4), (3,5), and 750, 875, 1000, 1125 at (5,6), (5,7), (5,8), (5,9).
- [The boundary case](lean/RadoNumbers/BoundaryCase.lean) proves `IsRadoNumber3 83 52 52 587392`. Its trimmed certificate retains 984 integers, 7,608 equation triples and 23,933 learned clauses. Both the equation checks and the full refutation build in Lean.
- [Certificate replay](lean/RadoNumbers/FiniteCertificate.lean) checks every input triple's equation and range, then reconstructs the SAT solver's unit-propagation deductions as Lean implications. The Lean kernel checks the resulting proof terms. Removing the final propagation hints from the (3,4) certificate caused replay to reject it. The [certificate generator](experiments/finite_certificates.py) trims the CaDiCaL traces, and the [certificate data](lean/RadoNumbers/Certificates) travel with the Lean project.
- [Solution](lean/RadoNumbers/Solution.lean) exports the results through [the library entry point](lean/RadoNumbers.lean). [Verify](lean/RadoNumbers/Verify.lean) audits each public theorem. The exported theorems `conjecture_1_1_through_five` and `conjecture_1_2_through_five` package every admissible pair with first coefficient at most five.

The Round 2 searches use Python, python-sat and the CaDiCaL executable included with Lean. Before rerunning the lazy graph searches, build their integer gap lookup with `clang++ -std=c++17 -O3 -shared -fPIC experiments/abb_lazy_edges.cpp -o experiments/abb_lazy_edges.dylib` from the problem directory. Solver search, cache files and the lookup library are unnecessary for replaying the saved Lean certificates.

Run from the `lean` directory with Lean 4.34.0.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean RadoNumbers/Verify.lean
```

The Round 3 library build and the separate axiom audit both exited with code 0. The library build reported zero warnings or errors. The audit covers all 83 public theorems, including the 40 from Rounds 1 and 2. Its only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Round 3 build](experiments/round3_build.log) · [Complete axiom audit](experiments/round3_axioms.log) · [Individual kernel replays](experiments/round3_module_builds.log) · [Historical Round 2 build](experiments/round2_build.log)

```text
'RadoNumbers.hasMonoSol3_mono' does not depend on any axioms
'RadoNumbers.radoUpperBound3_mono' does not depend on any axioms
'RadoNumbers.isRadoNumber3_unique' depends on axioms: [propext, Quot.sound]
'RadoNumbers.conjecture_1_1_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_2_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_5_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_5_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_aab_5_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.affine_identity_graph_two_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.solution_of_two_colors_on_progressions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.endpoint_of_two_colors_on_progressions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_83_52' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_1_through_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_2_through_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_b_two_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.upper_of_forces' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.three_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.three_two_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.four_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.four_three_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_homogeneous_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.five_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.five_two_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.five_three_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.five_four_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_b_five_small_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_1_b_through_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Certificate.upper_of_array_certificate' depends on axioms: [propext, Quot.sound]
'RadoNumbers.exact_abb_49_31' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.PolynomialObstruction.integer_cubic_graph_three_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.PolynomialObstruction.cofinal_integer_cubic_graph_three_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.PolynomialObstruction.eventually_cubic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.PolynomialObstruction.graph_three_colorable_of_divisibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.ProductObstruction.cofinal_product_cubic_graph_three_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.ProductObstruction.product_cubic_graph_three_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.ProductObstruction.uniform_nonunit_offset_graph_three_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RadoNumbers.Symbolic.eight_five_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.eight_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.eight_seven_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.eight_three_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_five_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_four_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_six_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_three_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.seven_two_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.six_five_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.six_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_endpoint_witness_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_forcing_graph_contains_endpoint_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_scaled_five_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_solution_of_two_colors_on_five_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_unit_offset_cubic_residues_three_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_upper_of_homogenized_forces' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_1_b_through_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_eight_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_five_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_four_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_seven_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.nine_two_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.ten_nine_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.ten_one_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.ten_seven_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.Symbolic.ten_three_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_cofinal_cubic_residues_three_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_forcing_graph_contains_inverse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.abb_scaled_ten_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.conjecture_1_1_b_through_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RadoNumbers.exact_abb_b_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
```
