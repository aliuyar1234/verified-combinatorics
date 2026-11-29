# Tuza’s inequality on split graphs

## Round 3

**Kernel-verified theorem.** Every finite split graph with a specified clique part of size at most eight satisfies $\tau(G)\le 2\nu(G)$. The Lean 4.34.0 exports `tuza_split_k4` through `tuza_split_k8` use the frozen graph and target definitions. At every clique order $k$, `tuza_split_konig_kernel` preserves both optima exactly with at most $\binom{k}{2}$ outside vertices. At order eight the reduced graph has at most 36 vertices in total. [Theorems](lean/TuzaSplit/Solution.lean) · [Audit declarations](lean/TuzaSplit/Verify.lean)

**Verification.** The default 294-job build, direct verification file and `leanchecker TuzaSplit.Solution` all exited zero. All 57 dependency reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. Both frozen files are byte-identical to `3d804e5`. The forbidden-token scan returned only the original frozen comment. The 266 generated modules reproduced byte-for-byte. Lean rejected a repeated packing triangle, a missing cover reply, a missing cut reply and a noninjective vertex map. The independent witness reader accepted the extracted elimination streams for all orders zero through eight.

### Finite witnesses for a split graph of arbitrary size

Fix the size $k$ of the specified clique and a packing upper bound $v$. All clique edges form a cover, so only $2v<\binom{k}{2}$ needs a certificate. A pattern names the clique vertices and a few distinct outside vertices. It records only adjacencies that have been witnessed. A realization may have more adjacencies and any number of additional outside vertices.

Every proof node applies one of three rules.

* **Packing.** Exhibit $v+1$ triangles on the named vertices. Check all three edges of each triangle and disjointness of their edge lists. Such a pattern cannot occur in a graph with packing number at most $v$.
* **Cover.** Propose at most $2v$ edges. Keep those present in the realized graph. If the cover misses a triangle, specify its clique base and its third vertex. The proof checks every possibility, including an outside vertex distinct from every named vertex. The missed triangle certifies both spokes at that center. An explicitly checked vertex map embeds a previously proved pattern in this extension.
* **Balanced cut.** Choose a cut of the clique satisfying the arithmetic hypothesis of the star-cut theorem. If every outside vertex has at most one neighbor on some side, that theorem completes the proof. Otherwise one vertex has two neighbors on each side. Check every pair from each side and every possible identity of the center, including a fresh vertex. The four witnessed spokes give a previously proved pattern.

At the root the clique vertices are enumerated from the original Boolean split witness. Every packing is sorted back into the original vertex order. Repeated neighborhoods and hidden outside vertices require no bound on multiplicity. The cut rule is used at orders seven and eight. The generated modules use explicit proof references and kernel reduction. Python and igraph choose candidate witnesses and renamings during generation. The Lean build reads only the saved Lean sources. [Graph interpretation](lean/TuzaSplit/Pattern.lean) · [Cut rule](lean/TuzaSplit/CutPattern.lean) · [Packed-edge check](lean/TuzaSplit/FastPattern.lean) · [Generator](search/patterns.py)

| Exact clique order | Packing nodes | Cover nodes | Cut nodes | Checked replies |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 5 | 5 | 0 | 17 |
| 5 | 17 | 16 | 0 | 88 |
| 6 | 129 | 96 | 0 | 606 |
| 7 | 248 | 68 | 29 | 2,269 |
| 8 | 3,703 | 952 | 80 | 25,072 |

At order eight the 4,735 nodes span the fourteen packing bounds $v=0,\ldots,13$. The largest single case, $v=13$, takes 4,070 nodes. During the shared-machine build, one compiler process reached about 8.6 GiB resident memory on a shard containing a 252-reply node. The final at-most-order statements combine the exact-order roots with the degree-three theorem for smaller cliques.

Huang et al., Theorem 1, assume at most three distinct triangle-active neighborhoods when the specified clique has eight vertices. Here all $2^8-8-1=247$ triangle-active neighborhoods may occur together with arbitrary multiplicities. This is a comparison of theorem hypotheses. Publication priority is unestablished. [Huang et al., §5.7](https://arxiv.org/html/2610.24944v1)

### Exact reduction for every clique size

The bipartite graph joins each outside center to its possible clique bases. Split a maximum matching according to an equal-size vertex cover. Keep the center side of the cover with its original neighborhood. For every covered base keep its distinct matched representative and retain just the two spokes to the endpoints of that base. The total number of retained outside vertices equals the matching size and is at most $\binom{k}{2}$.

The same edge projection proves both exactness statements. A representative spoke projects to its assigned base. Every original triangle has a triangle in the smaller graph all of whose edges project to edges of the original triangle. Thus an original packing gives a packing of the same size in the smaller graph, and a cover of the smaller graph gives an original cover of at most that size. Subgraph inclusion gives the other directions. The construction physically renumbers the retained vertices, including when the graph is empty. [Kernel.lean](lean/TuzaSplit/Kernel.lean)

### Reachability in the earlier elimination game

Starting at each Round 2 root, the C++ extractor prefers saturation, reuse of a visited child, then a small child degree cap. For a group of neighborhoods with the same induced edge set it uses the largest degree in the group. Leaf witnesses give disjoint triangles; internal witnesses include a clique packing and cover and each matching, both spoke covers, a cut-preserving permutation index and child identifier. The following are reachable counts for this deterministic choice of moves. Optimality of the strategy size was not tested. [Extractor](search/strategy.cpp) · [Witness reader](search/check_strategy.py)

| Order | Reachable internal states | Distinct saturated children | Labeled neighborhoods | Groups with equal induced edges | Distinct move records |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 5,358 | 3,289 | 228,660 | 207,688 | 194,778 |
| 8 | 33,601 | 30,067 | 2,482,560 | 2,296,224 | 2,143,129 |

Grouping equal induced edge sets saves 7.5% of reachable order-eight neighborhood checks. The smaller pattern proof above uses a different strategy and does not import this elimination table.

### Degree four and crossing bases

For a fixed balanced cut, let $p$ be the largest number of outside triangles on crossing bases that can be packed and $c$ the fewest edges meeting those triangles. The proposed equality $c=p$ fails. The smallest total vertex count for a failure is **10**. Exact Python enumeration checked 29,670 multisets through nine vertices. It enumerates every crossing-active neighborhood of degree at most four and every multiplicity at the given order. Centers with no crossing base can be discarded. A cut side of size at most one gives a bipartite center-versus-base matching problem. A single center gives ordinary bipartite matching on its neighbors. [Exact search](search/degree_four.py)

Take clique cut $01\mid234$. Use five centers with neighborhoods $02,013,123,0124,034$, in that order. Write the six crossing bases as $a=02,b=03,c=04,d=12,e=13,f=14$. Indices below start at zero. A packing of five uses bases $a,b,e,f,c$ at centers 0 through 4. All six bases give a cover.

For the opposite bounds, set aside the two triangles on base $a$. The other nine, in cyclic order, are $1b,1e,2e,2d,3d,3f,3c,4c,4b$. Two share a graph edge exactly when consecutive in this cycle. At most four can be packed, plus at most one on $a$. At least five edges are needed to hit the nine, and none of the edges of triangle $0a$ hits any of them. This proves $p=5$ and $c=6$. The other nine balanced cuts all have $p=c$. At this order the EGP lower bound $2\nu\ge q+p=9$ rounds up to 10, so it still pays for the cover of size $q+c=10$.

Including both parity and the option of buying the entire clique gives a second minimality question. The generic lower bound on twice the packing number is $2\lceil(q+p)/2\rceil$ and the proposed cover costs $\min(\binom{k}{2},q+c)$. The first strict deficit occurs on **11 vertices**. All 309,026 active-center multisets through ten vertices passed. For the clique cut $012\mid345$ take neighborhoods $03,123,134,0234,0145$. Here $p=6$, $c=7$, and $q=6$, so the construction compares 13 with 12. The full graph is covered by the order-six theorem.

The gap can grow with the clique size. Take two copies of this outside-neighborhood pattern on disjoint blocks of clique vertices, reversing the cut sides in the second block. Join all ten clique vertices as usual. The cut is balanced, and no outside center touches both blocks. The crossing-triangle packing and covering numbers add to 10 and 12 respectively. Here $q=20$, so the cover costs 32 and the generic EGP arithmetic guarantees only 30. Repeating the two blocks gives an arbitrarily large additive fixed-cut gap. Choosing another cut or obtaining a stronger residual packing could still prove the full degree-four inequality.

The local check makes the matching assumption precise. Across all 64 labeled subgraphs $J$ of $K_4$, every one of the 103 maximum matchings $M$ satisfies $b(J-M)\le |M|$. Of the 145 maximal matchings, 42 violate this bound. Even when the local choices work individually, several centers can compete for the same crossing base.

### Compiled order-nine search

The C++20 solver uses 64-bit residual masks, all 2,880 permutations within a $4+5$ cut, degree-ordered neighborhoods, matching witnesses and dominance pruning. A maximum-cut bound avoids most exact terminal-cover searches. Recomputing order eight produced 42,080 table entries. The independent verifier accepted all 3,272,946 labeled transitions in that table. At order nine the 240-second wall-clock limit expired after 2,852,583 recursive calls and 22,601 winning-state completions. The root remained undecided. This run establishes neither the order-nine bound nor a counterexample. [Solver](search/solve_game.cpp)

### Round 3 reproduction

From the repository root, the first commands build and check the Lean proofs. Certificate regeneration is optional. The Python environment from Round 2 contains igraph 1.0.0.

```sh
export PATH="$HOME/.elan/bin:$PATH"
git diff --exit-code 3d804e5 -- lean/TuzaSplit/Defs.lean lean/TuzaSplit/Targets.lean
(cd lean && lake build && lake env lean TuzaSplit/Verify.lean && lake env leanchecker TuzaSplit.Solution)
test "$(rg -lw 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' lean/TuzaSplit lean/TuzaSplit.lean)" = lean/TuzaSplit/Targets.lean

mkdir -p lean/.lake/round3-replay
for k in 4 5 6 7 8; do
  v=0
  while [ "$((2*v))" -lt "$((k*(k-1)/2))" ]; do
    lean/.lake/search-venv/bin/python search/patterns.py "$k" "$v" lean/.lake/round3-replay || exit 1
    v=$((v+1))
  done
done
diff -rq lean/TuzaSplit/Cert lean/.lake/round3-replay

python3 search/degree_four.py 10 crossing
python3 search/degree_four.py 11 egp
c++ -std=c++20 -O3 search/solve_game.cpp -o lean/.lake/solve-game
# Exit 3 denotes an inconclusive resource-limited run.
lean/.lake/solve-game 9 240

c++ -std=c++20 -O3 search/strategy.cpp -o lean/.lake/strategy
for k in 7 8; do
  lean/.lake/strategy "$k" "search/certificates/order-$k.txt" > "lean/.lake/strategy-$k.txt" || exit 1
  python3 search/check_strategy.py "$k" "lean/.lake/strategy-$k.txt" || exit 1
done
```

## Round 2 results at commit 3462903

**Computer-assisted theorem.** Every finite split graph with a specified clique part of order at most eight satisfies $\tau(G)\le 2\nu(G)$. The certificate includes arbitrary outside degrees, arbitrary mixtures of the 247 triangle-active neighborhoods at order eight, and arbitrary multiplicities. The proof consists of the induction below and a finite table checked by two separate implementations. At order eight the independent C++ checker verified 3,334,278 neighborhood transitions. The frozen Lean targets for seven and eight still lack an end-to-end Lean proof. The unrestricted split-graph conjecture remains open here. Publication priority has not been established.

**Lean theorem.** For every finite split graph whose independent vertices have degree at most three, the same inequality holds for every clique order. The proof uses an edge-and-triangle decomposition and bipartite matching. A stronger cut criterion allows high-degree centers whenever each has at most one neighbor on one side of a suitable balanced cut. The side with at most one neighbor can differ between centers. [DegreeThree.lean](lean/TuzaSplit/DegreeThree.lean)

### Why a finite table covers arbitrarily many outside vertices

Write $m=\binom{k}{2}$. Fix a balanced cut of the clique, let $B$ be its crossing edges, and put $q=m-|B|$. Visit the independent vertices in nonincreasing order of their original degree. Initially the residual clique graph $H$ contains all $m$ edges. Processed centers have supplied $r=m-|E(H)|$ edge-disjoint triangles, one per removed base. They can always be combined with a packing of $\nu(H)$ residual triangles.

Maintain two partial covers. The first contains every removed base and enough spokes to hit every processed outside triangle. Write its charged size as $2r+z$. The second initially contains all $q$ internal edges. It also contains every removed crossing base and enough spokes to hit every processed outside triangle. Write its charged size as $f$. A charged size can exceed the size of the union. Initially $(z,f)=(0,q)$.

For the next neighborhood $S$ put $J=E(H[S])$. If $J$ is empty then both partial covers already hit all triangles at this center. Otherwise choose a nonempty matching $M\subseteq J$, put $s=|M|$, and use these bases to pack $s$ triangles at this center. For any edge set $F$, let $b(F)$ denote its minimum **vertex** cover size.

* For the first cover, buy the $s$ bases and spokes to a vertex cover of $J\setminus M$. All earlier removed bases have already been bought. The new debt is $z'=z+b(J\setminus M)-s$.
* For the second cover, buy $M\cap B$ and spokes to a vertex cover of $(J\setminus M)\cap B$. Every internal base was bought initially. The new charged size is $f'=f+|M\cap B|+b((J\setminus M)\cap B)$.
* The residual graph becomes $H'=H-M$. The next degree bound becomes $|S|$. Earlier and later packed triangles use different centers and different bases. At a single center they use different spokes because $M$ is a matching.

A table entry $(H,d,z,f)$ guarantees the construction whenever future neighborhoods have size at most $d$ and both expenditures are at most the indicated values. Two checks suffice.

1. If $2(r+\nu(H))\ge m$, deleting the entire clique edge set wins immediately, whatever vertices remain. Otherwise, when no further center has a surviving base, a residual triangle cover completes the first cover. The second cover already hits every clique triangle. The terminal check is therefore $\min(2r+z+\tau(H),f)\le2(r+\nu(H))$.
2. For **every** subset $S$ of size at most $d$ with $J\ne\varnothing$, there must be a matching giving either an immediate win or a table entry for the successor. A successor entry may allow larger expenditures or a larger degree bound. Permutations within each cut side preserve all these conditions.

Induction on the residual edge count proves each accepted entry. A nonempty matching strictly decreases this count. Empty-base centers can be skipped even if there are arbitrarily many of them. Every initial state is accepted. This induction is the connection between the finite records and the infinite family. It uses neither a sampling assumption nor a type-multiplicity limit.

| Clique order | Winning table entries | Neighborhood transitions independently checked |
| ---: | ---: | ---: |
| 0, 1 | 0 | 0 |
| 2 | 1 | 1 |
| 3 | 4 | 11 |
| 4 | 9 | 61 |
| 5 | 55 | 718 |
| 6 | 646 | 15,347 |
| 7 | 6,554 | 302,785 |
| 8 | 41,495 | 3,334,278 |

The Python generator uses colored graph isomorphism to find a strategy. The C++ verifier reads the saved integers, enumerates cut-preserving permutations directly, generates matchings by matching or skipping the least available vertex, and checks every eligible labeled neighborhood in every row. For the residual packing calculation it branches on whether a selected edge belongs to a packed triangle and, if so, which triangle. For the residual triangle cover it branches on the three edges of a triangle that must be hit. Local vertex covers are evaluated over all vertex subsets. Removing the initial order-eight state made the verifier reject the table. A separately corrupted interior state failed the terminal-cover check. An order-nine search exceeded a 2,000,000 KiB process-memory budget. A second attempt with symmetry reduction inside the packing and covering subproblems reached a 240-second limit without an answer. [Generator](search/elimination.py) · [Independent verifier](search/check_game.cpp) · [Winning tables](search/certificates)

### Formal results and reductions

* The EGP theorem returns actual lists of triangles and singleton edges. Their concatenated edge list is a permutation of the input. The total piece count is at most $\lfloor k^2/4\rfloor$. The proof works on any simple edge list on a specified vertex set. [EGP.lean](lean/TuzaSplit/EGP.lean)
* The bipartite matching theorem constructs a matching and a vertex cover whose size is at most the matching size. Its proof splits at an edge doubly covered by a minimum cover if possible. Otherwise deleting both endpoints of any edge drops the minimum cover size by at most one. [Konig.lean](lean/TuzaSplit/Konig.lean)
* For **any** family of compatible base matchings of total size $r$, Lean proves $\binom{k}{2}+r\le\lfloor k^2/4\rfloor+2\nu$. Clique and outside vertices can have interleaved labels. Lean also proves the global clique-edge cover bound and the degree-three and cut theorems. [DegreeThree.lean](lean/TuzaSplit/DegreeThree.lean)
* If a neighborhood $S$ already has at least $\binom{|S|}{2}$ other identical centers, isolating one more center preserves cover bounds. Lean formalizes the cover lift. If a cover misses a base in $S$, every retained twin pays a distinct spoke. Buying all bases of $S$ can replace those spokes. The packing argument on paper uses the fact that a packing using the extra center leaves at least one retained twin unused. Moving all its triangles to that twin preserves edge-disjointness. [Twins.lean](lean/TuzaSplit/Twins.lean)

* Lean checks the packing extension and both local cover extensions for the elimination game. It also checks propagation of the two charged cover budgets, the saturation and terminal rules, and conversion of a winning root in the frozen graph model to a Tuza cover. The remaining formalization would have to interpret the finite masks and cut-preserving permutations on an arbitrary labeled input and certify the table entries inside Lean. The C++ checker supplies the finite verification in the computer-assisted proof above. [Elimination.lean](lean/TuzaSplit/Elimination.lean)

**A bound on all centers together.** Construct the bipartite incidence graph between centers and bases as in the degree-three proof. Take a maximum matching of size $r$ and an equal-size vertex cover with center part $P$ and base part $D$. Each matching edge meets the cover exactly once and every cover vertex is matched. Thus each $e\in D$ has a distinct matched representative center $y_e\notin P$. Every base at a center outside $P$ belongs to $D$.

Retain the centers of $P$, and one center $y_e$ for each $e\in D$. There are $r\le m$ centers in total. One may also narrow each $y_e$ to the two endpoints of $e$. Both exact optima are preserved. For packing, reroute every triangle originally centered outside $P$ to the representative of its base. Those bases are distinct, the new centers are distinct, and none is in $P$. For covering, take any cover of the narrowed graph. For each unbought $e\in D$, its representative must pay a spoke. These spokes are distinct. Replace all representative spokes by the missing bases of $D$, covering every triangle originally centered outside $P$. The reverse inequalities follow from subgraph inclusion. Keeping the original neighborhoods at the representatives gives an intermediate induced subgraph with the same optima. In particular an eight-clique instance reduces to **at most 36 vertices altogether**. This stronger total bound is a paper proof with 1,435 exact small oracle comparisons, including 535 reductions that strictly decreased the number of centers. [Implementation](search/kernel.py)

### Construction experiments

Every entry below represents an explicit packing and cover checked edge by edge. The second sample consists of 60 seeded instances per clique order 8–16. Each outside degree lies between 4 and $k-1$. Two thirds of the trials favor a common neighborhood pool to increase competition for bases. In 238 of these 540 graphs the original one-triangle-per-center construction missed the factor two.

| Construction | Original 1,991 rows passing | New 540 rows passing |
| --- | ---: | ---: |
| Original matching plus decomposition | 1,977 | 302 |
| Greedy multi-triangle matching per center, then EGP | 1,991 | 540 |
| Per-type multiplicity cap, original construction, then lift | 1,977 | 302 |
| Multi-triangle packing restricted to crossing bases, best of five cuts, then EGP | 1,991 | 540 |

The two multi-triangle methods use the cheaper of the original cover and all clique edges. The crossing experiment uses five cuts and greedy matchings. It makes no optimality claim for the cut, packing, or a fractional relaxation. The exhaustive table uses a different covering strategy and explores every matching as needed. None of the samples yielded a counterexample. An unrestricted universal-center deletion rule based on additive packing gains would be invalid. For instance $K_4$ has packing number one and adjoining a universal vertex gives $K_5$ with packing number two, an increase of one despite the available two-edge matching.

The following are **all** missed rows from the original run. Each pair gives packing size and cover size in that order. Three rows are the same degree-four projective-plane neighborhood family on larger clique parts. The original cover already sufficed after upgrading the packing on every missed row.

| Original row | Clique | Original pair | Multi-triangle pair |
| ---: | ---: | ---: | ---: |
| 177 | 5 | 3, 7 | 5, 7 |
| 219 | 5 | 3, 8 | 5, 8 |
| 323 | 6 | 5, 11 | 8, 11 |
| 533 | 7 | 7, 15 | 10, 15 |
| 632 | 8 | 9, 19 | 13, 19 |
| 668 | 8 | 8, 17 | 11, 17 |
| 712 | 8 | 8, 17 | 11, 17 |
| 1123 | 11 | 20, 41 | 28, 41 |
| 1302 | 12 | 22, 45 | 28, 45 |
| 1379 | 13 | 25, 52 | 31, 52 |
| 1533 | 14 | 28, 58 | 34, 58 |
| 1687 | 15 | 31, 63 | 38, 63 |
| 1774 | 15 | 33, 67 | 40, 67 |
| 1783 | 15 | 31, 63 | 37, 63 |

### Round 2 verification

The default Lean build, direct verification file, and independent kernel checker all exited zero. All 42 dependency reports use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The baseline definition and target files are byte-identical to commit `3d804e5`. The forbidden-declaration scan found only the original frozen comment. The order-eight table passed with and without dominance pruning in the Python search and in the separate C++ verifier.

### Round 2 reproduction

From the repository root, the saved certificates require only a C++20 compiler. The Python generator and the independent C++ verifier use different methods to identify equivalent residual graphs. Only the generator requires igraph. Zeng’s two-type theorem and Huang et al.’s three-type theorem are the comparison results for a specified eight-vertex clique part. [Zeng, Theorem 1](https://www.preprints.org/manuscript/202608.1304) · [Huang et al., Theorem 1 and Appendix A.13](https://arxiv.org/html/2610.24944v1)

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build && lake env lean TuzaSplit/Verify.lean && lake env leanchecker TuzaSplit.Solution)
git diff --exit-code 3d804e5 -- lean/TuzaSplit/Defs.lean lean/TuzaSplit/Targets.lean
c++ -O3 -Wall -Wextra -std=c++20 search/check_game.cpp -o lean/.lake/check-game
for k in 0 1 2 3 4 5 6 7 8; do
  lean/.lake/check-game "$k" "search/certificates/order-$k.txt" || exit 1
done

uv venv --allow-existing --python 3.13.13 lean/.lake/search-venv
uv pip install --python lean/.lake/search-venv/bin/python ortools==9.15.6755 numpy==2.5.5 igraph==1.0.0
mkdir -p lean/.lake/game-replay
lean/.lake/search-venv/bin/python search/elimination.py 0 1 2 3 4 5 6 7 8 --output lean/.lake/game-replay
diff -r search/certificates lean/.lake/game-replay
lean/.lake/search-venv/bin/python search/round2.py > lean/.lake/round2.jsonl
lean/.lake/search-venv/bin/python search/kernel.py
```

## Round 1 archive at commit 84e4919

The unrestricted split-graph conjecture remains unresolved in this repository. The search found no counterexample. Neither the unrestricted seven- nor eight-clique-part target has a Lean proof here.

* **Lean theorem.** If a graph contains a specified clique of at most 16 vertices and every vertex outside it has degree at most two, then its minimum triangle cover has size at most twice its maximum packing. The number of outside vertices and the multiplicities of their neighborhoods are arbitrary.
* **Mathematical theorem.** The inequality holds for split graphs of *every* clique size when all independent vertices have degree at most three. A matching and an edge decomposition give explicit witnesses. The proof below is on paper, with a Python implementation and witness checker. Round 2 subsequently formalized the unrestricted-order degree-three statement. Publication priority for these restricted statements has not been established.
* **Lean counterexample to a proof strategy.** With an eight-vertex clique, the best proposed bipartition cover can cost 28 when the true cover and packing numbers are both 13. Thus even optimizing the bipartition can exceed twice the packing number.
* **Search.** All 1,991 sampled rows satisfied the inequality by upper and lower bounds. Both optimization intervals closed on 963 rows. The sample included 1,719 distinct labeled neighborhood multisets. Repeated instances and isomorphic relabelings can occur.

## What Lean proves

All statements use the graph, triangle, cover and packing definitions at baseline `3d804e5`. The proof uses the standard library. The public statements are audited in [Verify.lean](lean/TuzaSplit/Verify.lean).

| Source | Result |
| --- | --- |
| [Covers.lean](lean/TuzaSplit/Covers.lean) | Deleting clique edges that meet every clique triangle, then selecting a vertex cover of the surviving edges in each outside neighborhood, gives a triangle cover of the stated total size. Taking the internal edges of two parts gives the requested binomial-plus-minima bound. The recurrence `chooseTwo` counts unordered pairs. |
| [Matching.lean](lean/TuzaSplit/Matching.lean) | In clique-first vertex order, distinct base edges and a matching at each center give edge-disjoint cross triangles. A packing on the unused clique edges can be appended. This proves the packing lower bound used by that construction. |
| [Books.lean](lean/TuzaSplit/Books.lean) | If every triangle missed by a core cover has a base edge shared by every triangle conflicting with it, the cover extends to a Tuza cover whenever twice its size is at most three times the packing upper bound plus two. |
| [LowDegree.lean](lean/TuzaSplit/LowDegree.lean) | In a triangle through a vertex of degree at most two, the opposite edge is such a base. |
| [CliqueCore.lean](lean/TuzaSplit/CliqueCore.lean), [Designs.lean](lean/TuzaSplit/Designs.lean), [Solution.lean](lean/TuzaSplit/Solution.lean) | The theorem accepts a Boolean clique witness as in the frozen definition and constructs the increasing enumeration internally. Explicit triangle lists discharge the required clique-packing hypothesis at every order from 0 through 16. Lean checks them by reduction. |
| [Duality.lean](lean/TuzaSplit/Duality.lean), [PathExample.lean](lean/TuzaSplit/PathExample.lean) | Weak duality for the frozen undirected cover definition, a concrete split graph, its exact packing and cover numbers, and the minimum of the cut-cost expression over all 256 clique colorings. |

Here is the counting argument behind the Lean extension theorem. Greedily take a maximal packing of triangles with the base-edge property, of size $b$. Delete their $b$ bases. Every triangle conflicting with this packing contains a deleted base. The remaining triangles are covered by the original core cover of size $c$, because every remaining triangle missed by it would have the base property and could be added. A maximal residual packing of size $h$ also covers the remainder with its $3h$ edges. We have $b+h\leq\nu$ and a cover of size $b+\min(c,3h)$. If this exceeded $2\nu$, then $h\ge b+1$ and $c\ge 2\nu-b+1$. These imply $2c\ge3\nu+3$, contradicting the hypothesis. A balanced clique cut supplies the core cover. The clique designs supply the lower bounds on $\nu$ needed to verify the hypothesis.

## Arbitrary clique size when independent degrees are at most three

Write $k=|K|$, $m=\binom{k}{2}$, $L=\lfloor k^2/4\rfloor$ and $q=m-L$. A balanced cut has exactly $q$ internal clique edges. In particular $\tau(K_k)=q$. The expression $\lfloor k^2/4\rfloor$ in the brief counts the clique edges *retained* by the cut.

1. Form a bipartite graph whose left vertices are the independent vertices $x$ and whose right vertices are the clique edges $uv$. Join $x$ to $uv$ when both endpoints are neighbors of $x$. Take a maximum matching of size $r$. By König's theorem there is a vertex cover consisting of a set $P$ of centers and a set $D$ of bases with $|P|+|D|=r$.
2. For the triangle cover, take the $q$ internal clique edges and all edges in $D$. For each $x\in P$, take the spokes to the smaller side of its neighborhood. This costs at most one spoke per center because its degree is at most three. For $x\notin P$, every base incident to $x$ in the auxiliary graph belongs to $D$. Thus all triangles are hit at cost at most $q+r$.
3. For the packing, the matching supplies $r$ triangles with distinct centers and bases. Delete their bases from the clique, leaving a graph $H$ with $m-r$ edges. The Erdős–Goodman–Pósa decomposition partitions its edges into at most $L$ pieces, each an edge or a triangle. If $h$ pieces are triangles, the number of pieces is $m-r-2h$. Hence $2h\ge q-r$. These triangles extend the packing, so $2\nu(G)\ge 2r+2h\ge q+r\ge\tau(G)$. The edge-and-triangle version of the decomposition theorem is stated after Theorem 1.1 in [Blumenthal et al.](https://opikhurko.warwick.ac.uk/E/BlumenthalLidickyPehovaPfenderPikhurkoVolec21cpc.pdf).

The proof also applies when a balanced cut and the matching cover satisfy $|D_{\rm cross}|+\sum_{x\in P}\min(|N(x)\cap A|,|N(x)\cap B|)\le r$. This permits higher degrees. At degree four a center can have two neighbors on each side and require two spokes. The unit charge per selected center is the step that prevents this proof from settling the unrestricted case.

[construction.py](search/construction.py) implements the decomposition directly. On a graph with $s$ vertices, remove a minimum-degree vertex $v$ of degree $d$. Take $t=\max(0,d-\lfloor s/2\rfloor)$ disjoint edges among its neighbors, each making a triangle with $v$. This greedy choice is possible. The neighbor graph has minimum degree at least $2d-s$. If fewer than $t$ edges have been selected and $t>0$, they occupy at most $2t-2<2d-s$ vertices. An unmatched neighbor exists since $2t\le d$, and it has an unmatched neighbor. After deleting the selected base edges, recurse on the other vertices. The number of new pieces is $d-t\le\lfloor s/2\rfloor$, precisely the increase from $\lfloor(s-1)^2/4\rfloor$ to $\lfloor s^2/4\rfloor$. A separate routine checks edge disjointness, coverage of every original triangle, and graph-edge membership.

## Where the optimized bipartition fails

Take $K_8$ on vertices $0,\ldots,7$. For each consecutive pair $i,i+1$, add 16 vertices with that exact neighborhood. There are 120 vertices in total.

* A constant coloring costs 28. Every nonconstant coloring splits some path edge and costs at least 16 spokes plus at least 12 internal clique edges. Thus the minimum is 28. The uniform random cut has mean cost 70.
* A cover of size 13 consists of all edges internal to $\{0,1,2,3\}$ and $\{4,5,6,7\}$, plus the path edge $34$. This hits every outside triangle at its base.
* Pack seven cross triangles, one on each path edge. Add the six clique triangles $025,037,046,136,157,247$. Their edges are disjoint from the path and from one another. Weak duality gives $\nu=\tau=13$.

This obstruction persists at large orders. For every $k\ge9$, choose a clique vertex as hub. For each of the $k-1$ hub–leaf pairs add $k-1$ degree-two vertices with that neighborhood. If $s$ leaves are opposite the hub, the cut saves $s(k-s)$ clique edges and incurs $s(k-1)$ spokes. Its minimum cost is $m$. At most $k-1$ packed triangles can contain the hub, since they need distinct hub–leaf edges. All others use three leaf–leaf edges. Hence $2\nu\le 2(k-1)+2\binom{k-1}{2}/3 < m$ for $k>8$. This infinite-family argument is on paper. It rules out a large-clique threshold for the optimized-cut hypothesis.

## Search evidence

[hunt.py](search/hunt.py) enumerates every bipartition up to complementation. It builds separate Boolean integer programs for packing and covering, solved by OR-Tools CP-SAT. Packing has one variable per triangle and at most one selected triangle per graph edge. Covering has one variable per edge and requires at least one selected edge per triangle. Integer objective bounds, feasible solutions, greedy packings, the complete-graph packing formula, and explicit cut covers give intervals. A zero deterministic-time budget requests optimization to completion. Positive budgets can leave gaps.

For the two optimization programs, repeated degree-two vertices on the same base can be reduced to one. A packing uses that base at most once. A cover can replace every spoke selected at those centers by their base for no greater cost whenever it uses any such spoke. The cut calculation uses the original multiplicities. The complete-clique packing formula used for search bounds is documented by [Bailey and Burgess](https://www.math.mun.ca/rbailey00/papers/packings.pdf). The Lean clique witnesses through order 16 are independent of the optimizer.

[round1.jsonl](search/round1.jsonl) stores all rows, original neighborhoods, objective intervals and cut scores. The run used pure cliques, repeated path neighborhoods, Fano triples, affine-plane triples, order-three projective-plane blocks, random neighborhoods of sizes 3–5 and mutations scored by an upper bound on $2\nu-\tau$. The adaptive score can favor small families. The counts below measure this sample only. The last two columns use rows with both optima determined.

| Clique size | Rows | Both optima determined | Smallest slack | Largest ratio $\tau/\nu$ |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 152 | 152 | 0 | 2/1 |
| 5 | 152 | 152 | 0 | 4/2 |
| 6 | 152 | 130 | 2 | 6/4 |
| 7 | 153 | 116 | 4 | 10/7 |
| 8 | 153 | 81 | 4 | 12/8 |
| 9 | 154 | 67 | 8 | 16/12 |
| 10 | 153 | 61 | 6 | 20/13 |
| 11 | 153 | 57 | 9 | 25/17 |
| 12 | 153 | 57 | 10 | 30/20 |
| 13 | 154 | 57 | 16 | 36/26 |
| 14 | 154 | 30 | 14 | 42/28 |
| 15 | 154 | 2 | 21 | 49/35 |
| 16 | 154 | 1 | 18 | 56/37 |

The tight examples include $K_4$ and $K_5$. A near-tight nonclique example is $K_5$ plus one independent vertex adjacent to three clique vertices, with $\tau=4$, $\nu=3$, and slack 2. The $K_6$ calibration has slack 2 as well. For $k\ge8$, no exactly optimized row had slack below 4. These observations give no extremal classification.

A second pass raised the deterministic-time budget from 0.03 to 4 on 18 previously sampled nonempty graphs, two per order from 8 through 16. All 18 packing optima closed and nine cover optima closed. At order 16 the sparse example has $\nu=38$ and $\tau=56$, and the six-center example has $\nu=46$ with cover interval $[56,60]$. These refinements are available in [refined.jsonl](search/refined.jsonl). The table reports the original uniform-budget run.

The matching-and-decomposition construction alone gave witnesses satisfying the factor two on 1,977 of the 1,991 rows. Its remaining 14 pairs still passed the packing and covering validity checks. Stronger search bounds established the inequality for those inputs. The independent small oracle in [check.py](search/check.py) compares both optima on 66 cases, including repeated pairs. It also checks 1,129 degree-three certificates, including clique orders 17, 32, and 64.

## Literature scope

Zeng's preprint already contains exact packing and covering reductions for split graphs and a two-type result at clique order eight. Huang et al. subsequently reported three types at order eight. A separate project reports two types at every clique size. Dense split graphs also have a published minimum-degree result. These are different hypotheses from a bound on each outside vertex's degree. The frozen target names and comments are preserved. A specified clique part of order seven can coexist with a clique of order eight if an independent vertex is adjacent to the entire part. [Zeng](https://www.preprints.org/manuscript/202608.1304) · [Huang et al.](https://arxiv.org/abs/2610.24944) · [Two-type project](https://github.com/MathIsEvenEasier/tuza-two-types) · [Chahua and Gutiérrez](https://arxiv.org/abs/2405.11409)

## Verification

The final build, direct verification file, and independent Lean checker each exited 0. The 19 printed theorem dependencies used only subsets of `propext`, `Classical.choice`, and `Quot.sound`. Both frozen source files matched baseline bit for bit. A scan of project Lean source found only the pre-existing comment in the frozen targets file.

## Reproduction

Run from the repository root. The Lean toolchain is pinned at 4.34.0. The Python run used CPython 3.13.13, OR-Tools 9.15.6755, and NumPy 2.5.5. Search output may vary with solver versions.

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build)
(cd lean && lake env lean TuzaSplit/Verify.lean)
(cd lean && lake env leanchecker TuzaSplit.Solution)
git diff --exit-code 3d804e5 -- lean/TuzaSplit/Defs.lean lean/TuzaSplit/Targets.lean
uv venv --allow-existing --python 3.13.13 lean/.lake/search-venv
uv pip install --python lean/.lake/search-venv/bin/python ortools==9.15.6755 numpy==2.5.5
lean/.lake/search-venv/bin/python search/hunt.py --trials 100 --mutations 50 --budget 0.03 --seed 1981 > lean/.lake/reproduction.jsonl
diff -q search/round1.jsonl lean/.lake/reproduction.jsonl
lean/.lake/search-venv/bin/python search/refine.py > lean/.lake/refined-reproduction.jsonl
lean/.lake/search-venv/bin/python search/construction.py < search/round1.jsonl > lean/.lake/witnesses.jsonl
lean/.lake/search-venv/bin/python search/check.py
```

To optimize an individual row to completion, put its JSON object in a file and pass `--instance FILE --budget 0` to `search/hunt.py`. Inputs with a large clique can require substantial solver time.
