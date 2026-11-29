# Non-intersecting Ryser

## Round 3 results

The unrestricted eight-cover bound for five parts and matching number two remains open here. The verified upper bound is nine. For four parts and matching number four, the verified upper bound is thirteen and the target is twelve. The searches produced no counterexample to either target.

### A sharp projection theorem in five parts

In an intersecting five-partite family, **seven rows with distinct labels in each of two specified parts force a three-vertex cover of the entire family**. Six rows do not suffice. `five_projected_seven` works on every pair of distinct parts and allows arbitrarily many rows and labels. The 16-edge family in `ProjectionFive.six_projected_tight` has a six-row projection and cover number exactly four. Lean checks the lower bound by branching on a vertex of the first uncovered edge. The upper bound uses an explicit four-cover.

Here is how the seven-row proof works. After removing the two projected coordinates, every pair of the seven triples agrees somewhere. If all triples use one common vertex, the rows avoiding that vertex need a cover of at least three on the two other trailing parts in any counterexample. König's theorem gives three such rows with distinct labels on both parts. Every one of the seven projected rows must meet at least one of the three via a projected coordinate. Those coordinates can account for only six rows.

In the remaining cases, `FiveSevenStructural.of_seed` reduces a failed three-cover to five projected rows with trailing triples `100, 100, 010, 010, 001`, up to renaming. The two additional projected rows matter. There are six possible shapes after the sixth row and nineteen after the seventh. The certificate checks 51 transitions and 53 forcing nodes, allowing arbitrary fresh labels for new rows. `FiveSevenData.closeAABBC` checks the certificate inside Lean.

In a hypothetical five-part counterexample, the family disjoint from each edge is intersecting and needs four vertices to cover. The sharp theorem gives three consequences.

- Every edge meets at least three of any nine projected rows, and at least `n−6` of any `n` projected rows.
- In any two distinct parts there is a set of at most six vertices covering every row disjoint from a given edge.
- Nine rows projected on the first two parts cannot share one common vertex in each of two further parts. A disjoint pair outside those two vertices forces at most six labels in the last part. The resulting eight vertices would cover the whole family.

### How large a counterexample would have to be

Every counterexample would have **23 to 3,840 distinct edges**. `FiveSize.bounded_iff` proves the exact equivalence between the frozen target and checking only sizes in this interval. The earlier general bound was 488,281 for the size of a sufficient subfamily. The new upper bound covers all distinct edges in any counterexample.

For the lower bound, an intersecting five-partite family on at most eight rows has a three-cover by direct counting. Thus every edge of a counterexample has at least nine disjoint neighbors. If each edge is disjoint from more than two fifths of the family and no disjoint triple exists, `FiveOrder.two_classes_of_degree` partitions the rows into two intersecting classes. Four vertices per class suffice. This rules out up to 22 rows and still applies after removing repeated rows.

For the upper bound, fix some of the coordinates of an edge. As long as at least one coordinate is free, at most four vertices have been fixed. Force a disjoint pair avoiding all fixed vertices. Any extension of the partial edge must meet the pair in a free coordinate. With `j` coordinates left, this gives at most `2j` further choices. Fixing all five coordinates specifies at most one distinct edge, giving the bound `10 × 8 × 6 × 4 × 2 = 3,840`.

### Tight cores and the five-part searches

`CoreOverlap.cover` proves the eight-cover bound for any matching-two family containing two subfamilies each requiring at least four vertices to cover whose vertex supports share at most one vertex. To see the first step, suppose an edge misses a row of each subfamily. Those two missed rows must intersect. Their shared vertex, together with the edge, then covers each subfamily. The edge avoids the shared vertex, so it would need at least three vertices exclusive to each side. A five-part edge has only five vertices. Thus every edge meets all rows on at least one side. Any two edges assigned to the same side have at most two vertices outside that side between them. Together with the one shared vertex, these cannot cover the other subfamily, so the two edges must intersect. Cover each of the two resulting classes with four vertices.

The following searches use SAT or finite enumeration. Their counts are independent of the Lean proofs.

| Search | Scope | Outcome |
|---|---|---|
| Two copies of the displayed 13-row core | Every within-column gluing sharing exactly 1, 2 or 3 vertices, with columns aligned | All 98, 4,409 and 120,896 gluings respectively have covers of size at most eight valid for extensions of arbitrary size |
| Core inside the residual of an external edge | Two explicit non-plane 13-row cores, five private witnesses, nine projected rows, constraints outside four-covers | CaDiCaL returned UNSAT at 24 slots for each core. Padding with duplicate rows covers smaller sizes. The 25- and 26-slot runs reached their conflict caps |
| Six-projection 16-row example inside a residual | External edge, private witnesses, nine projected rows, larger residual allowed | CaDiCaL returned UNSAT at 27 slots. At 28 and 29 slots it reached the 20,000-conflict limit |
| Bare disjoint pair, three forcing rules | 100 nodes | 66 closed leaves, 189 frontier entries |
| Displayed 13-row core and external edge | 100 nodes, additional residual rows allowed | 85 closed leaves, 226 frontier entries |
| Four projected residual rows plus an external edge | All 25 seed shapes, 100 nodes per shape | Seven shapes closed, 1,807 nodes expanded and 4,035 frontier entries |
| Five private rows around a disjoint pair | All 24,484 shapes | A direct residual three-cover excluded 41. Deeper forcing on 24 sampled seeds at 10 nodes per seed left 2,107 frontier entries |
| Nine projected rows sharing a third-part vertex | All 5,132 shapes for their other two coordinates | The sharp projection theorem excluded 1,319. A disjoint-pair query excluded 1,414 more. These tests leave 2,399 shapes |

For the two-core census, a new row uses either a seen label or a fresh label in each part. It must hit some member of every disjoint seed pair. A cover made solely of seed labels that hits all such row patterns covers every extension preserving matching number two. Relative permutations of the second copy's columns are outside this census. For the residual SAT runs, the four-covers used to force private witnesses apply to the entire possible residual. Larger residuals are allowed unless the command includes `--exact`.

The four-row test has a sharp limitation. Explicit intersecting examples needing four vertices realize every one of the other eighteen shapes. In the private-row search, deleting both vertices of one part from a disjoint pair leaves an eight-vertex query. A row avoiding that query meets the pair only in the chosen part. For all five parts, the split of these witnesses between the pair has sizes 0+5, 1+4 or 2+3 after exchanging sides. There are respectively 503, 5,943 and 18,038 shapes.

For the nine-row test with a common vertex, each edge avoiding the vertex must meet at least one of the two remaining trailing columns because its projected coordinates can account for only two of the required three hits. If those columns have at most seven labels in total, these labels together with the common vertex cover the family. For the pair test, use the common vertex and up to three other labels as a query. Two disjoint rows outside it must jointly meet every seed row. Their projected coordinates account for at most four, so their two remaining columns must hit at least five. A query that blocks every such choice rules out the seed.

### Four parts and White10

`White.four_four_of_white10` proves that White10 implies the twelve-cover target. `White.all_four_of_projection_bounds` proves that the analogous projection bounds for every matching number from three onward imply all four-partite Ryser bounds. The missing step in a direct induction is one vertex. In a White10 obstruction, descent gives a seven-row residual of cover number exactly five. Adding the four vertices of its removed edge gives nine, while White10 requires eight.

Two unrestricted-in-size subclasses have Lean proofs. If a family splits into an intersecting class and a class with matching number at most two, then White10 holds. More generally, suppose classes of matching limits one and two cover all edges, with limits summing to `k`. Among `3k+1` projected rows, some class exceeds three times its limit. The four-row projection lemma or White7 saves a vertex in that class, proving the desired `3k−1` bound. The classes may overlap.

The new forcing rules include a disjoint triple outside any three-vertex query preserving seven projected rows. This covers every three-vertex query on the two projected parts. In a hypothetical White10 obstruction, every edge meets two mutually disjoint edges, and every disjoint pair meets, between them, three mutually disjoint edges.

The root search found 7,159 White10 seed shapes. Each is the bipartite multigraph of trailing labels on ten projected rows, up to label permutations, row permutations and a swap of the trailing parts. The exact single-row test asks if some eight seed vertices hit every legal single-row response. It closed 1,821 shapes. For a forced disjoint tuple of size `t`, its projected coordinates meet at most `2t` seed rows. The remaining rows outside its trailing footprint have a trailing matching of size at most `3−t`, hence a cover of that size. The tests on trailing queries exclude 512, 38, 48 and 0 shapes respectively by the single, pair, triple and surviving-projection triple criteria. Counts overlap. In total, 1,895 shapes close and **5,264 remain**. No claim about the existence of a White10 counterexample follows from a surviving shape.

### Round 3 reproduction

The build, axiom audit and independent kernel check each exited zero. All 68 axiom checks used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The compact certificate regenerated byte-for-byte. The frozen-file diff against `9f6a9e4` and the round-three paper diff against `d71f121` were empty.

Run these commands from the repository root.

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build)
(cd lean && lake env lean RyserNonIntersecting/Verify.lean)
(cd lean && lake env leanchecker RyserNonIntersecting.Solution)
git diff --exit-code 9f6a9e4 -- lean/RyserNonIntersecting/Defs.lean lean/RyserNonIntersecting/Targets.lean
git diff --exit-code d71f121 -- PAPER.tex

d=$(mktemp -d)
uv venv --python 3.13 "$d/env"
py="$d/env/bin/python"
uv pip install --python "$py" 'python-sat==1.9.dev25' 'pynauty==2.8.8.1'
"$py" search/five_seven_certificate.py "$d"
diff "$d/FiveSevenCoreData.lean" lean/RyserNonIntersecting/FiveSevenCoreData.lean
"$py" search/five_residual_shapes.py
c++ -std=c++20 -O3 search/five_forcing.cpp -o "$d/five"
"$d/five" matching 100
"$d/five" example 100
"$d/five" example-exact 100
"$d/five" projected 100
"$d/five" private-covers
"$d/five" private 10 8
for k in 1 2 3; do
  "$py" search/proj5_sat.py overlaps --exhaustive "$k" > "$d/gluings-$k.jsonl"
  tail -1 "$d/gluings-$k.jsonl"
done
for core in lean sat; do
  "$py" search/proj5_sat.py residual "$core" 24 --outside-pairs --all-private --conflicts 150000
  for n in 25 26; do
    "$py" search/proj5_sat.py residual "$core" "$n" --outside-pairs --all-private --conflicts 10000
  done
done
"$py" search/proj5_sat.py residual lean 24 --exact --outside-pairs --all-private --conflicts 150000
"$py" search/proj5_sat.py residual six 27 --outside-pairs --all-private --conflicts 150000
for n in 28 29; do
  "$py" search/proj5_sat.py residual six "$n" --outside-pairs --all-private --conflicts 20000
done
"$py" search/white10_seeds.py --rows 9 --cap 10 --output "$d/star"
"$py" search/five_star.py < "$d/star"
"$py" search/white10_seeds.py --output "$d/white10"
c++ -std=c++20 -O3 search/white10_queries.cpp -o "$d/white10-queries"
"$d/white10-queries" < "$d/white10"
```

## Round 2 results

**The four-part, matching-number-three case is proved.** Every finite four-partite, four-uniform hypergraph with matching number at most three has a transversal of size at most nine. The theorem `RyserNonIntersecting.ryser_r4_nu3` in `Solution.lean` has the frozen type `Target_Ryser_r4_nu3`. It is also accessible as `Solution.ryser_r4_nu3`. The bound is sharp. In a truncated plane of order three, each vertex covers three of the nine edges, and any one part covers the plane with three vertices. Three vertex-disjoint copies have matching number three and require nine vertices in total.

**The proposed five-part projection lemma is false.** A 13-edge intersecting family has a five-row projected matching in parts 0 and 1 and transversal number exactly four. The five-part, matching-number-two target of eight remains unresolved here. The unconditional upper bound in this repository is nine.

### The four-part proof

1. Suppose a family with matching number at most three had no nine-cover. The previous round's `White.obstruction_four_three` produces an edge whose disjoint residual has seven rows with all seven labels distinct in each of the first two parts. Removing the edge reduces the matching bound to two.
2. The new theorem `White7` gives a five-cover of that residual. The four vertices of the removed edge cover every other row. Together these are a nine-cover, a contradiction.

The finite proof of `White7` works for arbitrarily many edges and vertex labels. It starts with the seven given rows. Their first two columns can be labeled by the row index. Their other two columns are set partitions of seven positions, with 877 equality patterns per column. The checked classification first orders the blocks of the first partition by size, giving 15 shapes. For each shape and each of the 877 second-column patterns, a certificate either exhibits three disjoint rows or gives an embedding of one of 163 canonical boards. The checker verifies the row permutation and both directions of every label map. Trailing parts can be swapped.

On each board the proof assumes that a five-cover fails. It uses two witness rules.

- For any query of at most five vertices, some row avoids all its vertices.
- For any query of at most two vertices, two **disjoint** rows avoid all its vertices. Otherwise the rows outside the query are intersecting and have a three-cover. This last fact follows from `White.projectionLemma` and `projectedMatching_of_noCover`. Adding the query would give a five-cover.

A new row can use an old label or a fresh label in each part. Two disjoint witnesses may both be fresh in the same part. The proof assigns them two different labels in that case. A witness must meet at least one member of each disjoint pair already on the board. A disjoint witness pair must between them meet every old row. The certificate enumerates the permitted witness patterns for the chosen query, then proves closure of every resulting board. An empty list of children closes a branch only after the finite-domain checker has excluded every choice. The argument imposes no five-cycle assumption.

| Certificate quantity | Count |
|---|---:|
| Starting boards | 163 |
| Nodes before identifying isomorphic boards | 66,461 |
| Unexplored branches in that search | 0 |
| Distinct boards in the final Lean proof | 4,089 |
| Local domain steps in the final Lean proof | 631,507 |

`WhiteModel.lean` proves the witness and fresh-label rules. `WhiteDomains.lean` is the eight-coordinate version of the domain checker from the rank-six reference project. `WhiteCheck.lean` proves that accepted local programs exclude genuine hypergraphs. `WhiteEmbedding.lean` justifies reuse of a proof after relabeling. `WhiteCatalog.lean` proves that the finite classification applies to arbitrary input labels. `WhiteTrees/` and `WhiteClasses/` contain the checked data. C++, Python, CaDiCaL and nauty participate only in discovery or generation. Building the committed Lean source needs none of them.

White's September 2026 paper proves the four-part, matching-number-two case. The contribution here is the seven-row strengthening and the resulting nine-cover theorem at matching number three. Publication priority for this result has not been established. [White's paper](https://arxiv.org/abs/2609.14281)

### What fails in rank five

The following rows are the family in `ProjectionFive.exampleFamily`. The integer in each position is a label within that part.

```text
0 0 0 2 0     1 1 1 2 0     2 2 2 0 0     3 3 2 1 0     4 4 2 2 1
0 2 1 1 1     2 3 1 2 2     0 1 2 0 2     1 3 0 0 1     0 4 1 0 0
0 3 2 2 3     0 3 2 3 0     0 3 3 2 0
```

The first five rows give the projected matching. The four labels in part 2 cover the entire family. Lean checks every pair for intersection. To rule out three-cover lists, `coverSearch_complete` proves that a cover must use one vertex of the first uncovered row, then repeats on the remaining rows. The kernel checks that all branches fail within three choices. This deals with arbitrary natural-number labels and repeated entries in a proposed cover. Both the general equality-partition SAT search and the C++ forcing search produced counterexamples independently.

A separate 14-row construction checks the proposed incidence step itself. In `ProjectionFive.incidence_obstruction`, nine projected rows share one trailing vertex. Outside that vertex there are five further rows disjoint on **all three** trailing parts, so even four trailing vertices cannot cover the remainder. Nevertheless every edge has at most four disjoint rows in the entire family. No residual can contain five projected rows on any pair of parts. The whole example has a two-cover, one common vertex from each group. Thus the projection and incidence facts in isolation are insufficient. For a genuine counterexample, the additional Lean theorem `five_incidence` forces two fully disjoint rows outside **every** choice of four vertices. If the outside family were intersecting, its four-cover together with the four removed vertices would cover the whole family. Both disjoint rows together must meet each of the nine projected rows, since a missed row would complete a matching of three. At most four of the nine can meet that pair exclusively in the first two parts. At least five must meet it in the trailing parts. The 14-row example fails this stronger disjoint-pair condition outside its common trailing vertex. Whether the stronger condition suffices for the eight-cover bound remains open here.

### Reproduction and audit

From the repository root with the pinned Lean toolchain installed:

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build)
(cd lean && lake env lean RyserNonIntersecting/Verify.lean)
(cd lean && lake env leanchecker RyserNonIntersecting.Solution)
git diff --exit-code 9f6a9e4 -- lean/RyserNonIntersecting/Defs.lean lean/RyserNonIntersecting/Targets.lean
```

All three requested Lean commands exited with status 0. Both frozen files are byte-identical to baseline `9f6a9e4`. The additional command `(cd lean && lake env leanchecker --fresh RyserNonIntersecting.Solution)` also exited with status 0, replaying every imported declaration in an empty kernel environment. Both certificate regeneration diffs were empty.

The audit prints axioms for each of the 14 theorems in `Solution.lean`, the qualified alias, and intermediate results. The new theorems use only `propext`, `Classical.choice` and `Quot.sound`. The frozen targets file retains its original comment.

To regenerate the four-part proof data and compare it with the committed modules:

```sh
d=lean/.lake/round2-reproduction
mkdir -p "$d"
uv venv --python 3.13 "$d/venv"
py="$d/venv/bin/python"
uv pip install --python "$py" 'python-sat==1.9.dev25' 'pynauty==2.8.8.1'
"$py" search/projection_seeds.py 4 > "$d/seeds4"
c++ -std=c++20 -O3 search/white_domains.cpp -o "$d/domains"
c++ -std=c++20 -O3 search/white_certificate.cpp -o "$d/certificate"
"$d/domains" 100000 "$d/tree" < "$d/seeds4" > "$d/forcing.log"
"$d/certificate" "$d/seeds4" "$d/tree" "$d/local"
"$py" search/emit_white_trees.py "$d/seeds4" "$d/tree" "$d/local" "$d/WhiteTrees"
"$py" search/white_catalog.py "$d/seeds4" "$d/WhiteClasses"
diff -qr "$d/WhiteTrees" lean/RyserNonIntersecting/WhiteTrees
diff -qr "$d/WhiteClasses" lean/RyserNonIntersecting/WhiteClasses
```

The raw tree's domain programs contain a total of 4,712,022 local steps before sharing boards. nauty found 5,738 isomorphism classes in the raw tree. Selecting a refutation for each reachable class uses 4,089. The generator returns a failure status if a node budget interrupts certificate production. The Lean checker verifies each embedding and each local refutation independently.

The exploratory runs below use the same Python environment:

```sh
"$py" search/projection_seeds.py 5 > "$d/seeds5"
c++ -std=c++20 -O3 search/forcing.cpp -o "$d/forcing"
"$d/forcing" 5 projection 1000 < "$d/seeds5"
"$py" search/hunt.py 5 13 --proj5 --iterations 1000 --conflicts 5000
"$d/forcing" 4 projection 3000 < "$d/seeds4"
"$py" search/trace_projection.py 4
for n in 15 18 22 25 28; do
  "$py" search/hunt.py 4 "$n" --obstruction --nested 4 --cycle --iterations 400 --conflicts 6000
done
```

The five-part generator enumerated 64 canonical seeds. The C++ search found the displayed 13-row family at seed 30. CaDiCaL found a second 13-row witness after 288 cover cuts. In rank four, single-row C++ forcing closed 34 of 163 seeds at a limit of 3,000 nodes per seed. The SAT trace relaxation closed 84 and left 79 undecided. The bounded searches on seed 4 included four opposite projected rows, a two-vertex residual cover, six private witnesses and a five-cycle. Each reached its conflict limit before the first cover cut. These exploratory limits play no role in the universal proof.

---

## Round 1 at `f99e0aa`

At the end of round 1 the unrestricted five-part proof gave nine covering vertices, and the unrestricted four-part proof gave ten. The desired bounds were eight and nine respectively. The round 1 searches returned no counterexample.

### Round 1 kernel-checked results

| Parts | Matching number at most | Unconditional cover bound | Lean theorem in Solution |
|---|---:|---:|---|
| 5 | 1 | 4 | `ryser_r5_nu1` |
| 4 | 2 | 6 | `ryser_r4_nu2` |
| 5 | 2 | 9 | `cover_nine` |
| 4 | 3 | 10 | `cover_ten` |

The two calibration proofs use the exact frozen matching-number targets, including empty inputs. The project uses Lean 4.34.0 and has no external Lean package dependencies.

**Rank five calibration.** The proof splits by the largest number of shared coordinates on two distinct rows. A failed four-cover gives a private witness in each coordinate and excludes overlap four. For overlap one, two and three, the proof moves a pair realizing the maximum to a canonical position, then replays a finite tree. The three trees contain 126, 1,125 and 1,580 nodes. Branches account for all labels, including an unseen label in each part. The Lean kernel evaluates the stored certificates. The reusable forcing, mask and seed-renaming arguments were ported from the neighboring `32-ryser-conjecture` repository at commit `2df7a69dd8e0fd5cc4682ba64590b3678ae3f771`. No external checkout or SAT solver is needed to build or check them.

**Rank four calibration.** The proof follows White's projection argument. Four rows with distinct entries in each of the first two parts force a two-cover in an intersecting family. In a counterexample to the six-cover bound, seven such rows exist. Their labels in the last two parts have a two-cover. A projected matching outside that cover gives the incidence contradiction formalized by `White.descend`. This is a formalization of a known result. Publication priority for the formalization has not been established. [Patrick White, 2026](https://arxiv.org/abs/2609.14281)

**Residuals.** Write D(e) for the edges disjoint from e. Adding e to a matching in D(e) increases its size by one. All vertices of e together with a cover of D(e) cover H. Thus every hypothetical five-part counterexample has D(e) of cover number exactly four for every e. The corresponding value for four parts is exactly six. For any minimum residual cover S in those cases, every vertex of e has a witness meeting e only there and avoiding S. Consequently S avoids e. The proofs are in `Residual.lean` and `Solution.lean`.

**A narrower four-part obstruction.** In any counterexample to the nine-cover bound there exists an e such that D(e) has seven rows disjoint on the first two parts. Its matching number is at most two and its cover number is six. Inside D(e) there is a b such that the rows disjoint also from b have a four-row projected matching and cover number exactly two. Moreover the edges of D(e) cannot be divided into two intersecting families, even allowing the families to share vertices. Otherwise one class contains four of the seven projected rows, so two vertices cover that class and three cover the other. This gives a five-cover of D(e). The formal statements are `White.obstruction_four_three` and `nonbipartite_residual`. Round 2 excludes such a residual using `White7`.

**All separated tight cores.** At either rank, the conjectured bound holds for arbitrary matching limit k if H contains k pairwise vertex-disjoint subfamilies each requiring at least r−1 vertices to cover. This rules out adding arbitrary cross-edges to disjoint unions of tight intersecting examples while preserving k and breaking the bound. The seed subfamilies can have different shapes. Theorems `separated_five` and `separated_four` include all finite extensions.

To see why, an edge must meet every row of at least one core. Otherwise one disjoint row from each core extends it to a matching of size k+1. Such an edge uses at least r−1 vertices of its core, leaving at most one vertex outside. Two disjoint edges meeting every row of the same core use at most two vertices of any other core. Since each other core needs at least three vertices to cover it, one can select an edge of each of those cores avoiding both. This again gives a matching of size k+1. Each class of edges assigned to a core is therefore intersecting, and the corresponding calibration covers it.

**Truncated planes.** A direct Lean proof also covers all extensions containing k separated copies of the supplied fourteen-row subboard in five parts or eight-row subboard in four parts. The first part of the copies provides an explicit cover. In the arithmetic encoding the full order-four plane has 16 rows and 20 vertices after truncation. The order-three one has 9 rows and 12 vertices. These arguments do not assume a classification of extremal families. [Bishnoi and Pepe, construction and truncation conventions](https://arxiv.org/abs/1809.06931)

**General foundations.** `projectedMatching_of_noCover` gives t+1 projected rows on any two chosen parts after a t-cover fails. `bounded_matching_iff` reduces the universal problem to at most 1+r+…+r^t rows. For the two headline bounds those limits are 488,281 and 349,525. They are search-space bounds, far beyond the experiments below.

### Round 1 search evidence

`search/hunt.py` encodes one equivalence relation per part on a fixed number of indexed rows. Each forbidden matching contributes a clause requiring two of its rows to agree somewhere. The cover routine branches on vertices of an uncovered row. For every cover it finds, the incremental solver requires some row to avoid all its vertices. An unseeded search starts from a projected matching implied by the Lean theorem. The optional `--all-projections` switch adds the analogous constraints for every pair. A solver limit leaves the instance undecided.

| Rank | Rows | Required seed | Outcome at 1,500 rounds and 3,000 conflicts per solve |
|---:|---:|---|---|
| 5 | 20 | None | 1,500 cover cuts, open |
| 4 | 24 | None | 1,500 cover cuts, open |
| 5 | 32 | One complete plane | Conflict limit after 60 cuts |
| 4 | 29 | Two complete planes | Conflict limit after 54 cuts |
| 5 | 34 | Two complete planes | UNSAT after one cut |
| 4 | 30 | Three complete planes | UNSAT after one cut |
| 5 | 24 | Two ten-row plane subsets | Conflict limit after 59 cuts |
| 4 | 24 | Three six-row plane subsets | Conflict limit after 256 cuts |
| 4 | 16 | Seven projected rows, residual search with matching limit two and no five-cover | 1,500 cuts, open |
| 4 | 30 | 15-row Bishnoi–Pepe core plus a complete plane | UNSAT after one cut |
| 4 | 29 | Same mixed core plus six rows of a plane | UNSAT after three cuts |

The mixed core has matching number two and cover number six, verified separately by enumeration. The targeted `mixed_projection.py` search rules out seven projected witnesses in **any extension of this particular core** with matching number at most two, in each of the six possible pairs of parts. It suffices to retain the seed and the seven witnesses. They introduce at most seven new labels in any part. Testing all candidate rows on that alphabet leaves 71 compatible with the seed's disjoint pairs. SAT checks which of those can coexist. Lean independently checks a stronger statement for this seed. For each of the six pairs of parts, a fixed list of six vertices covers every edge of every matching-two extension. `MixedCore.cover_extension` verifies the six lists using a single fresh label per part for an arbitrary new edge. An edge missing a listed query would be disjoint from two disjoint seed edges. Thus the residual forced by the ten-cover obstruction cannot contain this embedded seed (`residual_without_mixed_core`). [Bishnoi and Pepe, Section 2](https://arxiv.org/abs/1809.06931)

The C++ forcing search starts from an actual matching or a supplied plane seed. At each board it finds a cover query, represents each new coordinate by an old label or one fresh label, and branches over all avoiding rows consistent with the matching bound. A zero-child node closes that branch for arbitrary extensions. The `private` mode queries a minimum plane cover in one part and all but one vertex of the external edge, successively forcing private witnesses. The node budget and 63-row guard count unexpanded nodes as frontier.

| Start | Rank | Expanded | Closed leaves | Unexpanded frontier |
|---|---:|---:|---:|---:|
| Bare matching | 5 | 100,000 | 78,333 | 915 |
| Bare matching | 4 | 100,000 | 70,322 | 573 |
| Plane residual and external edge, private queries | 5 | 100,000 | 97,186 | 1,429 |
| Two-plane residual and external edge, private queries | 4 | 100,000 | 56,079 | 361 |

The unions of complete planes closed at the root at both ranks. So did two fourteen-row plane seeds in rank five and three eight-row seeds in rank four. The seeded and SAT results do not exclude a different unrestricted counterexample.

### Round 1 reproduction

From the repository root, with the pinned Lean toolchain available through elan, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build)
(cd lean && lake env lean RyserNonIntersecting/Verify.lean)
(cd lean && lake env leanchecker RyserNonIntersecting.Solution)
git diff --exit-code 9f6a9e4 -- lean/RyserNonIntersecting/Defs.lean lean/RyserNonIntersecting/Targets.lean
```

All three Lean commands exited successfully. The audit checked 26 declarations, including all 11 theorems in `Solution.lean`. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The empty-family theorem uses none. The diff against the frozen files was empty.

The frozen target file already contains the word `sorry` in a comment asking for placeholder-free proofs. Bit-identical preservation makes a literal zero-text-occurrences requirement impossible. The Lean declarations contain no proof placeholders or prohibited mechanisms. The audit lists the axioms used by each theorem exported in `Solution.lean`.

The searches use Python 3.13, PySAT/CaDiCaL and a C++20 compiler. From the same root run:

```sh
uv venv --python 3.13 lean/.lake/search-env
uv pip install --python lean/.lake/search-env/bin/python 'python-sat==1.9.dev25'
py=lean/.lake/search-env/bin/python
hunt() { "$py" search/hunt.py "$@" --iterations 1500 --conflicts 3000; }
hunt 5 20
hunt 4 24
hunt 5 32 --copies 1
hunt 4 29 --copies 2
hunt 5 34 --copies 2
hunt 4 30 --copies 3
hunt 5 24 --copies 2 --trim 6
hunt 4 24 --copies 3 --trim 3
hunt 4 16 --obstruction
hunt 4 30 --mixed --copies 1
hunt 4 29 --mixed --copies 1 --trim 3
"$py" search/mixed_projection.py

c++ -std=c++20 -O3 search/forcing.cpp -o lean/.lake/forcing
for r in 4 5; do
  lean/.lake/forcing "$r" matching 0 100000
  lean/.lake/forcing "$r" private 0 100000
  lean/.lake/forcing "$r" planes 0 500
done
lean/.lake/forcing 5 planes 2 500
lean/.lake/forcing 4 planes 1 500
```
