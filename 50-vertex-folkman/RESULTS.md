# Verified bounds and search results

On 29 November 2026, Lean 4.34.0 verified four explicit graphs. Every coloring counted by the frozen definitions is covered. No new general numerical record emerged.

| Frozen statement or bound | Outcome | Witness |
| --- | --- | --- |
| `Fv334Upper 14`, `Target_Fv334_Le14` | Proved | 14 vertices, 48 edges, 41 triangles |
| `Fv3334Upper 51`, `Target_Fv3334_Beat66`, `Target_Fv3334_Le60`, `Target_Fv3334_Le55` | Proved | 51 vertices, 493 edges, 918 triangles |
| `Fv3334Upper 61` (independent circulant construction) | Proved | 61 vertices, 671 edges, 1,342 triangles |
| `Target_Fv3334_Le50` | Open in this work | No witness |
| `Fv445Upper 23` | Proved | 23 vertices, 161 edges, 253 four-cliques |
| `Target_Fv445_Beat23`, `Le22`, `Le21`, `Le20` for the same number | Open in this work | No witness |

## Literature and graph provenance

**Three colors.** Deng, Liang, Shao and Xu obtained 66 in 2013 by taking an induced subgraph of a 91-vertex circulant. Hassan, Radziszowski and Van Overberghe reported **51** on 15 May 2026. Table 4 identifies the graph as House of Graphs 54024. Thus the frozen milestone below 66 can be met by reproducing an existing result. I found no subsequent improvement on 51 in the sources searched. [2013 paper, §3.1](https://combinatorialpress.com/article/ars/Volume%20112/volume-112-paper-22.pdf) · [2026 paper, Table 4](https://arxiv.org/pdf/2605.16542) · [HoG 54024](https://houseofgraphs.org/graphs/54024)

**Two colors and four-cliques.** Xu, Luo and Shao gave the 23-vertex graph in Figure 3 in 2010. Bikov and Nenov's lower bound on $F_v(2,2,2,4;5)$ implies 19 for $F_v(4,4;5)$. Searches of later work located the interval $19\le F_v(4,4;5)\le23$ and no smaller upper bound. The Lean graph uses circular distances 1, 3, 4, 5, 6, 7 and 9 modulo 23. An isomorphism sends the consecutive rows of Figure 3 to our zero-based vertices in this order: `0 20 3 4 19 1 22 6 17 5 18 14 9 16 7 2 21 13 10 15 8 11 12`. [Xu–Luo–Shao, Figure 3](https://citeseerx.ist.psu.edu/document?doi=9a4aeb88d038a9b94f4b212065da1f5716576c86&repid=rep1&type=pdf) · [Bikov–Nenov](https://www.fmi.uni-sofia.bg/sites/default/files/biblio/fulltext/104-039-053.pdf) · [Chromatic Vertex Folkman Numbers](https://www.cs.rit.edu/~spr/PUBL/xlr3.19.pdf)

**Calibration.** The 14-vertex witness is graph $G_a$ in Figure A of Xu, Liang and Radziszowski. Lean proves the upper half of the classical equality. The matching lower bound comes from the 1999 work of Piwakowski, Radziszowski and Urbański. [Adjacency matrix, Figure A](https://bibliotekanauki.pl/articles/31343184.pdf) · [1999 paper](https://doi.org/10.1002/%28SICI%291097-0118%28199909%2932%3A1%3C41%3A%3AAID-JGT4%3E3.0.CO%3B2-P)

For the 61-vertex graph we use the independent distance construction specified below.

Each line of `data/graphN.txt` is an adjacency bitmask in decimal. Bit zero denotes vertex zero. For HoG 54024, the local vertices in order correspond to the following zero-based indices of the [HoG adjacency list](https://houseofgraphs.org/api/graphs/54024).

```text
0 1 33 12 28 7 22 17 9 11 19 20 10 31 8 32 3
2 29 4 24 5 13 23 6 26 15 25 18 21 16 27 14 30
34 44 46 40 42 45 36 39 47 43 35 50 41 48 38 49 37
```

## What Lean checks

`VertexFolkman.Solution` exports the unconditional theorems. The proof first checks that adjacency is symmetric and loopless. It then checks that every triangle has empty common neighborhood for the two $K_4$-free graphs, or that every four-clique has empty common neighborhood for the $K_5$-free graph.

The refutation checker reads a branching proof. A branch tries every available color of a vertex. A leaf cites a forbidden assignment and checks every bit of that assignment against the branch. The graph-specific proof establishes why each cited assignment is impossible for a coloring that avoids a monochromatic clique. The general `check_sound` theorem proves rejection under any consistent interpretation. Finite kernel reductions check the concrete certificates.

The 51-vertex proof uses 13 intermediate deductions. Each rules out a monochromatic pair or triple and proves the corresponding statement under every rotation of the three blocks of 17 vertices. A final tree rules out any coloring. Together the trees contain 515,183 instructions. Large trees are split into small theorems and their branches are reassembled in Lean. The 61-vertex proof uses the same checker with 14 intermediate deductions, 207,915 instructions, and the rotation of one block of 61. The compiler, search executable and SAT solvers contribute no assumptions to the exported theorems.

## Searches for smaller witnesses

The exclusions in this section are results of the supplied C++ and Python programs. Only the positive bounds in the first table are formal theorems here.

### Three-color triangles

**The smallest circulant found has 61 vertices.** Label the vertices by integers modulo 61 and join a pair when its circular distance is one of **1, 2, 5, 6, 12, 14, 20, 22, 23, 25, 29**. Lean checks this exact distance rule, absence of a four-clique, and a monochromatic triangle in every three-coloring. This construction came from the independent cyclic search. Its order exceeds the general bound of 51.

For the restricted minimum, the exhaustive search found an avoiding coloring for each of 313,444 maximal distance masks across orders 4–60. Orders at most three are immediate. Maximality here means that adding another whole circular distance creates a four-clique. A separate coverage check read the coloring records, checked every red, green and blue class directly, and asked CaDiCaL for any uncovered distance set. The SAT formula excluded every four-clique through vertex zero and required at least one distance outside each colored mask. It returned UNSAT at every order from 4 through 60. Rotation takes any four-clique to one containing zero. The **lower side of this circulant minimum is a computational result**. Its formalization and its publication priority remain open in this project.

At order 61, 63 maximal distance masks passed the arrow test. They comprise three classes under multiplication by a unit modulo 61. Two of the three representatives admit an avoiding coloring after any single deletion. The greedy deletion search reduced the third representative to 59 vertices. That exploratory subgraph has no separate Lean certificate here. The cyclic enumeration ran through order 65. Another 70,000 sampled maximal dihedral Cayley graphs at even orders 50–62 all admitted avoiding colorings.


- Every single deletion from HoG 54024 admits an avoiding coloring. More strongly, removing **any two vertices**, adding **any admissible edges among the surviving vertices**, and adding one vertex with **any neighborhood** yielded no 50-vertex witness. The 1,275 deletion pairs split into 75 orbits under the known rotation. Those produced 99 labeled core cases after all admissible edge subsets were considered.
- For each 49-vertex core, the SAT search picks a triangle-free neighborhood. Each avoiding coloring of the core requires that neighborhood to contain an edge of each color. Otherwise the new vertex can take a color with no such edge. Each discovered coloring adds all three requirements. Exhaustion rules out every neighborhood for that core.
- A further 2,100 puncture, edge-removal and greedy re-saturation trials yielded avoiding colorings. A larger search allowing two completely new vertices on 60 selected 48-vertex cores hit its conflict budget in every case. Those 60 cases remain unresolved by that search.

### Two-color four-cliques

- The program tested **all 22-vertex graphs containing an induced 21-vertex core with three cyclic blocks of seven** under a common rotation. It allowed the last vertex **any** neighborhood. The 6,144,000 core templates cover the family up to the stated relabelings and can contain isomorphic duplicates. Of 2,575,034 $K_5$-free templates, 13,109 force a red triangle or blue four-clique in every two-coloring. Every remaining core already has a coloring extendable by a red vertex. For each eligible core, the neighborhood search exhausted all possibilities. As a positive control, the same algorithm reconstructs the 23-vertex witness from 22 of its vertices.
- The core generator sorts the three internal distance masks by relabeling the blocks. Independent rotations of the second and third blocks normalize two cross-block masks. It enumerates the remaining cross-block mask in full. For a candidate neighborhood, a surviving coloring with the new vertex red supplies a necessary condition: a successful larger neighborhood must contain a triangle of the red core. Branching over all such triangles and excluding neighborhoods containing a four-clique is exhaustive.
- Equal two-block cyclic templates also yielded no witness. The search tested 99,264 templates at order 22, including 47,633 $K_5$-free cases. At order 20 it tested 57,024 templates, including 25,665 $K_5$-free cases.
- Removing any three vertices from the 23-vertex witness and adding two vertices with arbitrary incident edges yielded no 22-vertex witness, across all 77 deletion orbits. Removing four and adding three hit the conflict budget in all 385 orbits.
- Local search tested 125,000 mutations at order 22, 60,000 at 21 and 40,000 at 20, starting from punctured circulant witnesses. Another 63,400 single-vertex neighborhood trials at order 22 produced a best graph with **141 avoiding colorings up to color swap**. Direct enumeration of all color subsets confirmed its clique number is four and the count is 141. One avoiding red class is `0 1 3 5 6 8 9 10 12 13`. On this graph all 231 ways to remove two vertices and add two with new incident edges were also exhausted. [Near-witness adjacency rows](data/near22.txt)

These restricted searches give no new global lower bound.

## Reproduction

From the repository root, verify the committed proof with the pinned Lean 4.34.0 toolchain and Python 3. The Lean project has no external library dependencies. The script checks both frozen files against `9efb28a`, scans all Lean source files, builds the library, audits 202 declarations under `VertexFolkman` and runs the requested checker on `VertexFolkman.Solution`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/verify.sh
(cd lean && LEAN_NUM_THREADS=2 lake env leanchecker -v VertexFolkman)
```

The second command independently replays each project module. The permitted dependencies in the audit are `propext`, `Classical.choice` and `Quot.sound`.

To rebuild the certificates and all seven generated Lean files from the four row files, run the following. Regeneration reproduced the committed sources byte for byte.

```sh
scripts/regenerate.sh
git diff --exit-code -- lean/VertexFolkman
```

The following commands rerun the discovery experiments. The SAT experiments use the Python CaDiCaL 1.9.5 binding distributed by python-sat. The randomized C++ trials used Apple Clang 21 and libc++ on arm64. Other standard libraries can shuffle the seeded sequences differently.

```sh
mkdir -p .work
uv venv --python 3.13 .work/venv
uv pip install --python .work/venv/bin/python 'python-sat==1.9.dev25'
scripts/searches.sh
```

The exact searches emit template counts or one line per core. A `conflict-budget` or `budget` outcome means the solver stopped before exhausting that case. The randomized optimization runs save improvements in `.work/*.log`.
