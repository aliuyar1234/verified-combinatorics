# Verified Combinatorics

**New results in extremal combinatorics, Ramsey theory and graph theory, with Lean 4 proofs, exact certificates and a paper for each project.**

Author: **Ali Uyar** (Vienna, Austria · [aliuyar.dev](https://aliuyar.dev) · [@aliuyar1234](https://github.com/aliuyar1234))

Highlights:

- **F_e(3,3;4) ≤ 652**: an explicit 652-vertex K₄-free graph lowers the 2012 upper bound of 786 on the edge Folkman number by 134 vertices — proved unconditionally end-to-end in pure core Lean 4.34.0 (zero Mathlib, `leanchecker` exit 0).
- **Ryser's conjecture for intersecting 6-partite hypergraphs (τ ≤ 5)**, the smallest rank at which it was open, and with it **Gyárfás's conjecture for 6 colours**.
- **Ryser's conjecture for (r, ν) = (4, 3)**: the sharp bound τ ≤ 9.
- **Caccetta–Häggkvist triangle case**: minimum out-degree (1453/4292)n ≈ 0.338537n forces a directed triangle, below the published 0.3465n.
- **Manickam–Miklós–Singhi** for k = 8, for n ≥ 46,982k (published: 10⁴⁶k) and for n ≥ 3k² (published: 8k²).

The repository holds 18 projects and a collection of partial results on eight classical graph conjectures: about **2.41 million lines of Lean 4.34.0** in 5,989 files, all but one project using the core library only (no Mathlib). Every project has an axiom audit (`Verify.lean`), a record of its verification (`RESULTS.md` or `manifest.json`) and a compiled `PAPER.pdf`; most also freeze their specification in `Defs.lean` and `Targets.lean`. All Lean results are **checked by local builds**: `lake build`, an axiom audit showing only `propext`, `Classical.choice` and `Quot.sound`, no `sorry` or `native_decide`, and a `leanchecker` replay. None has been submitted to Left to Solve or peer-reviewed yet. The Lean proofs, certificates and search programs were written with AI coding agents operated by the author.

---

## Edge Folkman number: $F_e(3,3;4) \le 652$

In [`46-folkman-fe334`](./46-folkman-fe334) ([`PAPER.pdf`](./46-folkman-fe334/PAPER.pdf); standalone repository [edge-folkman-652](https://github.com/aliuyar1234/edge-folkman-652), DOI [`10.5281/zenodo.24859995`](https://doi.org/10.5281/zenodo.24859995)) we construct an explicit $K_4$-free graph $G_{652}$ on **652 vertices** ($42{,}103$ edges, $244{,}429$ triangles) by deleting structured orbits from the 786-vertex graph of Lange, Radziszowski and Xu (2012), built on Lu's 785-vertex circulant, and give an unconditional, end-to-end machine-checked proof in pure core Lean 4.34.0 that every 2-coloring of its edges contains a monochromatic triangle:

$$F_e(3,3;4) \le 652,$$

improving the 2012 upper bound of $786$, which recent preprints still give as the best known bound, by **134 vertices**. The proof replaces floating-point MAX-CUT relaxations by an **exact integer spectral rigidity certificate** checked directly in the Lean kernel in physical edge coordinates: a triangle-weighted edge quadratic form $H = 3B^\top \mathrm{diag}(w)B - \mathrm{diag}(d)$ vanishes on every triangle-avoiding $\pm 1$ edge coloring, and certifying $Q = H + 2I - 49\Delta \succeq 0$ over $\mathbb{Z}^{42{,}055}$ via an order-13 symmetric upper-triangular integer change of variables $U$ ($D = 2^{80}$, $B = 2^{81}$, signed base-$2^{160}$ digit packing, off-block error $\le 2^{53}$, $3{,}222$ diagonally dominant pivots + $13$ exact integer Gram pivots $\ge 2^{88}$) forces every avoiding base coloring to be constant on each pair of residue classes modulo 5, after which $1{,}024$ apex mask checks force a monochromatic triangle.

**Verification summary:**
- **Pure core Lean 4.34.0, zero Mathlib, zero hypotheses** (456 files, 18,949 lines, 61,999 audited declarations under `Folkman.Solution` strictly using `propext`, `Classical.choice`, `Quot.sound`; independent `lake env leanchecker Folkman Verify` exit 0): proves `Folkman.Solution.fe334_record : Folkman.FolkmanUpper 652` directly against frozen `Defs.lean` and `Targets.lean`, with no external matrix checker in the proof chain.
- **Witness distribution:** the 103 binary witness files (`certificates/triangular652/`, 696,915,924 bytes raw, read at elaboration time into kernel `Int` literals with zero trust in the elaborator or generator) are hosted on GitHub Release [`v2026.12-lean4`](https://github.com/aliuyar1234/edge-folkman-652/releases/tag/v2026.12-lean4) of `aliuyar1234/edge-folkman-652` and fetched via `./46-folkman-fe334/scripts/fetch_certificates.sh`. Standalone Python re-checkers (`scripts/check_triangular652.py` and the earlier Fourier-block checker `scripts/certify_puncture.py`) are also retained; independent peer review remains open.

---

## All projects

Projects that improve the published state of the art come first. Each project's `PAPER.pdf` states its exact scope and what remains open.

| # | Directory | Problem | Result | Lean files / lines | Paper | Verification command |
| :-: | :--- | :--- | :--- | ---: | :--- | :--- |
| 1 | [`46-folkman-fe334`](./46-folkman-fe334) | Edge Folkman number $F_e(3,3;4)$ (Erdős–Hajnal 1967) | Explicit $K_4$-free 652-vertex graph giving $F_e(3,3;4) \le 652$ (previous bound 786, 2012); unconditional end-to-end proof in pure core Lean 4.34.0 (`Folkman.Solution.fe334_record`, zero Mathlib, `leanchecker` exit 0); binary witnesses fetched from Release `v2026.12-lean4` | 456 / 18,949 | [PAPER.pdf](./46-folkman-fe334/PAPER.pdf) | `(cd 46-folkman-fe334 && ./scripts/fetch_certificates.sh && cd lean && lake build && lake env lean Verify.lean && lake env leanchecker Folkman Verify)` |
| 2 | [`32-ryser-conjecture`](./32-ryser-conjecture) | Ryser's conjecture ($r = 6$, intersecting) and Gyárfás's 6-colour conjecture | Every finite intersecting 6-partite 6-uniform hypergraph has $\tau \le 5$; every 6-edge-colored $K_n$ is covered by $\le 5$ monochromatic components; all 5,919 six-row projected-matching orbits classified (381,255 forcing nodes) | 225 / 324,698 | [PAPER.pdf](./32-ryser-conjecture/PAPER.pdf) | `cd 32-ryser-conjecture/lean && lake build && lake env lean RyserConjecture/Verify.lean && lake env leanchecker RyserConjecture.Solution` |
| 3 | [`36-ryser-nonintersecting`](./36-ryser-nonintersecting) | Ryser's conjecture, $(r, \nu) = (4, 3)$ | Sharp $\tau \le 9$ for every 4-partite 4-uniform hypergraph with $\nu \le 3$, via the 7-row lemma `White7`; also White's $(4,2)$, Tuza's $(5,1)$, the sharp rank-5 projection threshold 7, and a reduction of $(5,2)$ to 23–3,840 edges | 169 / 20,910 | [PAPER.pdf](./36-ryser-nonintersecting/PAPER.pdf) | `cd 36-ryser-nonintersecting/lean && lake build && lake env lean RyserNonIntersecting/Verify.lean && lake env leanchecker RyserNonIntersecting.Solution` |
| 4 | [`30-caccetta-haggkvist`](./30-caccetta-haggkvist) | Caccetta–Häggkvist conjecture, triangle case | $\delta^+(G) \ge \frac{1453}{4292}n \approx 0.338537n$ forces a directed triangle for every $n$ (published: $0.3465n$; unpublished: $0.338593n$); an exact distribution at $0.33853528$ shows the six-vertex system is exhausted | 402 / 21,285 | [PAPER.pdf](./30-caccetta-haggkvist/PAPER.pdf) | `cd 30-caccetta-haggkvist/lean && lake build && lake env lean CaccettaHaggkvist/Verify.lean && lake env leanchecker CaccettaHaggkvist.Solution` |
| 5 | [`07-manickam-miklos-singhi`](./07-manickam-miklos-singhi) | Manickam–Miklós–Singhi conjecture (1988) | MMS for $k = 8$ at every $n \ge 32$ (previously $k \le 7$), for $n \ge 46{,}982k$ (published: $10^{46}k$) and for $n \ge 3k^2$ (published: $8k^2$); a later preprint by Fan and Chen claims the full conjecture | 691 / 299,789 | [PAPER.pdf](./07-manickam-miklos-singhi/PAPER.pdf) | `cd 07-manickam-miklos-singhi/lean && lake build && lake env lean MMSConjecture/Verify.lean && lake env leanchecker MMSConjecture.Solution` |
| 6 | [`05-erdos-gyarfas-cycles`](./05-erdos-gyarfas-cycles) | Erdős–Gyárfás conjecture (Erdős #64) | $\delta \ge 3$ forces a $2^k$-cycle in $P_{17}$-free graphs (previously $P_{13}$-free), in diameter-3 graphs ($C_4$ or $C_8$), and in bipartite, claw-free or girth-$\ge 7$ graphs of diameter $\le 4$ | 1,135 / 1,222,927 | [PAPER.pdf](./05-erdos-gyarfas-cycles/PAPER.pdf) | `cd 05-erdos-gyarfas-cycles/lean && lake build && lake env lean ErdosGyarfas/Verify.lean && lake env leanchecker ErdosGyarfas.Solution` |
| 7 | [`43-aharoni-berger-rainbow`](./43-aharoni-berger-rainbow) | Aharoni–Berger rainbow matching conjecture | $f(n) = n + 1$ for all $2 \le n \le 6$ in bipartite multigraphs (for $n = 4, 5, 6$ the best general bounds were 6, 8, 10); exact simple-graph thresholds; obstruction classifications; Drisko's theorem | 147 / 86,222 | [PAPER.pdf](./43-aharoni-berger-rainbow/PAPER.pdf) | `cd 43-aharoni-berger-rainbow/lean && lake build && lake env lean Verify.lean && lake env leanchecker AharoniBerger.Solution` |
| 8 | [`08-graceful-trees`](./08-graceful-trees) | Graceful tree conjecture (Rosa 1967) | Every tree with at most five leaves is graceful (four-leaf theorem 1982; five-legged spiders 2025); exact characterization of internal-zero three-arm spiders | 132 / 67,716 | [PAPER.pdf](./08-graceful-trees/PAPER.pdf) | `cd 08-graceful-trees/lean && lake build && lake env lean GracefulTrees/Verify.lean && lake env leanchecker GracefulTrees.Solution` |
| 9 | [`42-gyarfas-lehel-tree-packing`](./42-gyarfas-lehel-tree-packing) | Gyárfás tree packing conjecture (Erdős #743) | Packing for every $n \le 14$ ($2.41 \times 10^{19}$ shape sequences; refereed verification reached $n \le 11$, public computation $n = 12$); 63.34% of order-15 $(T_{15}, T_{13})$ pairs; thirty all-orders spider families | 669 / 64,343 | [PAPER.pdf](./42-gyarfas-lehel-tree-packing/PAPER.pdf) | `cd 42-gyarfas-lehel-tree-packing/lean && lake build && lake env lean Verify.lean && lake env leanchecker TreePacking.Solution` |
| 10 | [`38-tuza-split-graphs`](./38-tuza-split-graphs) | Tuza's conjecture on split graphs | $\tau \le 2\nu$ for every $K_9$-free split graph, all 247 neighborhood types with any multiplicities (previous results at $\lvert K\rvert = 8$ allowed two or three types); exact König kernelization; all clique sizes at outside degree $\le 3$ | 293 / 49,811 | [PAPER.pdf](./38-tuza-split-graphs/PAPER.pdf) | `cd 38-tuza-split-graphs/lean && lake build && lake env lean TuzaSplit/Verify.lean && lake env leanchecker TuzaSplit.Solution` |
| 11 | [`34-graham-pebbling`](./34-graham-pebbling) | Graham's pebbling conjecture on $L_1 \square L_1$ | $64 \le \pi(L_1 \square L_1) \le 78$ at every root (previous bounds 85 numerical, 96 certified); exact $t$-pebbling numbers of $L_1$; $\pi = 64$ at 27 of 64 roots by exact computation outside Lean | 126 / 49,812 | [PAPER.pdf](./34-graham-pebbling/PAPER.pdf) | `cd 34-graham-pebbling/lean && lake build && lake env lean GrahamPebbling/Verify.lean && lake env leanchecker GrahamPebbling.Solution` |
| 12 | [`04-antimagic-trees`](./04-antimagic-trees) | Antimagic and edge-graceful trees (Hartsfield–Ringel 1990; Lee 1989) | Every tree ($n \ge 3$) with at most four degree-2 vertices is antimagic, and every such odd-order tree is edge-graceful (previous counts: 1 for antimagic, 2 and exactly 3 for odd-order edge-graceful) | 128 / 39,871 | [PAPER.pdf](./04-antimagic-trees/PAPER.pdf) | `cd 04-antimagic-trees/lean && lake build && lake env lean AntimagicTrees/Verify.lean && lake env leanchecker AntimagicTrees.Solution` |
| 13 | [`44-linear-arboricity-delta7`](./44-linear-arboricity-delta7) | Linear arboricity conjecture at $\Delta = 7$ | $\mathrm{la}(G) \le 4$ for $\Delta \le 7$ at girth $\ge 50$ (explicit threshold located: girth 253, Berke 2008); girth $\ge 25$ for Class 1 and bipartite graphs; paper refinements to girth 45/23 argued outside Lean | 22 / 4,302 | [PAPER.pdf](./44-linear-arboricity-delta7/PAPER.pdf) | `cd 44-linear-arboricity-delta7/lean && lake build && lake env lean Verify.lean && lake env leanchecker LinearArboricity.Solution` |
| 14 | [`02-parametric-rado-numbers`](./02-parametric-rado-numbers) | Three-colour parametric Rado numbers (Ahmed–Zaman–Bright 2025) | Exact $R_3(ax+by=bz) = a^3+a^2+(2b+1)a+1$ for $3 \le b \le 10$ and every $a$ (SAT had reached $a \le 30$); lower bound $a^3b$ on the full domain of Conjecture 1.2; polynomial obstruction theorems | 63 / 2,818 | [PAPER.pdf](./02-parametric-rado-numbers/PAPER.pdf) | `cd 02-parametric-rado-numbers/lean && lake build && lake env lean RadoNumbers/Verify.lean && lake env leanchecker RadoNumbers.Solution` |
| 15 | [`49-ramsey-multiplicity`](./49-ramsey-multiplicity) | Ramsey multiplicity of $K_4$ and $K_5$ | $c_5 \le 0.0016487794343$, $1.5 \times 10^{-13}$ below nütz's sign lift; Lean re-proof of $c_4 \le 0.0301389941$; $c_4 \le 0.0301388365$ by an exact C++ recount outside Lean | 17 / 6,111 | [PAPER.pdf](./49-ramsey-multiplicity/PAPER.pdf) | `cd 49-ramsey-multiplicity/lean && lake build && lake env lean Verify.lean && lake env leanchecker RamseyMult.Solution` |
| 16 | [`50-vertex-folkman`](./50-vertex-folkman) | Vertex Folkman numbers | Kernel-checked witnesses for $F_v(3,3;4) \le 14$, $F_v(3,3,3;4) \le 51$, $F_v(4,4;5) \le 23$ (published bounds) and a new 61-vertex circulant arrowing $(3,3,3)^v$; no such circulant on $\le 60$ vertices (computational) | 15 / 25,612 | [PAPER.pdf](./50-vertex-folkman/PAPER.pdf) | `cd 50-vertex-folkman/lean && lake build && lake env lean Verify.lean && lake env leanchecker VertexFolkman` |
| 17 | [`37-turan-k4-minus`](./37-turan-k4-minus) | Turán density of $K_4^{(3)-}$ | $\pi(K_4^{(3)-}) \le 0.286799357$ from a Lean-checked 7-vertex flag certificate, $8.9 \times 10^{-5}$ below the 7-vertex bound of Falgas-Ravry–Vaughan (2013); the best known bound, 0.286504 (Lidický–Volec, 8 vertices), is lower; the 7-vertex method cannot go below 0.28671 | 996 / 84,221 | [PAPER.pdf](./37-turan-k4-minus/PAPER.pdf) | `cd 37-turan-k4-minus/lean && lake build && lake env lean TuranK4Minus/Verify.lean && lake env leanchecker TuranK4Minus.Solution` |
| 18 | [`01-arnoux-rauzy-2-binomial`](./01-arnoux-rauzy-2-binomial) | Lejeune–Rigo–Rosenfeld conjecture on the 2-binomial complexity of Arnoux–Rauzy words (open) | Partial results for every alphabet size: 2-binomially equivalent factors are equal in four families and for ternary factors of length $\le 10$; exact reformulations of the conjecture; the binary case (Rigo–Salimov) formalized. Uses Mathlib | 20 / 3,017 | [PAPER.pdf](./01-arnoux-rauzy-2-binomial/PAPER.pdf) | `cd 01-arnoux-rauzy-2-binomial/lean && lake build && lake env lean ArnouxRauzy/Verify.lean` |
| 19 | [`graph-conjectures-partial-results`](./graph-conjectures-partial-results) | Eight classical graph conjectures (Woodall, Reed, $P_4$ inducibility, Erdős–Nešetřil, Tihany, Kotzig, list edge-coloring, Gallai) | Partial results: Kotzig's $GK_{p+1}$ and $GA_{2p}$ families for every odd prime and kernel certificates for $K_{56}$ and $K_{92}$; $I(P_4) \le 0.2065637$ at every order; splitting and reduction theorems. None of the eight is resolved | 277 / 32,248 | [PAPER.pdf](./graph-conjectures-partial-results/PAPER.pdf) | see each folder's `README.md` |

---

## Credits

Every paper credits the prior work it builds on. Adapted third-party code and directly used results:

- **46 Folkman:** base graph from Lu's circulant family (2008) and the 786-vertex graph of Lange, Radziszowski and Xu (2012); MAX-CUT arrowing criterion of Dudek and Rödl (2008). No third-party Lean code.
- **32, 36 Ryser:** projected-matching signatures of DeBiasio, Kamel, McCourt and Sheats; the $(4,2)$ theorem and projection lemmas are Patrick White's, formalized following his argument; the $q = 3$ core is Bishnoi and Pepe's construction.
- **30 Caccetta–Häggkvist:** method of Hladký, Král' and Norin within Razborov's flag algebras.
- **07 MMS:** double-interval framework of Pokrovskiy; $k \le 7$ (Hartke–Stolee) re-proved.
- **04 Antimagic:** packing certificates generated from the ancillary witnesses of L. Meng's preprint, and Meng's branch plans compiled to Lean.
- **49 Ramsey multiplicity:** `FiniteModel.lean` and `Lift.lean` adapted from nütz's pure-Init Lean proof; $K_4$ constructions by Van Seters–Jothimani and Emirhan İnan.
- **50 Vertex Folkman:** witness graphs of Xu–Liang–Radziszowski, Hassan–Radziszowski–Van Overberghe and Xu–Luo–Shao.
- **37 Turán:** certificate and class list of Falgas-Ravry and Vaughan; **graph-conjectures:** the replayed nine-vertex certificate is Lidický and Volec's.
- **Known results re-proved in Lean** (Erdős–Gyárfás for $P_8$, $P_{10}$, $P_{13}$; four-leaf graceful trees; tree packing for small $n$; Drisko; Haxell; König; Rigo–Salimov; and others) are credited to their authors in each paper.

All other Lean code is original to this repository. The Lean proofs, certificate generators and search programs were written with AI coding agents operated by the author; agent and model are recorded where known.

---

## Verification standards and reproducibility

1. **Lean 4.34.0:** each project pins `leanprover/lean4:v4.34.0`; all projects except `01-arnoux-rauzy-2-binomial` (Mathlib v4.34.0) use the core library only.
2. **Frozen specifications:** where present, `Defs.lean` and `Targets.lean` are kept identical to their baseline commits.
3. **No trust escapes:** all Lean sources are scanned for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `Lean.ofReduceBool` and `Lean.trustCompiler`.
4. **Axiom audit and replay:** `Verify.lean` checks that every exported theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and `lake env leanchecker` replays the compiled environment. These checks were run locally by the author; the logs are summarized in each `RESULTS.md`.
5. **Explicit scope:** where a project combines Lean theorems with external exact checkers or SAT/C++ computations (`49-ramsey-multiplicity`, `50-vertex-folkman`, `34-graham-pebbling`, the intermediate punctured orders and scouting in `46-folkman-fe334`, and the primal obstructions in `30-caccetta-haggkvist` and `37-turan-k4-minus`), `PAPER.pdf` and `RESULTS.md` state which parts are Lean-checked and which are not.

```bash
# General pattern (exact commands per project are in the table above)
cd <project-folder>/lean
lake build
lake env lean <VerifyPath>
lake env leanchecker <ProjectNamespace>.Solution
```
