# Research Brief: Vertex Folkman Numbers $F_v(3, 3, 3; 4)$ & $F_v(4, 4; 5)$

> Historical task brief. A May 2026 paper lowered the first headline bound to 51. See [RESULTS.md](RESULTS.md) for the current literature check and the verified results.


## 1. Verified Literature Frontier (November 2026)
- **Calibration (`Target_Fv334_Le14`):** $F_v(3, 3; 4) = 14$ (Piwakowski–Radziszowski–Urbański 1999).
- **13-Year Open Record (`Target_Fv3334_Beat66`, `Le60`, `Le55`, `Le50`):**
  - Deng, Liang, Shao, and Xu (*Ars Combinatoria* 2013) proved **$F_v(3, 3, 3; 4) \le 66$** via cyclic/circulant graphs.
  - Finding ANY $K_4$-free simple graph $G$ on **$n \le 65$** vertices (and pushing as low as possible — `60`, `55`, `50`, ...) whose 3-vertex-colorings all contain a monochromatic triangle smashes a **13-year-old world record**!
- **16-Year Open Record (`Target_Fv445_Beat23`, `Le22`, `Le21`, `Le20`):**
  - Xu, Luo, and Shao (*Electron. J. Combin.* 2010) proved **$F_v(4, 4; 5) \le 23$** (improving Nenov 2004's `35`), with known lower bound $F_v(4, 4; 5) \ge 19$ (Bikov–Nenov).
  - Finding ANY $K_5$-free simple graph $G$ on **$n \le 22$** (or `21`, `20`, `19`) vertices whose 2-vertex-colorings all contain a monochromatic $K_4$ smashes a **16-year-old world record**!

## 2. Why We Have a Huge Advantage (C++20 + CaDiCaL + Lean 4 Kernel Certificates)
Unlike Edge Folkman $F_e(3,3;4)$ (which has 42,000+ edges), **Vertex Folkman** colorings act ONLY on the **$n$ vertices**:
- For $F_v(4, 4; 5)$ on **$n \le 22$ vertices**, a 2-coloring SAT instance has **ONLY 22 Boolean variables** (`CaDiCaL` solves it in **microseconds**!).
- For $F_v(3, 3, 3; 4)$ on **$n \le 65$ vertices**, a 3-coloring SAT instance has **ONLY $\le 195$ Boolean variables** (`CaDiCaL` solves it in **milliseconds**!).

### Attack Playbook
1. **First verify the baseline literature check** (also search if any 2014–2026 paper improved `66` for $F_v(3,3,3;4)$ or `23` for $F_v(4,4;5)$ — be 100% honest on exact published records!).
2. **Search Strategy for $F_v(4, 4; 5) \le 22$ (22, 21, 20 vertices):**
   - Start from maximal $K_5$-free graphs on $n = 22, 21, 20$ vertices (e.g., punctured $R(4,4)$-related graphs, circulants, Cayley graphs, joins/glues of $K_4$-free graphs, and **MaxSAT / tabu / simulated annealing / evolutionary C++20 search** maximizing the number of $K_4$'s / minimizing the number of avoiding 2-colorings, calling an embedded ultra-fast bitmask 2-coloring solver or `CaDiCaL`!).
   - Notice: a $K_5$-free graph on 22 vertices arrows $K_4$ in 2 colors iff it CANNOT be partitioned into two $K_4$-free induced subgraphs! With only 22 vertices, testing an exact 2-partition takes `< 50 microseconds` in C++20 bitmask backtracking! You can test **MILLIONS** of $K_5$-free local-search mutations on 22, 21, 20 vertices in minutes!
   - Also check whether **UNSAT / exhaustive SAT** can raise the lower bound on $F_v(4,4;5)$ if `22` is tight, OR smash `23 → 22 / 21 / 20`!
3. **Search Strategy for $F_v(3, 3, 3; 4) \le 65$ (65 down to $\le 55$ or $\le 50$!):**
   - Start from:
     (a) **Generalized Cayley & non-abelian / multi-circulant / block-circulant** $K_4$-free graphs (Deng et al. 2013 ONLY searched simple cyclic circulants on 66 vertices!).
     (b) **Puncturing + edge-re-saturating** maximal $K_4$-free graphs (start from known 66-vertex or larger $K_4$-free arrowing graphs, delete vertices one by one, and greedily / via SA add maximal $K_4$-free edges while checking 3-colorability with `CaDiCaL` / fast C++20 3-coloring bitmask solver!).
     (c) **Blowups / lexicographic / Mycielski / join-and-prune / Ramsey-$(3, k)$ graphs** (remember $R(3, 9) = 36$, $R(3, 8) = 28$, $R(3, 7) = 23$, Greenwood–Gleason $K_4$-free graphs, $G_{127}$ punctured down to 50–65 vertices!).
     - **HOT TIP:** Puncturing **Exoo's $G_{127}$** (127-vertex $K_4$-free cubic-residue graph!) or **Paley/circulant $K_4$-free graphs** down to 50–65 vertices + adding maximal $K_4$-free edges is a classic goldmine for $F_v(3,3,3;4)$!
4. **100% Pure-Stdlib Lean 4.34.0 Kernel Verification (ZERO `native_decide`!):**
   - For any winning $K_4$-free graph on $n \le 65$ vertices (or $K_5$-free graph on $n \le 22$ vertices):
     - **`IsK4Free` / `IsK5Free`:** Fast bitmask adjacency check verified via `decide +kernel` (for $n \le 65$, `UInt64` / `Nat` bitmask neighbor intersection checks all edges + common neighbors in milliseconds!).
     - **`VertexArrows3Triangles` / `VertexArrows2K4`:** Formalize a tiny (~50-line!) **verified RUP/LRAT or DPLL/unit-propagation refutation checker** in pure stdlib Lean 4! Extract a compact symmetry-broken proof tree (fixing one triangle's or clique's colors w.l.o.g. + unit propagation on triangles/$K_4$'s!) from `CaDiCaL` or a dedicated C++20 proof-tree minimizer, and kernel-check it in seconds with `decide +kernel`!
     - Also prove calibration `Target_Fv334_Le14` (`F_v(3,3;4) ≤ 14`) right at the start to validate the entire Lean verifier pipeline end-to-end!

## 3. Strict Verification Rules
- NEVER modify `lean/VertexFolkman/Defs.lean` or `lean/VertexFolkman/Targets.lean`.
- Pure stdlib Lean 4.34.0 ONLY. Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `Lean.ofReduceBool`, `Lean.trustCompiler`.
- Audit all declarations in `Verify.lean` against `[propext, Classical.choice, Quot.sound]` and pass `lake build && lake env lean Verify.lean && lake env leanchecker VertexFolkman.Solution`.
