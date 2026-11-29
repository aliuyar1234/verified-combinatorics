# Research Brief: Ramsey Multiplicity of $K_4$ & $K_5$ (Erdős 1962 — 64 Years Open)

## 1. Exact Verified Literature Frontier (November 2026)
- **Erdős (1962):** Conjectured $c_t = 2^{1 - \binom{t}{2}}$ (achieved by uniformly random 2-edge-colorings: $1/32 = 0.03125$ for $K_4$, $1/512 = 0.001953125$ for $K_5$).
- **Thomason (1989, 1997):** Disproved Erdős for all $t \ge 4$, reaching $c_4 < 0.030291$ and $c_5 < 0.001720$.
- **Even-Zohar & Linial (2015):** Improved $c_4 < 0.030285$ via an iterated blow-up hidden in Thomason's graph.
- **Parczyk–Pokutta–Spiegel–Szabó (*Found. Comput. Math.* 2025, `arXiv:2206.04036`):** Current ALL-TIME WORLD RECORDS:
  - **$c_4 \le 4{,}551{,}721 \cdot 2^{-24} \cdot 3^{-2} = 4{,}551{,}721 / 150{,}994{,}944 \approx 0.0301448569959$** (`Target_Beat_Parczyk2025_K4`), from a **simple balanced blow-up** $C[m]$ of an unweighted 0/1 Cayley graph on **768 vertices** ($\mathbb{Z}_3 \times \mathbb{Z}_2^8$, with lower bound $c_4 > 0.0296$ by Grzesik–Lee–Lidický–Volec).
  - **$c_5 \le 2{,}320{,}651 \cdot 2^{-24} \cdot 3^{-4} = 2{,}320{,}651 / 1{,}358{,}954{,}496 \approx 0.0017076738182$** (`Target_Beat_Parczyk2025_K5`), from a simple balanced blow-up of a **192-vertex** Cayley graph (with lower bound $c_5 > 0.001524$).

## 2. Why We Can Smash BOTH Records & Kernel-Verify 100% in Lean 4!
Parczyk et al. ONLY searched **simple (non-iterated!) balanced blow-ups $C[m]$** of **unweighted 0/1 Cayley graphs** (up to 768 vertices for $c_4$ and ONLY 192 vertices for $c_5$!), where all edges inside each blow-up part are forced to a single color (all-blue)!

We have **FOUR** massive untouched levers in C++20:
1. **Iterated Blow-ups & Random-Diagonal Blow-ups ($P_{ii} \in [0, 1]$):**
   - For ANY finite 2-colored graph $G$ on $m$ vertices (or weighted step graphon $(w, P)$ with $w_i \in \mathbb{Q}_{\ge 0}$, $\sum w_i = 1$, and symmetric edge probabilities $P_{ij} \in [0, 1] \cap \mathbb{Q}$, INCLUDING $P_{ii} \in [0, 1]$ inside parts!):
     - Sampling each vertex $v \in \mathrm{Fin}\ n$ independently into part $i$ with probability $w_i$ and coloring each pair $\{u, v\}$ Red independently with probability $P_{X_u, X_v}$ gives an **EXACT FINITE-$n$ EXPECTATION** (ZERO $O(1/n)$ error!) equal to
       $$F_t(w, P) = \sum_{i_1,\dots,i_t \in \mathrm{Fin}\ m} w_{i_1} \cdots w_{i_t} \left( \prod_{a<b} P_{i_a, i_b} + \prod_{a<b} (1 - P_{i_a, i_b}) \right).$$
     - Even stronger: **iterating** a balanced blow-up (recursively placing a copy of $G$ inside each part, or using a 2-level nested template $G_1$ outside and $G_2$ inside!) replaces the $P_{ii} \in \{0, 1\}$ diagonal penalty with a strictly smaller diagonal density!
2. **Much Larger & Richer Cayley Groups (for BOTH $c_4$ and $c_5$!):**
   - For $c_5$, Parczyk et al. stopped at ONLY **192 vertices**! Testing order `256, 288, 384, 432, 512, 576, 768, 864, 1024, 1152, 1536` Cayley graphs (abelian & non-abelian, e.g., $\mathbb{Z}_3 \times \mathbb{Z}_2^k$, $\mathbb{Z}_3^2 \times \mathbb{Z}_2^k$, $\mathbb{Z}_2^k$, $\mathbb{Z}_5 \times \mathbb{Z}_2^k$, $\mathbb{Z}_3^3 \times \mathbb{Z}_2^k$, product/circulant groups) with multi-threaded C++20 Tabu Search + Simulated Annealing + incremental delta evaluation can smash $c_5$ AND $c_4$!
3. **Continuous Step Graphon & Non-Uniform Weight Optimization (`w_i`, `p_{ij}`):**
   - Starting from the best Cayley / Paley / product / iterated templates, optimize continuous weights $w_i$ and edge probabilities $p_{ij} \in [0, 1]$ (including diagonal $p_{ii}$!) via L-BFGS / Frank–Wolfe / coordinate descent, then round to clean exact rationals!
4. **Blazing-Fast Pure-Stdlib Lean 4.34.0 Proof Architecture:**
   - **Step 1 (General Averaging / Blowup Lemma in Pure `Nat`):**
     - Prove in pure stdlib Lean 4 (ZERO `Real`, ZERO Mathlib!) that:
       - Any **deterministic** balanced blow-up of a finite 2-colored graph $G$ on $m$ vertices (with either all-blue diagonal, all-red diagonal, OR iterated blow-up!) satisfies `RamseyMultUpper4 p q` / `RamseyMultUpper5 p q` with exact rational density!
       - AND/OR any **weighted finite step graphon** $(w, P)$ (rational weights & edge probabilities!) satisfies `RamseyMultUpper4 p q` / `RamseyMultUpper5 p q` via the exact finite first-moment averaging principle over a finite probability space (`Fin D → Fin m` and edge coin flips)!
   - **Step 2 (Vertex-Transitive Cayley Speedup in Lean 4):**
     - For a Cayley graph on group $\Gamma$ of order $m$ (even $m = 1024$ or $1536$!), translation symmetry proves `monoK4(G) = m * monoK3_at_0(G) / 4` (and similarly for $K_5$ and blow-up multiplicity terms `(2,1,1)`, `(2,2)`, `(3,1)` — ONLY checking vertex `0`!) so the exact integer clique counts are verified inside Lean's kernel in seconds with ZERO `native_decide`!

## 3. Strict Verification Rules
- NEVER modify `lean/RamseyMult/Defs.lean` or `lean/RamseyMult/Targets.lean`.
- Pure stdlib Lean 4.34.0 ONLY. Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `Lean.ofReduceBool`, `Lean.trustCompiler`.
- Audit all declarations in `Verify.lean` against `[propext, Classical.choice, Quot.sound]` and pass `lake build && lake env lean Verify.lean && lake env leanchecker RamseyMult.Solution`.
