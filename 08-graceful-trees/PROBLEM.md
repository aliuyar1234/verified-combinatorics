# 08 — The Graceful Tree Conjecture (Rosa, 1967) & Bermond's Lobster Conjecture (1979)

- **Status (Nov 28, 2026):** **OPEN** — one of the most iconic 59-year-old conjectures in graph theory.
- **Origin:** A. Rosa (1967) / G. Ringel (1964) / A. Kotzig (1967); J.-C. Bermond (1979) for lobsters.
- **Verified Open Frontiers (as of Nov 28, 2026):**
  1. **Trees with $\le 5$ leaves:** $\le 4$ leaves was proved by **Huang–Kotzig–Rosa (1982)** — **44 years ago!** All trees with **$\le 5$ leaves** remain **OPEN**! Panpa, Imnang and Wasuanankul proved the five-legged spider case in 2025. [Theorem 3.4](https://doi.org/10.1155/jama/5826777)
  2. **Lobsters of maximum degree $\Delta \le 4$ (and ALL lobsters — Bermond's 1979 Conjecture):** Subcubic lobsters ($\Delta \le 3$) were recently proved graceful via finite-state automata / block-joining rules formalized in Lean; **lobsters with $\Delta \le 4$** and **general lobsters** remain **OPEN**!
  3. **Trees of diameter $\le 6$:** Diameter $\le 5$ was proved by **Hrnčiar & Haviar (2001)** — **25 years ago!** **Diameter 6** remains **OPEN**!
  4. **Full Graceful Tree Conjecture:** Every finite tree admits a graceful labeling — **OPEN** (computationally verified up to ~35 vertices).
- **Lean 4 Fit:** **10/10** — Pure finite combinatorics on `FinTree n` (`Fin n → Nat`), standalone Lean 4.34.0 compiles in ~2 seconds!

---

## 1. Exact Mathematical Statement

> **Graceful Tree Conjecture (Rosa, 1967):**
> Every finite tree $T$ on $n \ge 1$ vertices admits a bijection $f : V(T) \to \{0, 1, \dots, n-1\}$ such that the induced edge weights $|f(u) - f(v)|$ for $\{u, v\} \in E(T)$ are pairwise distinct (hence form $\{1, 2, \dots, n-1\}$).

---

## 2. Multi-Tiered Landmark Targets (in `lean/GracefulTrees/Targets.lean`)

1. **`Target_FiveLeafTrees` (44-year-old record breaker!):** Every tree on $n \ge 1$ vertices with at most **5 leaves** is graceful (beating Huang–Kotzig–Rosa 1982, $\le 4$ leaves!).
   - Formalization of a published result: **`Target_FiveLegSpiders`** — every 5-legged spider (arbitrary leg lengths $\ell_1, \dots, \ell_5$) is graceful!
   - Note: Every 5-leaf tree has ONLY 3 possible reduced topologies: (a) 5-legged spider, (b) double-branch tree `(deg 4, deg 3)` joined by a path, (c) triple-branch tree `(deg 3, deg 3, deg 3)` in a path!
2. **`Target_MaxDegFourLobsters` (Beats the 2026 subcubic $\Delta \le 3$ Lean proof!):** Every **lobster** with maximum degree $\Delta(T) \le 4$ is graceful!
   - Stretch goal: **`Target_AllLobsters`** (**Bermond's 1979 Conjecture** — EVERY lobster is graceful!).
3. **`Target_DiameterSixTrees` (25-year-old record breaker!):** Every tree of diameter $\le 6$ is graceful (beating Hrnčiar–Haviar 2001, diameter $\le 5$!).
4. **Tier 0 (Historic Grand Slam):** **`Target_GracefulTreeConjecture`** — EVERY finite tree is graceful (or find a counterexample)!
