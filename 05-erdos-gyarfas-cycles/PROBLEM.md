# 05 — The Erdős–Gyárfás Conjecture (Cycles of Length $2^k$)

- **Status (Nov 2026):** **OPEN** (1995 conjecture by Paul Erdős and András Gyárfás; listed on `erdosproblems.com` / `formal-conjectures`).
- **Lean 4 Fit:** **8/10** — Clean statement over finite `SimpleGraph`: minimum degree $\ge 3$ implies existence of a simple cycle of length $2^k$ ($k \ge 2$).

---

## 1. Exact Mathematical Statement

> **Conjecture (Erdős–Gyárfás, 1995):** Every finite simple graph $G$ with minimum degree $\delta(G) \ge 3$ contains a simple cycle of length $2^k$ for some integer $k \ge 2$ (i.e., length $4, 8, 16, 32, \dots$).

### Known Results (up to 2026)
- Verified computationally for all cubic graphs up to $n = 30$ (and general graphs up to ~$n \approx 18$–$22$ depending on edge constraints; Markström 2004 / recent SMS searches).
- Proved for restricted families: $K_{1,m}$-free graphs (partially), $P_8$-free / $P_{10}$-free graphs, diameter-2 graphs, planar graphs of specific girth/degree regimes, and claw-free cubic graphs.
- Notably, even **planar 3-regular** (cubic) graphs remain open in general (only verified up to moderate sizes)!

---

## 2. Attack Plan

1. **Track A (Counterexample via SAT Modulo Symmetries):** Encode $\{C_4, C_8, C_{16}, C_{32}\}$-free cubic graphs on $n = 32, 34, 36, \dots$ vertices with symmetry-breaking / girth-5+ constraints (or snark / fullerene / Cayley families). Any single valid graph verified in Lean 4 resolves the conjecture with a $100+ prize-tier breakthrough!
2. **Track B (Structural Proof in Lean 4):** Formalize and prove the Erdős–Gyárfás property for a new structural graph class (e.g., an unexplored $H$-free family or bounded-treewidth / bounded-pathwidth / chordal-like extension).

---

## 3. Target Venues

* *Journal of Graph Theory*, *Combinatorica*, *Journal of Combinatorial Theory, Series B*, *SAT / Formal Methods* venues (if SMS+Lean certified).
