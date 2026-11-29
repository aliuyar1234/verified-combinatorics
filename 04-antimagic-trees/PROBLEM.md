# 04 — Antimagic & Edge-Graceful Trees Beyond Meng (Aug 2026)

- **Status (Nov 28, 2026):** **OPEN** — direct follow-up to the **3-month-old arXiv paper** by Lingsen Meng, *"Trees of odd order with at most two vertices of degree two are edge-graceful"* ([`ref/edge_graceful_trees.tex`](/Users/user/Developer/math/04-antimagic-trees/ref/edge_graceful_trees.tex), arXiv:2608.23881v1, Aug 24, 2026, 7 pages + ancillary scripts in `ref/anc/`).
- **Lean 4 Fit:** **10/10** — Pure finite trees on `Fin n`, `Nat` / modular arithmetic (`ZMod n`), Langford sequences, and zero-sum block partitions; standalone Lean 4.34.0 builds in ~2 seconds!

---

## 1. Exact State of the Art (as of Nov 2026)

* **Hartsfield–Ringel Conjecture (1990):** Every tree $T$ with $|V(T)| \ge 3$ is **antimagic** (admits a bijection $f : E(T) \to \{1, \dots, n-1\}$ with pairwise distinct vertex sums $f^+(v) = \sum_{e \ni v} f(e)$).
* **Lee's Conjecture (1989):** Every tree $T$ of **odd** order $n$ is **edge-graceful** (admits a bijection $f : E(T) \to \{1, \dots, n-1\}$ with pairwise distinct vertex sums **modulo $n$**). Every edge-graceful graph is automatically antimagic.
* **Known results:**
  - **Kaplan, Lev, & Roditty (2009) / Liang, Wong, & Zhu (2014):** Every tree with **at most 1 vertex of degree 2** is antimagic (and for odd order, edge-graceful).
  - **Lingsen Meng (Aug 24, 2026, arXiv:2608.23881v1):** Every tree of **odd order** with **at most 2 vertices of degree 2** is edge-graceful (hence antimagic), via rooted zero-sum block partitions + a small explicit gadget + perfect/hooked Langford sequences (not formalized in Lean 4).
* **COMPLETELY OPEN AS OF TODAY:**
  1. **Target 1 (`Target_AllTrees_AtMostTwoDeg2` — Hartsfield–Ringel 1990):** Every tree of **ANY order (odd AND even, $n \ge 3$)** with **at most 2 vertices of degree 2** is **antimagic**! *(Meng Aug 2026 only covers odd order because even-order trees can never be edge-graceful!)*
  2. **Target 2 (`Target_OddTrees_AtMostThreeDeg2` — Lee's 1989 Conjecture):** Every tree of **odd order** with **at most 3 vertices of degree 2** is **edge-graceful** (hence antimagic)! *(Directly beats Meng Aug 2026 from $\le 2$ to $\le 3$!)*
  3. **Target 3 (`Target_OddTrees_AtMostKDeg2` / `Target_AllTrees_AtMostThreeDeg2`):** Even broader degree-2 bounds (e.g., all trees with $\le 3$ degree-2 vertices are antimagic, or odd-order trees with $\le k$ degree-2 vertices are edge-graceful, or general Lee's / Antimagic Trees Conjecture!).

---

## 2. Key Structural Connection

Notice how Targets 1 and 2 reinforce each other:
- Take an **even-order** tree $T$ ($n \ge 4$ even) with at most 2 vertices of degree 2, and delete a leaf $u$ adjacent to $w$ to get an **odd-order** tree $T' = T - u$.
  - If $\deg_T(w) \ne 3$, then $T'$ has **$\le 2$** vertices of degree 2!
  - If $\deg_T(w) = 3$, then $T'$ has **$\le 3$** vertices of degree 2!
- Combining Meng's rooted zero-sum partition + gadget + Langford-sequence machinery (`ref/edge_graceful_trees.tex`) with leaf-extension / $\mathbb{Z}_{n-1}$-labeling (or Liang–Wong–Zhu's even-order reduction) directly attacks BOTH `Target_AllTrees_AtMostTwoDeg2` AND `Target_OddTrees_AtMostThreeDeg2` — and formalizing it in Lean 4 produces an indisputable, machine-checked paper!

---

## 3. Target Venues

* *Journal of Graph Theory*, *Discrete Mathematics*, *Electronic Journal of Combinatorics*, *European Journal of Combinatorics*.
