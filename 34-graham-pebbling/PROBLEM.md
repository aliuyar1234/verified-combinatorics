# Graham's Pebbling Conjecture (1989 — 37 Years Open) & Exact Lemke Square $\pi(L \square L) = 64$

## Problem Statement

On a connected finite simple graph $G$, a **pebbling move** removes $2$ pebbles from a vertex $u$ and adds $1$ pebble to an adjacent vertex $v$. The **pebbling number** $\pi(G)$ is the minimum integer $p$ such that from every placement of $p$ pebbles on $V(G)$, one can place at least $1$ pebble on any chosen target root $r$.

**Graham's Pebbling Conjecture (1989 — 37 years open as of November 2026):**
For all finite nonempty connected simple graphs $G$ and $H$,
$$\pi(G \square H) \le \pi(G)\,\pi(H).$$

### Why This Is a Prime `OPEN → SOLVED / DISPROVED` Moonshot
- Graham's Conjecture is known whenever at least one factor has the **2-pebbling property** (Chung 1989).
- The **smallest graphs failing the 2-pebbling property** are the **8-vertex Class-0 Lemke graphs** ($L_1, L_2, L_3$, each with $\pi(L_i) = 8$ and diameter $3$).
- **The 35-Year-Old Flagship Test Case (`L □ L`, 64 vertices):**
  - Diameter $6 \implies \pi(L \square L) \ge 2^6 = 64$.
  - Graham's Conjecture predicts $\pi(L \square L) = 64$.
  - Best published upper bounds (Kenter; Flocco–Pulaj–Yerger *DAM* 2024; Yang–Yerger–Zhou *JCO* 2025): **85 / 96** overall, **68** for a single root $(v_4, v_4)$!
- **Two Historic Killshots:**
  1. **DISPROOF (`¬ Target_GrahamPebbling`):** Find ONE pair of connected non-2-pebbling graphs $(G, H)$ (testing $L_i \square L_j$ AND broader 8–14 vertex Lemke-type / large-2-pebbling-deficit graphs via Rust/ILP/SAT/simulated annealing!) where $\pi(G \square H) > \pi(G)\pi(H)$, and verify the unsolvable configuration in Lean 4! **Flips a 37-year-old famous conjecture to `DISPROVED` forever!**
  2. **EXACT PROOF (`Target_GrahamPebbling_Class0_Order8` / `π(L □ L) = 64`):** Settle the 35-year-old Lemke square (and all Class-0 order-8 products!) exactly at **64** across ALL 64 roots via **branch-and-bound + non-tree / fiber / covering weight-function LP duals** verified 100% in Lean 4!

## Frozen Files & Verification Rules
- **NEVER modify** [`lean/GrahamPebbling/Defs.lean`](lean/GrahamPebbling/Defs.lean) or [`lean/GrahamPebbling/Targets.lean`](lean/GrahamPebbling/Targets.lean).
- Pure Lean 4.34.0, 100% `sorry`-free, zero `admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, `[propext, Classical.choice, Quot.sound]` only, verified via `lake build && lake env lean GrahamPebbling/Verify.lean && lake env leanchecker GrahamPebbling.Solution`.
