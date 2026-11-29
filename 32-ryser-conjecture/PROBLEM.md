# Ryser's Conjecture (1971): The 43-Year-Old Open Frontier $r = 6, \nu = 1$ (and Global Counterexample Hunt)

## Problem Statement

**Ryser's Conjecture (1971 — 55 years open):** For every finite $r$-partite $r$-uniform hypergraph $\mathcal{H}$,
$$\tau(\mathcal{H}) \le (r - 1)\,\nu(\mathcal{H}),$$
where $\tau(\mathcal{H})$ is the minimum transversal (vertex cover) size and $\nu(\mathcal{H})$ is the maximum matching size.

### The Intersecting Frontier ($\nu = 1$): 43 Years Open at $r = 6$!
By **Gyárfás's Equivalence (1977)**, the intersecting case $\nu(\mathcal{H}) = 1$ ($\tau(\mathcal{H}) \le r - 1$) is **100% equivalent** to:

> **In every $r$-edge-coloring of any complete graph $K_n$, the vertices can be covered by at most $r - 1$ monochromatic connected components.**

Status as of **November 2026**:
- **$r = 2$:** $\tau \le 1$ (Erdős–Rado / trivial).
- **$r = 3$:** $\tau \le 2$ (Gyárfás 1977; general $\nu$ by Aharoni 2001).
- **$r = 4, \nu = 1$:** $\tau \le 3$ (Gyárfás 1977; $r=4, \nu=2$ resolved Sept 2026; **$r=4, \nu=3$ OPEN!**).
- **$r = 5, \nu = 1$:** $\tau \le 4$ (Tuza 1983 — **43 years ago!**).
- **$r = 6, \nu = 1$:** **OPEN FOR 43 YEARS!** (Only the *linear* 1-intersecting special case was proved up to $r \le 9$ by Francetić–Herke–McKay–Wanless 2017; unrestricted intersecting 6-partite hypergraphs remain wide open!).
- **$r = 7, \nu = 1$:** **OPEN** — and the **first non-prime-power order** ($q = r - 1 = 6$, where no projective plane $PG(2,6)$ exists!), making it both a major open case AND a prime hunting ground for a global counterexample to Ryser's Conjecture!

## Why This Is Uniquely Attackable by Forcing Trees + SAT + Lean 4
Every counterexample $\mathcal{H}$ to `Target_Ryser_r6_nu1` ($\tau(\mathcal{H}) \ge 6$, $\nu = 1$) satisfies the universal existential-forcing axiom:
$$\forall S \subseteq V(\mathcal{H}),\; |S| \le 5 \implies \exists e \in \mathcal{H},\; e \cap S = \emptyset \;\land\; \forall e' \in \mathcal{H},\; e \cap e' \ne \emptyset.$$
- **Proof side:** A finite symmetry-broken forcing tree (guided by SAT/CDCL, fractional-transversal LP pruning, and Tuza's $r=5$ inductive reductions) closing every branch yields an **unconditional, finite, kernel-checkable Lean 4 proof** of `Target_Ryser_r6_nu1` & `Target_Gyarfas_r6` for hypergraphs and complete graphs of **ALL finite sizes**!
- **Disproof side:** Finding a single finite intersecting $r$-partite hypergraph with $\tau \ge r$ (at $r = 6, 7, 8, \dots$) or a 4-partite hypergraph with $\nu \le 3, \tau \ge 10$ yields a **100% formal Lean 4 refutation of Ryser's 55-year-old Conjecture**!

## Frozen Files & Verification Rules
- **NEVER modify** [`lean/RyserConjecture/Defs.lean`](lean/RyserConjecture/Defs.lean) or [`lean/RyserConjecture/Targets.lean`](lean/RyserConjecture/Targets.lean).
- Pure Lean 4.34.0, 100% `sorry`-free, zero `admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, `[propext, Classical.choice, Quot.sound]` only, verified via `lake build && lake env lean RyserConjecture/Verify.lean && lake env leanchecker RyserConjecture.Solution`.
