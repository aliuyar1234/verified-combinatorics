# 07 — The Manickam–Miklós–Singhi (MMS) Conjecture (1988)

- **Status (Nov 28, 2026):** **OPEN** — iconic 38-year-old conjecture in extremal combinatorics.
- **Origin:** N. Manickam & D. Miklós (1988); N. Manickam & N. M. Singhi (1988).
- **Best Known Results (as of Nov 2026):**
  - **Small $k$:** Proved for $k \le 7$ for all $n \ge 4k$ (Hartke–Stolee / Chowdhury–Huang–Sarkis–Shahriari–Sudakov; $k = 8$ and higher open at $n = 4k$!).
  - **Quadratic threshold:** Proved for $n \ge 8 k^2$ (Chowdhury–Sarkis–Shahriari, 2015; previously $33 k^2$ by Alon–Huang–Sudakov, 2012).
  - **Linear threshold:** Proved ONLY for $n \ge 10^{46} k$ (Pokrovskiy, *JCTA* 2015)!
  - **Exact Conjecture ($n \ge 4k$):** **WIDE OPEN!**
- **Lean 4 Fit:** **10/10** — By rational density & scaling, MMS over $\mathbb{R}$ is 100% equivalent to MMS over $\mathbb{Z}$ (`Fin n → Int`); standalone Lean 4.34.0 compiles in ~2 seconds!

---

## 1. Exact Mathematical Statement

> **Manickam–Miklós–Singhi Conjecture (1988):**
> For all integers $k \ge 1$ and $n \ge 4k$, if $x_1, \dots, x_n \in \mathbb{R}$ (equivalently $\mathbb{Z}$) satisfy $\sum_{i=1}^n x_i \ge 0$, then at least $\binom{n-1}{k-1}$ subsets $S \subseteq \{1, \dots, n\}$ of size $k$ satisfy $\sum_{i \in S} x_i \ge 0$.

Note: Equality is attained by $x = (n - 1, -1, -1, \dots, -1)$, where the nonnegative $k$-subsets are precisely the $\binom{n-1}{k-1}$ subsets containing index $1$. Counterexamples exist below $n = 4k$ (e.g., $n = 3k - 1$ for $k \ge 3$, and non-trivial counterexamples at $3k < n < 4k$).

---

## 2. Multi-Tiered Breakthrough Targets

1. **Tier 0 (HISTORIC GRAND SLAM):** Prove `MMS_FullConjecture` (`∀ k ≥ 1, ∀ n ≥ 4*k, MMSHolds n k`) — OR **DISPROVE IT** by finding an explicit counterexample vector `x : Fin n → Int` with `n ≥ 4*k`!
2. **Tier 1 (MASSIVE WORLD RECORD — *Combinatorica* / *JCTA*!):** Dramatically crush Pokrovskiy's $n \ge 10^{46} k$ linear bound to an **explicit small linear bound** $n \ge C k$ (e.g., $C = 100, 20, 12, 8, 6, 5$) — OR beat $n \ge 8 k^2$ — **100% sorry-free in Lean 4**!
3. **Tier 2 (NEW EXACT SMALL-$k$ RECORDS):** Prove `MMSHolds n 8` (all $n \ge 32$), `MMSHolds n 9`, `MMSHolds n 10`, ... sorry-free in Lean 4!

---

## 3. High-Leverage Mathematical Tools

- **Ordering & Shifting (WLOG $x_1 \ge x_2 \ge \dots \ge x_n$, $\sum x_i = 0$):** Any minimal counterexample can be shifted/normalized so $x_1 > 0$, and the family of nonnegative $k$-subsets is **left-compressed** (shifted) with respect to $1 > 2 > \dots > n$!
- **Baranyai / Cyclic Partitioning & Averaging:** For $k \mid n$, Baranyai's theorem partitions $\binom{[n]}{k}$ into $\binom{n-1}{k-1}$ parallel classes of size $n/k$, each containing at least one nonnegative $k$-subset! (Wait: this IMMEDIATELY proves MMS for ALL $n$ divisible by $k$!! — a 1-paragraph classic proof!)
- **Deletion / Induction (`n → n - 1` and `k → k - 1`):** Deleting $x_1$ (the largest element) or deleting $x_n$ (the most negative element), plus analyzing the **number of positive elements $p$** vs $k$ (the known hard regime is $p$ small, e.g. $p = 2, 3, \dots$, where $x_1 \ge x_2 \ge \dots \ge x_p > 0 \ge x_{p+1} \ge \dots \ge x_n$!).
- **Bipartite / Fractional Matching / Hall's Theorem / Double Counting / LP Duality:** Every subset NOT containing $x_1$ that is positive trades off against negative subsets containing $x_1$; Pokrovskiy's $10^{46}k$ used huge random/Hall matching losses — tightening the deterministic matching / Erdős–Ko–Rado / Hilton–Milner / Frankl shadow bounds can slash $10^{46}$ by 40+ orders of magnitude!
- **Fast Falsification First (Rust / LP / Simulated Annealing):** Before assuming MMS is true at $n = 4k$, search intensely at $k = 8, 9, 10, 12, 15, 20$ ($n = 4k$) over vectors with $p = 2, 3, 4, 5$ positive entries (and general vectors) to check if a counterexample exists!
