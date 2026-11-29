# Gyárfás–Lehel Tree Packing Conjecture (1976 — 50 Years Open, Erdős Problem #743!)

## Problem Statement

Proposed by András Gyárfás (1976) and Gyárfás–Lehel (1978) and tracked as **Erdős Problem #743**:

> Every sequence of finite trees $T_1, T_2, \dots, T_n$ (where $T_k$ has $k$ vertices and $k - 1$ edges) packs edge-disjointly into the complete graph $K_n$.

Since $\sum_{k=1}^n (k - 1) = \binom{n}{2} = |E(K_n)|$, any valid packing is an exact edge decomposition of $K_n$.

## Exact Frontier (Verified November 2026)

* **Exact small orders:** Fishburn (1983) proved $n \le 9$ via half-complete graphs $H_n$ and universally recursive families $U_n$; subsequent computer checks verified up to $n \le 11$ (never formalized in Lean 4!).
  * **$n = 12, 13, 14, \dots$ ARE OPEN ALL-TIME WORLD RECORDS!**
* **Infinite families (ALL $n \ge 1$):**
  * Known: paths and stars (Gyárfás–Lehel 1978), all-but-2-stars (Gyárfás–Lehel 1978), diameter $\le 3$ / double stars (Hobbs–Bourgeois–Kasiraj 1987), asymptotic/linear-fraction or bounded-degree for huge $n \ge n_0$ (Joos–Kim–Kühn–Osthus; Janzer–Montgomery 2024/2026).
  * **OPEN INFINITE FAMILIES FOR ALL $n$:** All **caterpillars** (`Target_TPC_Caterpillars`), all trees of **diameter $\le 4$** (`Target_TPC_Diam4`), all trees of **max degree $\le 3$** (`Target_TPC_MaxDeg3`), all trees with **$\le L$ leaves** (`Target_TPC_MaxLeaves L`), and the **full conjecture** (`Target_TPC_All`)!

## Dual Breakthrough Blueprint (Exact World Records $n \ge 12$ + Infinite Families in Lean 4!)

1. **Generalized Fishburn Universally Recursive Families $\mathcal{F}_k$ (Smashing $n = 11 \to 12, 13, 14+$!):**
   - Split $K_n = G_n \sqcup G_{n-1}$ into two half-complete-sized graphs (`G_k` has $\lfloor k^2/4 \rfloor$ edges: odd sizes `1, 3, 5, ...` in one half, even sizes `2, 4, 6, ...` in the other!).
   - Instead of requiring Fishburn's single graph $H_k$ to satisfy $H_k = T_k \oplus H_{k-2}$ for every tree $T_k$ (which hits a single exception at $k = 10$!), search in C++20 for a **tiny finite universally recursive family $\mathcal{F}_k$** (say $1$ to $20$ graphs of order $k$ with $\lfloor k^2/4 \rfloor$ edges!) such that for EVERY $G \in \mathcal{F}_k$ and EVERY unlabeled tree $T_k$ on $k$ vertices (only $106$ trees at $k=10$, $235$ at $k=11$, $551$ at $k=12$, $1{,}301$ at $k=13$, $3{,}159$ at $k=14$!), $G$ embeds $T_k$ leaving a graph isomorphic to some $G' \in \mathcal{F}_{k-2}$!
   - A tiny closed family $\mathcal{F}_2, \dots, \mathcal{F}_N$ proves `Target_TPC_Order n` for **ALL $n \le N$** using ONLY **$\sum |\mathcal{F}_k| \cdot t(k)$** single-tree embeddings (thousands instead of $10^{15}$!) — directly kernel-verifiable in Lean 4.34.0!
2. **All-$n$ Infinite-Family Breakthroughs (`Target_TPC_Caterpillars`, `Target_TPC_Diam4`, `Target_TPC_MaxLeaves`, `Target_TPC_MaxDeg3`, `Target_TPC_All`):**
   - Investigate whether a **parametric closed family** $\mathcal{F}_k$ (e.g., $H_k$ + small controlled edge swaps!) packs ALL caterpillars, ALL diameter-$\le 4$ trees, ALL bounded-leaf trees, or ALL trees for **EVERY $n \ge 1$** constructively in Lean 4!
