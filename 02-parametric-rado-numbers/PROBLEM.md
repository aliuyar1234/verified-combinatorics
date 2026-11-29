# 02 — 3-Colour Parametric Rado Numbers: Ahmed–Zaman–Bright Conjectures 1.1 & 1.2 (2025)

- **Status (Nov 2026):** **OPEN** (published in SC-Square Workshop 2025 / arXiv:2505.12085v3, Oct 2025; lower bounds partially proved via Python/Z3 `AutoCase`, **upper bounds completely open**, and general lower bound for Conjecture 1.2 completely open!).
- **Primary Reference (saved locally):** [`ref/arxiv.tex`](/Users/user/Developer/math/02-parametric-rado-numbers/ref/arxiv.tex), [`ref/table1.tex`](/Users/user/Developer/math/02-parametric-rado-numbers/ref/table1.tex), [`ref/table2.tex`](/Users/user/Developer/math/02-parametric-rado-numbers/ref/table2.tex) — Tanbir Ahmed, Lamina Zaman, and Curtis Bright, *"Symbolic Sets for Proving Bounds on Rado Numbers"*, arXiv:2505.12085v3 (Oct 2025).
- **Lean 4 Fit:** **10/10** — Pure `Nat` and `Fin 3` (`omega`, `decide`, `grind`); standalone Lean 4.34.0 builds in < 1 second.

---

## 1. Exact Definitions (Verified Verbatim from `ref/arxiv.tex`)

For positive integers $a, b, c$ and a positive integer $n$, a **3-colouring** of $[1, n] = \{1, 2, \dots, n\}$ is a map $\chi : [1, n] \to \{0, 1, 2\}$.
A **monochromatic solution** to $ax + by = cz$ in $[1, n]$ is a triple $(x, y, z) \in [1, n]^3$ (not required to be distinct!) such that:
$$a x + b y = c z \quad \text{and} \quad \chi(x) = \chi(y) = \chi(z).$$
The **3-colour Rado number** $R_3(ax + by = cz)$ is the **least positive integer $n$** such that every 3-colouring of $[1, n]$ contains a monochromatic solution (equivalently: every 3-colouring of $[1, n]$ has a monochromatic solution AND there exists a 3-colouring of $[1, n-1]$ with NO monochromatic solution).

---

## 2. The Two Published Open Conjectures (Ahmed–Zaman–Bright, 2025)

### Conjecture 1.1 (`conj-abb` — Equation $ax + by = bz$)
> For coprime positive integers $a, b$ with $a > b \ge 3$ and $a^2 + a + b > b^2 + ba$:
> $$R_3(ax + by = bz) = a^3 + a^2 + (2b + 1)a + 1.$$

- **What Ahmed–Zaman–Bright proved:** ONLY the **lower bound** $R_3(ax + by = bz) \ge a^3 + a^2 + (2b+1)a + 1$ (Theorem 1.3, verified via Python/Z3 `AutoCase`, not in Lean 4; written proof in Appendix Section `pr:lb-abb` of `ref/arxiv.tex`).
- **Computational verification in paper:** Exact values confirmed by SAT for $1 \le b \le 15$, $1 \le a \le 30$ (see `ref/table1.tex`).
- **What is OPEN:**
  1. **The upper bound** $R_3(ax + by = bz) \le a^3 + a^2 + (2b + 1)a + 1$ (for ALL coprime $a > b \ge 3$ with $a^2+a+b > b^2+ba$), OR a counterexample 3-colouring for larger $(a, b)$!
  2. Notice also `ref/arxiv.tex` Observation 2.1 shows $b = 2, a \ge 7$ (odd $a$) also follows $a^3 + a^2 + 5a + 1$!
- **Key algebraic reformulation:** Since $\gcd(a, b) = 1$, $ax + by = bz \iff ax = b(z - y) \iff$
  $$x = b u, \qquad z = y + a u \qquad (u \ge 1,\; y \ge 1).$$
  Thus a monochromatic solution is a triple $(b u,\; y,\; y + a u)$ of the same colour! Compare with Chang–De Loera–Wesley (2022) for $b = 1$: $R_3(x + y = z \text{ shifted } / ax+y=z) = a^3 + 5a^2 + 7a + 1$.

### Conjecture 1.2 (`conj-aab-odd` — Equation $ax + ay = bz$)
> For coprime positive integers $a, b$ with $a$ odd and $3 \le a < b \le 2a - 1$:
> $$R_3(ax + ay = bz) = a^3 b.$$

- **What Ahmed–Zaman–Bright proved:** ONLY the **lower bound** for the 1-parameter slice $b = a + 1$ ($a \ge 7$ odd): $R_3(ax + ay = (a+1)z) \ge a^3(a+1)$ (Theorem 1.4, written proof in Appendix Section `pr:lb-aaap1` of `ref/arxiv.tex`).
- **Computational verification in paper:** Exact values confirmed by SAT for $1 \le a \le 15$, $1 \le b \le 25$ (see `ref/table2.tex`).
- **What is OPEN:**
  1. **The upper bound** $R_3(ax + ay = bz) \le a^3 b$ (even for $b = a + 1$!),
  2. **The general lower bound** $R_3(ax + ay = bz) \ge a^3 b$ for all coprime odd $a$ and $3 \le a < b \le 2a - 1$ (beyond $b = a + 1$),
  3. OR a counterexample 3-colouring showing $R_3 > a^3 b$ for some untested $(a, b)$!
- **Key algebraic reformulation:** Since $\gcd(a, b) = 1$, $a(x + y) = bz \iff$
  $$z = a u, \qquad x + y = b u \qquad (u \ge 1,\; 1 \le x, y \le b u - 1).$$
  Notice why $a^3 b$ appears: $a$-adic valuation layers ($v_a \in \{0, 1, 2, 3\}$) force colour shifts across three powers of $a$!

---

## 3. Research & Formalization Strategy

1. **Phase 1 — Fast SAT / UNSAT-Core Extraction (Python `python-sat` CaDiCaL + Rust):**
   - Check untested $(a, b)$ pairs for potential counterexamples (especially near the boundary of the hypotheses of Conj 1.1 and Conj 1.2!).
   - Extract **minimal UNSAT cores** (minimal sets of integers / equation triples forcing 3-colour unsatisfiability) for several small $(a, b)$ pairs in Conjecture 1.2 (starting with $(3,4), (3,5), (5,6), (5,7), (5,8), (5,9), (7,8), \dots$) AND Conjecture 1.1 (starting with $(4,3), (5,3), (7,3), (7,4), (7,5), (8,3), (8,5), \dots$).
   - Fit the variables appearing in the minimal UNSAT cores to **symbolic polynomials in $(a, b)$** (e.g., multiples of $1, a, b, a^2, ab, a^2 b, a^3, a^3 b$, etc.)!
   - Also extract the general explicit 3-colouring pattern for Conjecture 1.2 (for all $a < b \le 2a - 1$, generalizing Ahmed–Zaman–Bright's $b = a + 1$ colouring in `ref/arxiv.tex` lines 946–986!).
2. **Phase 2 — Symbolic Proof & 100% Sorry-Free Lean 4 Verification (`lean/RadoNumbers/`):**
   - Turn the symbolic UNSAT core into a clean, finite symbolic case-analysis proof in Lean 4 (`omega` / `nlinarith` / algebraic case tree!) proving `Conjecture_1_2_Upper` and/or `Conjecture_1_1_Upper`!
   - Formalize the matching explicit 3-colouring lower bounds (`Conjecture_1_2_Lower`, `Conjecture_1_1_Lower`) in Lean 4 — giving a **100% machine-checked, sorry-free resolution of one or both published 2025 open conjectures**!

---

## 4. Target Venues

* *Journal of Combinatorial Theory, Series A*, *Electronic Journal of Combinatorics*, *Discrete Mathematics*, *Integers*, or *Journal of Automated Reasoning* / *ITP* / *CPP* (with full Lean 4 artifact).
