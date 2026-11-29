import RadoNumbers.Defs

/-!
Exact formal statements of Conjecture 1.1 and Conjecture 1.2 from
Tanbir Ahmed, Lamina Zaman, and Curtis Bright,
"Symbolic Sets for Proving Bounds on Rado Numbers" (arXiv:2505.12085v3, Oct 2025).

Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace RadoNumbers

/-- **Conjecture 1.1 (Ahmed–Zaman–Bright, 2025):**
    For coprime positive integers `a, b` with `a > b ≥ 3` and `a^2 + a + b > b^2 + b*a`,
    `R_3(a*x + b*y = b*z) = a^3 + a^2 + (2*b + 1)*a + 1`. -/
def Conjecture_1_1 : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → 3 ≤ b → b < a →
    b * b + b * a < a * a + a + b →
    IsRadoNumber3 a b b (a ^ 3 + a ^ 2 + (2 * b + 1) * a + 1)

/-- Upper-bound half of Conjecture 1.1 (completely open as of Nov 2026). -/
def Conjecture_1_1_Upper : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → 3 ≤ b → b < a →
    b * b + b * a < a * a + a + b →
    RadoUpperBound3 a b b (a ^ 3 + a ^ 2 + (2 * b + 1) * a + 1)

/-- Lower-bound half of Conjecture 1.1 (proved via Python/Z3 AutoCase as Theorem 1.3;
    formalizing it in Lean 4 closes the full exact equality alongside `Conjecture_1_1_Upper`). -/
def Conjecture_1_1_Lower : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → 3 ≤ b → b < a →
    b * b + b * a < a * a + a + b →
    RadoLowerBound3 a b b (a ^ 3 + a ^ 2 + (2 * b + 1) * a + 1)

/-- **Conjecture 1.2 (Ahmed–Zaman–Bright, 2025):**
    For coprime positive integers `a, b` with `a` odd and `3 ≤ a < b ≤ 2*a - 1`,
    `R_3(a*x + a*y = b*z) = a^3 * b`. -/
def Conjecture_1_2 : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → a % 2 = 1 → 3 ≤ a → a < b → b ≤ 2 * a - 1 →
    IsRadoNumber3 a a b (a ^ 3 * b)

/-- Upper-bound half of Conjecture 1.2 (completely open as of Nov 2026). -/
def Conjecture_1_2_Upper : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → a % 2 = 1 → 3 ≤ a → a < b → b ≤ 2 * a - 1 →
    RadoUpperBound3 a a b (a ^ 3 * b)

/-- Lower-bound half of Conjecture 1.2 (open for general `a < b ≤ 2*a - 1`;
    only `b = a + 1` with `a ≥ 7` was proved via AutoCase as Theorem 1.4). -/
def Conjecture_1_2_Lower : Prop :=
  ∀ a b : Nat, Nat.gcd a b = 1 → a % 2 = 1 → 3 ≤ a → a < b → b ≤ 2 * a - 1 →
    RadoLowerBound3 a a b (a ^ 3 * b)

end RadoNumbers
