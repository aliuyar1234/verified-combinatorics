/-
Canonical formal definitions for Problem 02:
3-Colour Rado Numbers for linear equations `a*x + b*y = c*z`,
matching Ahmed, Zaman, and Bright, "Symbolic Sets for Proving Bounds on Rado Numbers"
(arXiv:2505.12085v3, Oct 2025).
-/

namespace RadoNumbers

/-- A 3-colouring `col : Nat → Fin 3` contains a monochromatic solution to `a*x + b*y = c*z`
    in `[1, n]` iff there exist `x, y, z ∈ {1, ..., n}` (not required to be distinct)
    with `a*x + b*y = c*z` and `col x = col y ∧ col y = col z`. -/
def HasMonoSol3 (a b c n : Nat) (col : Nat → Fin 3) : Prop :=
  ∃ x y z : Nat,
    1 ≤ x ∧ x ≤ n ∧
    1 ≤ y ∧ y ≤ n ∧
    1 ≤ z ∧ z ≤ n ∧
    a * x + b * y = c * z ∧
    col x = col y ∧ col y = col z

/-- Upper bound `R_3(a*x + b*y = c*z) ≤ n`: every 3-colouring of `[1, n]` has a
    monochromatic solution. -/
def RadoUpperBound3 (a b c n : Nat) : Prop :=
  ∀ col : Nat → Fin 3, HasMonoSol3 a b c n col

/-- Lower bound `R_3(a*x + b*y = c*z) ≥ n` (with `n ≥ 1`): there exists a 3-colouring
    of `[1, n - 1]` with no monochromatic solution. -/
def RadoLowerBound3 (a b c n : Nat) : Prop :=
  1 ≤ n ∧ ∃ col : Nat → Fin 3, ¬ HasMonoSol3 a b c (n - 1) col

/-- Exact 3-colour Rado number `R_3(a*x + b*y = c*z) = n`. -/
def IsRadoNumber3 (a b c n : Nat) : Prop :=
  RadoLowerBound3 a b c n ∧ RadoUpperBound3 a b c n

theorem hasMonoSol3_mono {a b c m n : Nat} {col : Nat → Fin 3} (hmn : m ≤ n)
    (h : HasMonoSol3 a b c m col) : HasMonoSol3 a b c n col := by
  rcases h with ⟨x, y, z, hx1, hxm, hy1, hym, hz1, hzm, heq, hxy, hyz⟩
  exact ⟨x, y, z, hx1, Nat.le_trans hxm hmn, hy1, Nat.le_trans hym hmn,
    hz1, Nat.le_trans hzm hmn, heq, hxy, hyz⟩

theorem radoUpperBound3_mono {a b c m n : Nat} (hmn : m ≤ n)
    (h : RadoUpperBound3 a b c m) : RadoUpperBound3 a b c n :=
  fun col => hasMonoSol3_mono hmn (h col)

/-- Sanity check: the exact 3-colour Rado number is unique if it exists. -/
theorem isRadoNumber3_unique {a b c n₁ n₂ : Nat}
    (h₁ : IsRadoNumber3 a b c n₁) (h₂ : IsRadoNumber3 a b c n₂) : n₁ = n₂ := by
  rcases Nat.lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exfalso
    rcases h₂.1 with ⟨hn₂, col, hno⟩
    have hle : n₁ ≤ n₂ - 1 := by omega
    exact hno (hasMonoSol3_mono hle (h₁.2 col))
  · exact heq
  · exfalso
    rcases h₁.1 with ⟨hn₁, col, hno⟩
    have hle : n₂ ≤ n₁ - 1 := by omega
    exact hno (hasMonoSol3_mono hle (h₂.2 col))

end RadoNumbers
