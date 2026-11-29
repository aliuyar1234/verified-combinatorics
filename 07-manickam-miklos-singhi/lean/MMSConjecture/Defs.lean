/-
Canonical formal definitions for Problem 07:
The Manickam–Miklós–Singhi (MMS) Conjecture (1988).

By rational density and positive scaling, the conjecture over ℝ is mathematically
equivalent to the exact statement over ℤ (`x : Fin n → Int`) defined here.
-/

namespace MMSConjecture

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- All `k`-element sublists (preserving list order) of a list `L`. -/
def sublistsOfLen {α : Type u} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (sublistsOfLen k as).map (a :: ·) ++ sublistsOfLen (k + 1) as

/-- Sum of `x` over all elements of `Fin n`. -/
def totalSum {n : Nat} (x : Fin n → Int) : Int :=
  ((List.finRange n).map x).sum

/-- Sum of `x` over a subset `S : List (Fin n)`. -/
def subsetSum {n : Nat} (x : Fin n → Int) (S : List (Fin n)) : Int :=
  (S.map x).sum

/-- Number of `k`-element subsets of `Fin n` whose `x`-sum is non-negative. -/
def nonnegKSubsetCount {n : Nat} (k : Nat) (x : Fin n → Int) : Nat :=
  ((sublistsOfLen k (List.finRange n)).filter fun S => decide (0 ≤ subsetSum x S)).length

/-- The Manickam–Miklós–Singhi property holds at `(n, k)` iff every weighting
    `x : Fin n → Int` with `totalSum x ≥ 0` has at least `binom (n - 1) (k - 1)`
    `k`-subsets with non-negative sum. -/
def MMSHolds (n k : Nat) : Prop :=
  ∀ x : Fin n → Int, 0 ≤ totalSum x → binom (n - 1) (k - 1) ≤ nonnegKSubsetCount k x

/-- Sanity check: `sublistsOfLen k L` has length `binom L.length k`. -/
theorem sublistsOfLen_length {α : Type u} (k : Nat) (L : List α) :
    (sublistsOfLen k L).length = binom L.length k := by
  induction L generalizing k with
  | nil =>
    cases k <;> simp [sublistsOfLen, binom]
  | cons a as ih =>
    cases k with
    | zero => simp [sublistsOfLen, binom]
    | succ k =>
      simp [sublistsOfLen, binom, List.length_append, List.length_map, ih k, ih (k + 1)]

theorem kSubsets_length (n k : Nat) :
    (sublistsOfLen k (List.finRange n)).length = binom n k := by
  simpa [List.length_finRange] using sublistsOfLen_length k (List.finRange n)

end MMSConjecture
