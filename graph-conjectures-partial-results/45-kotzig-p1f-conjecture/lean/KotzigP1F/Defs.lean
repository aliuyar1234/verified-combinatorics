namespace KotzigP1F

/-- A 1-factorization of the complete graph `K_{2n}`: `2n - 1` edge-disjoint perfect
matchings (`mate c : Fin (2n) → Fin (2n)`) covering every unordered pair of distinct
vertices. Each matching is represented by its fixed-point-free involution. -/
structure OneFactorization (n : Nat) where
  mate : Fin (2 * n - 1) → Fin (2 * n) → Fin (2 * n)
  invol : ∀ (c : Fin (2 * n - 1)) (x : Fin (2 * n)), mate c (mate c x) = x
  no_fix : ∀ (c : Fin (2 * n - 1)) (x : Fin (2 * n)), mate c x ≠ x
  disjoint : ∀ (c₁ c₂ : Fin (2 * n - 1)) (x : Fin (2 * n)), mate c₁ x = mate c₂ x → c₁ = c₂
  cover : ∀ (x y : Fin (2 * n)), x ≠ y → ∃ c : Fin (2 * n - 1), mate c x = y

/-- Alternating walk along factors `c₁` (even steps) and `c₂` (odd steps) starting at `x`. -/
def OneFactorization.altWalk {n : Nat} (F : OneFactorization n)
    (c₁ c₂ : Fin (2 * n - 1)) (x : Fin (2 * n)) : Nat → Fin (2 * n)
  | 0 => x
  | k + 1 =>
      let prev := F.altWalk c₁ c₂ x k
      if k % 2 = 0 then F.mate c₁ prev else F.mate c₂ prev

/-- In a 1-factorization of `K_{2n}`, the union `F_{c₁} ∪ F_{c₂}` (for `c₁ ≠ c₂`) is a
2-regular simple graph on `2n` vertices; it is a single Hamiltonian cycle if and only if
the alternating walk from any vertex reaches every vertex in fewer than `2n` steps. -/
def OneFactorization.IsHamiltonPair {n : Nat} (F : OneFactorization n)
    (c₁ c₂ : Fin (2 * n - 1)) : Prop :=
  ∀ x y : Fin (2 * n), ∃ k : Nat, k < 2 * n ∧ F.altWalk c₁ c₂ x k = y

/-- A 1-factorization of `K_{2n}` is **perfect** (a P1F) if the union of every pair of
distinct 1-factors is a single Hamiltonian cycle of length `2n`. -/
def OneFactorization.IsPerfect {n : Nat} (F : OneFactorization n) : Prop :=
  ∀ c₁ c₂ : Fin (2 * n - 1), c₁ ≠ c₂ → F.IsHamiltonPair c₁ c₂

/-- Existence of a perfect 1-factorization of `K_{2n}`. -/
def HasP1F (n : Nat) : Prop :=
  ∃ F : OneFactorization n, F.IsPerfect

/-- Primality predicate in pure stdlib `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end KotzigP1F
