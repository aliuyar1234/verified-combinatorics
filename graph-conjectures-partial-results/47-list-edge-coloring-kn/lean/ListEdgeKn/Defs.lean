namespace ListEdgeKn

/-- Primality predicate in pure stdlib `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A `k`-list assignment to the undirected edges of the complete graph `K_n`:
each pair of distinct vertices `{u, v}` receives a duplicate-free list of at least `k`
colors from `Nat`, symmetrically (`list u v = list v u`). -/
structure EdgeListAssignment (n k : Nat) where
  list : Fin n → Fin n → List Nat
  symm : ∀ u v : Fin n, list u v = list v u
  nodup : ∀ u v : Fin n, u ≠ v → (list u v).Nodup
  card_ge : ∀ u v : Fin n, u ≠ v → k ≤ (list u v).length

/-- `A` admits a proper list edge-coloring of `K_n`: a symmetric edge coloring choosing
one color from each edge's list such that no two incident edges share a color. -/
def HasListEdgeColoring {n k : Nat} (A : EdgeListAssignment n k) : Prop :=
  ∃ col : Fin n → Fin n → Nat,
    (∀ u v : Fin n, col u v = col v u) ∧
    (∀ u v : Fin n, u ≠ v → col u v ∈ A.list u v) ∧
    (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → col u v ≠ col u w)

/-- The complete graph `K_n` is `k`-edge-choosable (`χ'_L(K_n) ≤ k`). -/
def KnEdgeChoosable (n k : Nat) : Prop :=
  ∀ A : EdgeListAssignment n k, HasListEdgeColoring A

end ListEdgeKn
