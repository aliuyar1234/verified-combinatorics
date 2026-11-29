namespace TuzaSplit

/-!
# Frozen Definitions for Tuza's Conjecture (1981) on Split Graphs

DO NOT MODIFY THIS FILE.
-/

/-- A finite simple undirected graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, adj u u = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- A canonical triangle `(a, b, c)` in `G` with `a < b < c`. -/
def FinGraph.IsTri {n : Nat} (G : FinGraph n) (t : Fin n × Fin n × Fin n) : Prop :=
  t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
    G.adj t.1 t.2.1 = true ∧ G.adj t.2.1 t.2.2 = true ∧ G.adj t.1 t.2.2 = true

/-- Canonical ordered edges (`u < v`) of a canonical triangle `t`. -/
def triEdges {n : Nat} (t : Fin n × Fin n × Fin n) : List (Fin n × Fin n) :=
  [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

/-- Two canonical triangles are edge-disjoint (share no canonical edge). -/
def TriEdgeDisjoint {n : Nat} (t₁ t₂ : Fin n × Fin n × Fin n) : Prop :=
  ∀ e, e ∈ triEdges t₁ → e ∉ triEdges t₂

/-- An undirected edge `(u, v)` hits a canonical triangle `t`. -/
def HitsTri {n : Nat} (e : Fin n × Fin n) (t : Fin n × Fin n × Fin n) : Prop :=
  e ∈ triEdges t ∨ (e.2, e.1) ∈ triEdges t

/-- `G` has triangle packing number `ν(G) ≤ ν`: no `ν + 1` pairwise edge-disjoint triangles. -/
def FinGraph.TriPackingAtMost {n : Nat} (G : FinGraph n) (ν : Nat) : Prop :=
  ¬∃ f : Fin (ν + 1) → Fin n × Fin n × Fin n,
    (∀ i, G.IsTri (f i)) ∧ (∀ i j, i ≠ j → TriEdgeDisjoint (f i) (f j))

/-- `G` has a triangle edge-transversal of size at most `k` (`τ(G) ≤ k`). -/
def FinGraph.HasTriCoverAtMost {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ S : List (Fin n × Fin n), S.length ≤ k ∧
    (∀ e ∈ S, G.adj e.1 e.2 = true) ∧
    (∀ t, G.IsTri t → ∃ e ∈ S, HitsTri e t)

/-- `G` is a split graph: its vertices partition into a clique (`inClique = true`)
and an independent set (`inClique = false`). -/
def FinGraph.IsSplit {n : Nat} (G : FinGraph n) : Prop :=
  ∃ inClique : Fin n → Bool,
    (∀ u v, u ≠ v → inClique u = true → inClique v = true → G.adj u v = true) ∧
    (∀ u v, inClique u = false → inClique v = false → G.adj u v = false)

/-- `G` is a split graph whose clique part has size at most `k`. -/
def FinGraph.IsSplitCliqueAtMost {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ inClique : Fin n → Bool,
    ((List.finRange n).filter inClique).length ≤ k ∧
    (∀ u v, u ≠ v → inClique u = true → inClique v = true → G.adj u v = true) ∧
    (∀ u v, inClique u = false → inClique v = false → G.adj u v = false)

end TuzaSplit
