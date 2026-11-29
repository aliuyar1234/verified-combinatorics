/-
Canonical formal definitions for Problem 08:
The Graceful Tree Conjecture (Rosa, 1967) and Bermond's Lobster Conjecture (1979).
-/

namespace GracefulTrees

/-- Canonical list of undirected edges `(u, v)` with `u.val < v.val` and `adj u v = true`. -/
def edgeList (n : Nat) (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val) && adj u v).map fun v => (u, v)

/-- A finite simple tree on vertex set `Fin n` (connected simple graph with `n - 1` edges). -/
structure FinTree (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false
  connected : ∀ u v : Fin n, ∃ path : List (Fin n),
    path.head? = some u ∧ path.getLast? = some v ∧
    ∀ i (hi : i + 1 < path.length),
      adj (path[i]'(Nat.lt_of_succ_lt hi)) (path[i + 1]'hi) = true
  edgeCount_eq : (edgeList n adj).length = n - 1

/-- Canonical undirected edges of tree `T`. -/
def FinTree.edges {n : Nat} (T : FinTree n) : List (Fin n × Fin n) :=
  edgeList n T.adj

/-- Degree of vertex `v` in tree `T`. -/
def FinTree.deg {n : Nat} (T : FinTree n) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun u => T.adj v u).length

/-- Number of leaves (degree-1 vertices) in tree `T`. -/
def FinTree.leafCount {n : Nat} (T : FinTree n) : Nat :=
  ((List.finRange n).filter fun v => T.deg v == 1).length

/-- Maximum degree of `T` is at most `d`. -/
def FinTree.MaxDegLe {n : Nat} (T : FinTree n) (d : Nat) : Prop :=
  ∀ v : Fin n, T.deg v ≤ d

/-- `T` is a spider iff it has at most one vertex of degree ≥ 3. -/
def FinTree.IsSpider {n : Nat} (T : FinTree n) : Prop :=
  ((List.finRange n).filter fun v => decide (3 ≤ T.deg v)).length ≤ 1

/-- `T` is a lobster iff there exists a nonempty simple path `P` in `T` (the central spine)
    such that every vertex of `T` is at graph distance ≤ 2 from `P`. -/
def FinTree.IsLobster {n : Nat} (T : FinTree n) : Prop :=
  ∃ P : List (Fin n),
    P ≠ [] ∧ P.Nodup ∧
    (∀ i (hi : i + 1 < P.length),
      T.adj (P[i]'(Nat.lt_of_succ_lt hi)) (P[i + 1]'hi) = true) ∧
    (∀ v : Fin n, ∃ w ∈ P,
      v = w ∨ T.adj v w = true ∨ ∃ u : Fin n, T.adj v u = true ∧ T.adj u w = true)

/-- Diameter of `T` is at most `D` iff every pair of vertices is joined by a walk of ≤ `D` edges. -/
def FinTree.DiameterLe {n : Nat} (T : FinTree n) (D : Nat) : Prop :=
  ∀ u v : Fin n, ∃ path : List (Fin n),
    path.head? = some u ∧ path.getLast? = some v ∧
    path.length ≤ D + 1 ∧
    ∀ i (hi : i + 1 < path.length),
      T.adj (path[i]'(Nat.lt_of_succ_lt hi)) (path[i + 1]'hi) = true

/-- Absolute difference `|a - b|` on `Nat`. -/
def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Induced edge weight `|f(u) - f(v)|`. -/
def edgeWeight {n : Nat} (f : Fin n → Nat) (e : Fin n × Fin n) : Nat :=
  absDiff (f e.1) (f e.2)

/-- `f : Fin n → Nat` is a graceful labeling of tree `T` iff it maps `Fin n` bijectively
    onto `{0, ..., n - 1}` and assigns pairwise distinct edge weights in `{1, ..., n - 1}`. -/
def IsGracefulLabeling {n : Nat} (T : FinTree n) (f : Fin n → Nat) : Prop :=
  (∀ v : Fin n, f v ≤ n - 1) ∧
  (∀ u v : Fin n, f u = f v → u = v) ∧
  (∀ e ∈ T.edges, 1 ≤ edgeWeight f e ∧ edgeWeight f e ≤ n - 1) ∧
  (∀ e₁ e₂, e₁ ∈ T.edges → e₂ ∈ T.edges → edgeWeight f e₁ = edgeWeight f e₂ → e₁ = e₂)

/-- Tree `T` is **graceful** iff it admits a graceful labeling. -/
def IsGraceful {n : Nat} (T : FinTree n) : Prop :=
  ∃ f : Fin n → Nat, IsGracefulLabeling T f

end GracefulTrees
