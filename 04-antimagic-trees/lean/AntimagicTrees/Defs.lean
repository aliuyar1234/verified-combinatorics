/-
Canonical formal definitions for Problem 04:
Antimagic trees (Hartsfield–Ringel, 1990) and edge-graceful trees (Lo 1985 / Lee 1989),
directly extending Lingsen Meng (arXiv:2608.23881v1, Aug 24, 2026).
-/

namespace AntimagicTrees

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

/-- List of canonical undirected edges of tree `T`. -/
def FinTree.edges {n : Nat} (T : FinTree n) : List (Fin n × Fin n) :=
  edgeList n T.adj

/-- Degree of vertex `v` in tree `T`. -/
def FinTree.deg {n : Nat} (T : FinTree n) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun u => T.adj v u).length

/-- Number of vertices of degree exactly 2 in tree `T`. -/
def FinTree.deg2Count {n : Nat} (T : FinTree n) : Nat :=
  ((List.finRange n).filter fun v => T.deg v == 2).length

/-- `f : Fin n × Fin n → Nat` is a valid bijection from `T.edges` onto `{1, ..., n - 1}`. -/
def IsValidEdgeBijection {n : Nat} (T : FinTree n) (f : Fin n × Fin n → Nat) : Prop :=
  (∀ e, e ∈ T.edges → 1 ≤ f e ∧ f e ≤ n - 1) ∧
  (∀ e₁ e₂, e₁ ∈ T.edges → e₂ ∈ T.edges → f e₁ = f e₂ → e₁ = e₂)

/-- Induced vertex sum `f^+(v) = ∑_{e ∋ v} f(e)`. -/
def vertexSum {n : Nat} (T : FinTree n) (f : Fin n × Fin n → Nat) (v : Fin n) : Nat :=
  ((T.edges.filter fun e => decide (e.1 = v ∨ e.2 = v)).map f).sum

/-- `T` is **antimagic** iff some valid edge bijection produces pairwise distinct vertex sums. -/
def IsAntimagic {n : Nat} (T : FinTree n) : Prop :=
  ∃ f : Fin n × Fin n → Nat,
    IsValidEdgeBijection T f ∧
    ∀ u v : Fin n, vertexSum T f u = vertexSum T f v → u = v

/-- `T` is **edge-graceful** iff some valid edge bijection produces pairwise distinct
    vertex sums modulo `n`. -/
def IsEdgeGraceful {n : Nat} (T : FinTree n) : Prop :=
  ∃ f : Fin n × Fin n → Nat,
    IsValidEdgeBijection T f ∧
    ∀ u v : Fin n, vertexSum T f u % n = vertexSum T f v % n → u = v

/-- Sanity check: every edge-graceful tree is automatically antimagic. -/
theorem isEdgeGraceful_implies_isAntimagic {n : Nat} {T : FinTree n}
    (h : IsEdgeGraceful T) : IsAntimagic T := by
  rcases h with ⟨f, hbij, hmod⟩
  refine ⟨f, hbij, fun u v hsum => hmod u v ?_⟩
  rw [hsum]

end AntimagicTrees
