namespace ReedTriangleFree

/-!
# Frozen Definitions for Reed's Conjecture on Triangle-Free Graphs (1998)

DO NOT MODIFY THIS FILE.
-/

/-- A finite simple undirected graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, adj u u = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Degree of vertex `u` in `G`. -/
def FinGraph.deg {n : Nat} (G : FinGraph n) (u : Fin n) : Nat :=
  ((List.finRange n).filter (G.adj u)).length

/-- Maximum degree at most `Δ`. -/
def FinGraph.MaxDegAtMost {n : Nat} (G : FinGraph n) (Δ : Nat) : Prop :=
  ∀ u : Fin n, G.deg u ≤ Δ

/-- `G` is triangle-free (`ω(G) ≤ 2`). -/
def FinGraph.TriangleFree {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false

/-- `G` admits a proper vertex `k`-coloring. -/
def FinGraph.Colorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

end ReedTriangleFree
