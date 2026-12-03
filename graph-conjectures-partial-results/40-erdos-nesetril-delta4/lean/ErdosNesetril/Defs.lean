namespace ErdosNesetril

/-- A simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace FinGraph

/-- Degree of vertex `v` in `G`. -/
def degree {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Maximum degree at most `Δ`. -/
def MaxDegAtMost {n : Nat} (G : FinGraph n) (Δ : Nat) : Prop :=
  ∀ v : Fin n, G.degree v ≤ Δ

/-- Two ordered pairs represent the same unordered edge. -/
def SameUnorderedEdge {n : Nat} (u v x y : Fin n) : Prop :=
  (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Two edges `{u, v}` and `{x, y}` conflict in a strong edge-coloring (adjacent in `L(G)^2`):
    either they share an endpoint, or some endpoint of `{u, v}` is adjacent in `G` to some
    endpoint of `{x, y}`. Equivalently, each color class is an induced matching. -/
def EdgesConflict {n : Nat} (G : FinGraph n) (u v x y : Fin n) : Prop :=
  (u = x ∨ u = y ∨ v = x ∨ v = y) ∨
  (G.adj u x = true ∨ G.adj u y = true ∨ G.adj v x = true ∨ G.adj v y = true)

/-- `G` admits a strong `k`-edge-coloring: a symmetric assignment of `k` colors to edges
    such that any two distinct conflicting edges (within distance 2 in `G`) receive distinct colors. -/
def HasStrongEdgeColoring {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin n → Fin k,
    (∀ u v, G.adj u v = true → c u v = c v u) ∧
    (∀ u v x y,
      G.adj u v = true → G.adj x y = true →
      ¬SameUnorderedEdge u v x y →
      G.EdgesConflict u v x y →
      c u v ≠ c x y)

/-- `G` is triangle-free. -/
def TriangleFree {n : Nat} (G : FinGraph n) : Prop :=
  ∀ a b c : Fin n, G.adj a b = true → G.adj b c = true → G.adj a c = false

/-- `G` is `C₄`-free. -/
def C4Free {n : Nat} (G : FinGraph n) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d →
    G.adj a b = true → G.adj b c = true → G.adj c d = true → G.adj d a = false

/-- `G` is bipartite. -/
def IsBipartite {n : Nat} (G : FinGraph n) : Prop :=
  ∃ side : Fin n → Bool, ∀ u v : Fin n, G.adj u v = true → side u ≠ side v

end FinGraph

end ErdosNesetril
