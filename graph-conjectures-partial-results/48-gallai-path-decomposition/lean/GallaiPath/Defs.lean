namespace GallaiPath

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace FinGraph

/-- Reachability by a walk in `G`. -/
inductive Reach {n : Nat} (G : FinGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach G u u
  | step {u v w : Fin n} : G.adj u v = true → Reach G v w → Reach G u w

/-- `G` is connected. -/
def IsConnected {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, G.Reach u v

/-- Degree of vertex `v` in `G`. -/
def degree {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Maximum degree of `G` is at most `Δ`. -/
def MaxDegAtMost {n : Nat} (G : FinGraph n) (Δ : Nat) : Prop :=
  ∀ v : Fin n, G.degree v ≤ Δ

/-- Every vertex of `G` has even degree. -/
def IsEulerian {n : Nat} (G : FinGraph n) : Prop :=
  ∀ v : Fin n, G.degree v % 2 = 0

/-- `G` contains no triangle (`K₃`). -/
def IsTriangleFree {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj w u = false

/-- `G` is bipartite (admits a proper 2-coloring of its vertices). -/
def IsBipartite {n : Nat} (G : FinGraph n) : Prop :=
  ∃ c : Fin n → Bool, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- `G` is `d`-degenerate: there exists a vertex ordering in which every vertex
    has at most `d` neighbors appearing later in the ordering. -/
def IsDegenerate {n : Nat} (G : FinGraph n) (d : Nat) : Prop :=
  ∃ ord : Fin n → Fin n,
    (∀ u v : Fin n, ord u = ord v → u = v) ∧
    (∀ v : Fin n,
      ((List.finRange n).filter (fun u => G.adj v u && decide ((ord v).val < (ord u).val))).length ≤ d)

/-- Every consecutive pair of vertices in `P` is an edge of `G`. -/
def ChainAdj {n : Nat} (G : FinGraph n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ G.ChainAdj (v :: rest)

/-- `P` is a simple path in `G`: no repeated vertices and every consecutive pair is an edge of `G`. -/
def IsSimplePath {n : Nat} (G : FinGraph n) (P : List (Fin n)) : Prop :=
  P.Nodup ∧ G.ChainAdj P

/-- Unordered edge `{u, v}` appears as a consecutive step in the vertex list `P`. -/
def PathUsesEdge {n : Nat} : List (Fin n) → Fin n → Fin n → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | a :: b :: rest, u, v =>
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨ PathUsesEdge (b :: rest) u v

/-- `G` admits an edge decomposition into at most `k` pairwise edge-disjoint simple paths. -/
def HasPathDecomp {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ (m : Nat) (P : Fin m → List (Fin n)),
    m ≤ k ∧
    (∀ i : Fin m, G.IsSimplePath (P i)) ∧
    (∀ u v : Fin n, G.adj u v = true → ∃ i : Fin m, PathUsesEdge (P i) u v) ∧
    (∀ (i j : Fin m) (u v : Fin n),
      PathUsesEdge (P i) u v → PathUsesEdge (P j) u v → i = j)

end FinGraph

end GallaiPath
