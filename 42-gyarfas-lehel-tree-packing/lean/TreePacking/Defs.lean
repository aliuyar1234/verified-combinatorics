namespace TreePacking

/-- A simple undirected graph on vertex set `Fin k`. -/
structure FinGraph (k : Nat) where
  adj : Fin k → Fin k → Bool
  loopless : ∀ v : Fin k, adj v v = false
  symm : ∀ u v : Fin k, adj u v = adj v u

namespace FinGraph

/-- Reachability by a walk in `G`. -/
inductive Reach {k : Nat} (G : FinGraph k) : Fin k → Fin k → Prop where
  | refl (u : Fin k) : Reach G u u
  | step {u v w : Fin k} : G.adj u v = true → Reach G v w → Reach G u w

/-- `G` is connected. -/
def IsConnected {k : Nat} (G : FinGraph k) : Prop :=
  ∀ u v : Fin k, Reach G u v

/-- Number of unordered edges `{u, v}` (`u < v`) in `G`. -/
def edgeCount {k : Nat} (G : FinGraph k) : Nat :=
  (List.finRange k).foldl (fun acc u =>
    acc + ((List.finRange k).filter (fun v => decide (u.val < v.val) && G.adj u v)).length) 0

/-- `G` is a finite tree on `k` vertices (`k ≥ 1`, connected, and `k - 1` edges). -/
def IsTree {k : Nat} (G : FinGraph k) : Prop :=
  G.IsConnected ∧ G.edgeCount + 1 = k

/-- Degree of vertex `v` in `G`. -/
def degree {k : Nat} (G : FinGraph k) (v : Fin k) : Nat :=
  ((List.finRange k).filter (fun u => G.adj v u)).length

/-- Maximum degree at most `Δ`. -/
def MaxDegAtMost {k : Nat} (G : FinGraph k) (Δ : Nat) : Prop :=
  ∀ v : Fin k, G.degree v ≤ Δ

/-- Number of leaves (degree-1 vertices) in `G`. -/
def leafCount {k : Nat} (G : FinGraph k) : Nat :=
  ((List.finRange k).filter (fun v => G.degree v == 1)).length

/-- A tree is a caterpillar iff deleting all leaves leaves a path (or empty),
    equivalently every non-leaf vertex has at most 2 non-leaf neighbors. -/
def IsCaterpillar {k : Nat} (G : FinGraph k) : Prop :=
  ∀ v : Fin k, 2 ≤ G.degree v →
    ((List.finRange k).filter (fun u => G.adj v u && decide (2 ≤ G.degree u))).length ≤ 2

/-- Distance between `u` and `v` in `G` is at most `d`. -/
def DistAtMost {k : Nat} (G : FinGraph k) : Nat → Fin k → Fin k → Prop
  | 0, u, v => u = v
  | d + 1, u, v => G.DistAtMost d u v ∨ ∃ w : Fin k, G.adj u w = true ∧ G.DistAtMost d w v

/-- Diameter of `G` is at most `d`. -/
def DiamAtMost {k : Nat} (G : FinGraph k) (d : Nat) : Prop :=
  ∀ u v : Fin k, G.DistAtMost d u v

end FinGraph

/-- A sequence of `n` graphs `T 0, T 1, ..., T (n-1)` (where `T i` has `i + 1` vertices)
    packs edge-disjointly into the complete graph `K_n`. -/
def PacksIntoKn {n : Nat} (T : (i : Fin n) → FinGraph (i.val + 1)) : Prop :=
  ∃ f : (i : Fin n) → Fin (i.val + 1) → Fin n,
    (∀ (i : Fin n) (u v : Fin (i.val + 1)), f i u = f i v → u = v) ∧
    (∀ (i j : Fin n) (u v : Fin (i.val + 1)) (x y : Fin (j.val + 1)),
      i ≠ j →
      (T i).adj u v = true → (T j).adj x y = true →
      ¬((f i u = f j x ∧ f i v = f j y) ∨ (f i u = f j y ∧ f i v = f j x)))

end TreePacking
