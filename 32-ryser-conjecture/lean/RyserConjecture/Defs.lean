namespace RyserConjecture

/-!
# Frozen Definitions for Ryser's Conjecture (1971) & Gyárfás's Monochromatic Component Cover

DO NOT MODIFY THIS FILE.
-/

/-- A finite `r`-partite `r`-uniform hypergraph with `m` edges.
Each edge `a : Fin m` selects one vertex `edge a i : Nat` in each part `i : Fin r`.
Vertices in distinct parts are distinct (represented as `(i, v) : Fin r × Nat`). -/
structure PartiteHypergraph (r m : Nat) where
  edge : Fin m → Fin r → Nat

/-- Two edges share a vertex in at least one part. -/
def PartiteHypergraph.EdgesIntersect {r m : Nat} (H : PartiteHypergraph r m) (a b : Fin m) : Prop :=
  ∃ i : Fin r, H.edge a i = H.edge b i

/-- `H` is intersecting (`ν(H) ≤ 1`): every two edges intersect. -/
def PartiteHypergraph.IsIntersecting {r m : Nat} (H : PartiteHypergraph r m) : Prop :=
  ∀ a b : Fin m, H.EdgesIntersect a b

/-- `H` has matching number at most `ν`: no `ν + 1` pairwise vertex-disjoint edges. -/
def PartiteHypergraph.MatchingAtMost {r m : Nat} (H : PartiteHypergraph r m) (ν : Nat) : Prop :=
  ¬∃ f : Fin (ν + 1) → Fin m,
    ∀ i j : Fin (ν + 1), i ≠ j → ¬H.EdgesIntersect (f i) (f j)

/-- `H` admits a transversal (vertex cover) of size at most `t`: a list of at most `t`
part-vertex pairs `(i, v)` intersecting every edge of `H`. -/
def PartiteHypergraph.HasTransversalAtMost {r m : Nat} (H : PartiteHypergraph r m) (t : Nat) : Prop :=
  ∃ S : List (Fin r × Nat), S.length ≤ t ∧
    ∀ a : Fin m, ∃ p ∈ S, H.edge a p.1 = p.2

/-- A symmetric `r`-edge-coloring of the complete graph `K_n`.
Values on the diagonal `col u u` are ignored. -/
structure EdgeColoring (n r : Nat) where
  col : Fin n → Fin n → Fin r
  symm : ∀ u v, col u v = col v u

/-- Reachability between vertices of `K_n` using only edges of color `c`. -/
inductive EdgeColoring.ColorReach {n r : Nat} (C : EdgeColoring n r) (c : Fin r) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : C.ColorReach c u u
  | step {u v w : Fin n} : u ≠ v → C.col u v = c → C.ColorReach c v w → C.ColorReach c u w

/-- The vertices of `K_n` can be covered by at most `t` monochromatic connected components. -/
def EdgeColoring.HasMonoComponentCoverAtMost {n r : Nat} (C : EdgeColoring n r) (t : Nat) : Prop :=
  ∃ S : List (Fin r × Fin n), S.length ≤ t ∧
    ∀ u : Fin n, ∃ p ∈ S, C.ColorReach p.1 p.2 u

end RyserConjecture
