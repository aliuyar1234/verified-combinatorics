namespace RyserNonIntersecting

/-!
# Frozen Definitions for Non-Intersecting Ryser's Conjecture (1971)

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

end RyserNonIntersecting
