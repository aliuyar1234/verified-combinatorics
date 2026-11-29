namespace AharoniBerger

/-- A collection of `n` matchings of size `m` in a bipartite multigraph with left vertex
set `Fin L` and right vertex set `Fin R`.

Each color `c : Fin n` consists of `m` edges `edge c i = (u, v)` whose left endpoints
are pairwise distinct and whose right endpoints are pairwise distinct (i.e., each color
class is a matching of size `m`). Parallel edges of different colors are allowed
(general bipartite multigraphs), matching the full Aharoni–Berger conjecture. -/
structure MatchingFamily (n m L R : Nat) where
  edge : Fin n → Fin m → Fin L × Fin R
  left_inj : ∀ c : Fin n, ∀ i j : Fin m, i ≠ j → (edge c i).1 ≠ (edge c j).1
  right_inj : ∀ c : Fin n, ∀ i j : Fin m, i ≠ j → (edge c i).2 ≠ (edge c j).2

/-- A matching family is simple (edge-disjoint matchings / simple bipartite graph) if no
two distinct colors share the same `(left, right)` edge pair. -/
def MatchingFamily.IsSimple {n m L R : Nat} (F : MatchingFamily n m L R) : Prop :=
  ∀ (c₁ c₂ : Fin n) (i j : Fin m), c₁ ≠ c₂ → F.edge c₁ i ≠ F.edge c₂ j

/-- A selection `pick : Fin n → Fin m` choosing one edge from each of the `n` matchings
forms a full rainbow matching of size `n` if all chosen left endpoints are pairwise
distinct and all chosen right endpoints are pairwise distinct. -/
def MatchingFamily.IsRainbowMatching {n m L R : Nat}
    (F : MatchingFamily n m L R) (pick : Fin n → Fin m) : Prop :=
  ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ →
    (F.edge c₁ (pick c₁)).1 ≠ (F.edge c₂ (pick c₂)).1 ∧
    (F.edge c₁ (pick c₁)).2 ≠ (F.edge c₂ (pick c₂)).2

/-- `F` contains a full rainbow matching of size `n`. -/
def MatchingFamily.HasRainbowMatching {n m L R : Nat}
    (F : MatchingFamily n m L R) : Prop :=
  ∃ pick : Fin n → Fin m, F.IsRainbowMatching pick

/-- `F` contains a partial rainbow matching of size `k` (using `k` distinct colors). -/
def MatchingFamily.HasPartialRainbow {n m L R : Nat}
    (F : MatchingFamily n m L R) (k : Nat) : Prop :=
  ∃ (col : Fin k → Fin n) (pick : Fin k → Fin m),
    (∀ a b : Fin k, a ≠ b → col a ≠ col b) ∧
    (∀ a b : Fin k, a ≠ b →
      (F.edge (col a) (pick a)).1 ≠ (F.edge (col b) (pick b)).1 ∧
      (F.edge (col a) (pick a)).2 ≠ (F.edge (col b) (pick b)).2)

/-- Every bipartite multigraph that is the union of `n` matchings of size `m` contains a
full rainbow matching of size `n`. -/
def AharoniBergerAt (n m : Nat) : Prop :=
  ∀ (L R : Nat) (F : MatchingFamily n m L R), F.HasRainbowMatching

/-- Simple-graph (edge-disjoint matchings) restriction of `AharoniBergerAt n m`. -/
def AharoniBergerSimpleAt (n m : Nat) : Prop :=
  ∀ (L R : Nat) (F : MatchingFamily n m L R), F.IsSimple → F.HasRainbowMatching

/-- The full Aharoni–Berger Conjecture (2009): for every `n`, any `n` matchings of size
`n + 1` in a bipartite multigraph contain a rainbow matching of size `n`. -/
def AharoniBergerConjecture : Prop :=
  ∀ n : Nat, AharoniBergerAt n (n + 1)

/-- The simple-graph (edge-disjoint) Aharoni–Berger Conjecture. -/
def AharoniBergerSimpleConjecture : Prop :=
  ∀ n : Nat, AharoniBergerSimpleAt n (n + 1)

end AharoniBerger
