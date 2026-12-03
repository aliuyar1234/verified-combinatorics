namespace Tihany

/-- A simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace FinGraph

/-- Proper `k`-coloring of the whole graph `G`. -/
def HasColoring {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- Proper `k`-coloring of the induced subgraph of `G` on the subset `S : Fin n → Bool`. -/
def HasColoringOn {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (k : Nat) : Prop :=
  ∃ c : {v : Fin n // S v = true} → Fin k,
    ∀ u v : {v : Fin n // S v = true}, G.adj u.val v.val = true → c u ≠ c v

/-- Chromatic number of `G` is at least `k` (`χ(G) ≥ k`). -/
def ChromaticAtLeast {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∀ c : Nat, c < k → ¬G.HasColoring c

/-- Chromatic number of the induced subgraph `G[S]` is at least `k`. -/
def ChromaticOnAtLeast {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (k : Nat) : Prop :=
  ∀ c : Nat, c < k → ¬G.HasColoringOn S c

/-- `G` contains a clique of size `k` (`ω(G) ≥ k`). -/
def HasClique {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) ∧
    (∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true)

/-- Clique number of `G` is at most `k` (`ω(G) ≤ k`, i.e. `K_{k+1}`-free). -/
def CliqueAtMost {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ¬G.HasClique (k + 1)

/-- `G` is `(s, t)`-splittable: its vertex set partitions into `S` and `V \ S`
    with `χ(G[S]) ≥ s` and `χ(G[V \ S]) ≥ t`. -/
def IsTihanySplittable {n : Nat} (G : FinGraph n) (s t : Nat) : Prop :=
  ∃ S : Fin n → Bool,
    G.ChromaticOnAtLeast S s ∧ G.ChromaticOnAtLeast (fun v => !S v) t

end FinGraph

end Tihany
