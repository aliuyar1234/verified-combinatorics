import CaccettaHaggkvist.Defs

/-!
FROZEN TARGET SPECIFICATIONS FOR THE CACCETTA–HÄGGKVIST CONJECTURE (1978, r = 3).
DO NOT MODIFY THIS FILE OR `Defs.lean`.
Keep this file `sorry`-free; proofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace CaccettaHaggkvist

/-- Rational threshold `p / q` for the triangle Caccetta–Häggkvist problem (all finite orders `n ≥ 1`):
    every oriented graph on `n ≥ 1` vertices with `outDeg v ≥ (p / q) * n` has a directed triangle.
    Published 9-year world record: Hladký–Král'–Norin (2017), `0.3465` (`3465 / 10000`). -/
def Target_CH_Oriented (p q : Nat) : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : OrientedGraph n),
    G.MinOutDegRatio p q → G.HasDirectedTriangle

/-- Equivalent general simple-digraph formulation: every simple digraph on `n ≥ 1` vertices
    with `outDeg v ≥ (p / q) * n` has a directed cycle of length 2 or 3. -/
def Target_CH_Digraph (p q : Nat) : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : SimpleDigraph n),
    (∀ v : Fin n, p * n ≤ q * G.outDeg v) → G.HasDirectedCycleLe3

/-- Immediate equivalence: any oriented-graph threshold `p / q` yields the same simple-digraph threshold. -/
theorem target_oriented_implies_digraph {p q : Nat} (h : Target_CH_Oriented p q) :
    Target_CH_Digraph p q := by
  intro n hn G hdeg
  by_cases h2 : ∃ u v : Fin n, G.arc u v = true ∧ G.arc v u = true
  · exact Or.inl h2
  · right
    let G' : OrientedGraph n := {
      arc := G.arc
      loopless := G.loopless
      asymm := fun u v huv => by
        cases hvu : G.arc v u with
        | false => rfl
        | true => exact False.elim (h2 ⟨u, v, huv, hvu⟩)
    }
    exact h n hn G' hdeg

/-- **World Record Breaker (beats Hladký–Král'–Norin 2017 `0.3465` for ALL finite `n ≥ 1`):**
    There exist positive integers `p, q` with `10000 * p < 3465 * q` such that `Target_CH_Oriented p q`. -/
def Target_Beat_HKN2017 : Prop :=
  ∃ p q : Nat, 0 < q ∧ 10000 * p < 3465 * q ∧ Target_CH_Oriented p q

/-- **Full 48-Year-Old Caccetta–Häggkvist Conjecture (1978, r = 3):**
    Every finite simple digraph on `n ≥ 1` vertices with `outDeg v ≥ n / 3` has a directed cycle of length ≤ 3. -/
def Target_CaccettaHaggkvist_Triangle : Prop :=
  Target_CH_Digraph 1 3

end CaccettaHaggkvist
