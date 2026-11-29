import LinearArboricity.Defs

namespace LinearArboricity

/-!
# Frozen Benchmark Targets — Linear Arboricity Conjecture at Δ = 7 (1981)

DO NOT MODIFY THIS FILE OR `Defs.lean` AFTER THE BASELINE COMMIT.

Conjecture (Akiyama, Exoo, and Harary, 1981):
Every finite simple graph `G` with maximum degree `Δ` satisfies
`la(G) ≤ ⌈(Δ + 1) / 2⌉`.

Solved for `Δ ∈ {1, 2, 3, 4, 5, 6, 8, 10}` (Akiyama–Exoo–Harary 1981,
Enomoto–Péroche 1984, Guldan 1986), for all bipartite graphs, and for all planar graphs.
`Δ = 7` (`la(G) ≤ 4`) has been the **smallest open maximum degree in the world for 45 years**.
-/

/-- Calibration (Akiyama–Exoo–Harary 1981): `Δ ≤ 3 → la(G) ≤ 2`. -/
def Target_LAC_Delta3 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 3 → LinearArboricityAtMost G 2

/-- Calibration (Akiyama–Exoo–Harary 1981): `Δ ≤ 4 → la(G) ≤ 3`. -/
def Target_LAC_Delta4 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 4 → LinearArboricityAtMost G 3

/-- Baseline 5-forest upper bound at `Δ = 7` (1 forest away from the conjecture). -/
def Target_LAC_Delta7_Five : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → LinearArboricityAtMost G 5

/-- Calibration: bipartite graphs with `Δ ≤ 7` satisfy `la(G) ≤ 4`. -/
def Target_LAC_Delta7_Bipartite : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → Bipartite G → LinearArboricityAtMost G 4

/-- Major milestone: Class-1 (7-edge-colorable) graphs with `Δ ≤ 7` satisfy `la(G) ≤ 4`. -/
def Target_LAC_Delta7_Class1 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → EdgeColorable G 7 → LinearArboricityAtMost G 4

/-- Major milestone: girth `≥ 5` graphs with `Δ ≤ 7` satisfy `la(G) ≤ 4`. -/
def Target_LAC_Delta7_Girth5 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → GirthAtLeast G 5 → LinearArboricityAtMost G 4

/-- Major milestone: triangle-free graphs with `Δ ≤ 7` satisfy `la(G) ≤ 4`. -/
def Target_LAC_Delta7_TriangleFree : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → TriangleFree G → LinearArboricityAtMost G 4

/-- Major milestone: `K₄`-free graphs with `Δ ≤ 7` satisfy `la(G) ≤ 4`. -/
def Target_LAC_Delta7_K4Free : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → K4Free G → LinearArboricityAtMost G 4

/-- THE 45-YEAR-OLD SMALLEST OPEN CASE OF THE LINEAR ARBORICITY CONJECTURE:
Every finite simple graph with `Δ ≤ 7` has `la(G) ≤ 4`. -/
def Target_LAC_Delta7 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), DegreeAtMost G 7 → LinearArboricityAtMost G 4

/-- Equivalent regular reduction: every 7-regular graph has `la(G) ≤ 4`. -/
def Target_LAC_7Regular : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n), Regular G 7 → LinearArboricityAtMost G 4

/-- Disproof target: a finite graph of maximum degree `≤ 7` with `la(G) > 4`. -/
def Target_LAC_Delta7_Counterexample : Prop := ¬ Target_LAC_Delta7

end LinearArboricity
