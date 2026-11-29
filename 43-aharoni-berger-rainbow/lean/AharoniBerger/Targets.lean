import AharoniBerger.Defs

namespace AharoniBerger

/-!
# Frozen Benchmark Targets — Aharoni–Berger Rainbow Matching Conjecture (2009)

DO NOT MODIFY THIS FILE OR `Defs.lean` AFTER THE BASELINE COMMIT.

Conjecture (Aharoni & Berger, 2009; generalizes Ryser–Brualdi–Stein 1967):
Every bipartite multigraph which is the union of `n` matchings, each of size `n + 1`,
contains a rainbow matching of size `n`.
-/

/-- Calibration: `n = 2` (2 matchings of size 3). -/
def Target_AB_n2 : Prop := AharoniBergerAt 2 3

/-- Calibration: `n = 3` (3 matchings of size 4). -/
def Target_AB_n3 : Prop := AharoniBergerAt 3 4

/-- Exact multigraph case `n = 4` (4 matchings of size 5 — 20 edges total). -/
def Target_AB_n4 : Prop := AharoniBergerAt 4 5

/-- Exact multigraph case `n = 5` (5 matchings of size 6 — 30 edges total). -/
def Target_AB_n5 : Prop := AharoniBergerAt 5 6

/-- Exact multigraph case `n = 6` (6 matchings of size 7 — 42 edges total). -/
def Target_AB_n6 : Prop := AharoniBergerAt 6 7

/-- Exact simple-graph (edge-disjoint) case `n = 4`. -/
def Target_AB_Simple_n4 : Prop := AharoniBergerSimpleAt 4 5

/-- Exact simple-graph (edge-disjoint) case `n = 5`. -/
def Target_AB_Simple_n5 : Prop := AharoniBergerSimpleAt 5 6

/-- Exact simple-graph (edge-disjoint) case `n = 6`. -/
def Target_AB_Simple_n6 : Prop := AharoniBergerSimpleAt 6 7

/-- Classic Drisko / Aharoni–Berger (2009) theorem: `2n - 1` matchings of size `n`
contain a rainbow matching of size `n`. -/
def Target_Drisko_Bipartite : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (L R : Nat) (F : MatchingFamily (2 * n - 1) n L R),
    F.HasPartialRainbow n

/-- Global non-asymptotic bound beating Aharoni–Kotlar–Ziv (2017)'s `3/2 * n + 1`:
a strict slope `p / q < 3 / 2` with explicit additive constant `C` for every `n ≥ 1`. -/
def Target_AB_Beat_3Half : Prop :=
  ∃ (p q C : Nat), 0 < q ∧ 2 * p < 3 * q ∧
    ∀ n : Nat, 1 ≤ n → AharoniBergerAt n ((p * n) / q + C)

/-- Full Aharoni–Berger Conjecture for all `n` (multigraphs). -/
def Target_AB_Full : Prop := AharoniBergerConjecture

/-- Full Aharoni–Berger Conjecture for all `n` (simple / edge-disjoint matchings). -/
def Target_AB_Simple_Full : Prop := AharoniBergerSimpleConjecture

/-- Disproof target: a finite multigraph counterexample to Aharoni–Berger. -/
def Target_AB_Counterexample : Prop := ¬ AharoniBergerConjecture

/-- Disproof target: a finite simple-graph counterexample to Aharoni–Berger. -/
def Target_AB_Simple_Counterexample : Prop := ¬ AharoniBergerSimpleConjecture

end AharoniBerger
