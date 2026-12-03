import Tihany.Defs

namespace Tihany

/-- **Erdős–Lovász Tihany Conjecture (1968, Erdős Problem #628) at parameters `(s, t)`:**
    Every finite simple graph with `χ(G) ≥ s + t - 1` and `ω(G) ≤ s + t - 2`
    partitions into two vertex-disjoint induced subgraphs with chromatic numbers
    at least `s` and `t`, respectively. -/
def Target_Tihany (s t : Nat) : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.ChromaticAtLeast (s + t - 1) →
    G.CliqueAtMost (s + t - 2) →
    G.IsTihanySplittable s t

/-- **HEADLINE 58-YEAR-OLD SMALLEST OPEN CASE (`(s, t) = (4, 4)`):**
    Every finite `K₇`-free graph with `χ(G) ≥ 7` splits into two disjoint `4`-chromatic subgraphs. -/
abbrev Target_Tihany_44 : Prop := Target_Tihany 4 4

/-- **SECOND SMALLEST 58-YEAR-OLD OPEN CASE (`(s, t) = (3, 6)`):**
    Every finite `K₈`-free graph with `χ(G) ≥ 8` splits into a `3`-chromatic and a `6`-chromatic subgraph. -/
abbrev Target_Tihany_36 : Prop := Target_Tihany 3 6

/-- **DISPROOF OF ERDŐS–LOVÁSZ TIHANY AT `(4, 4)` (Erdős Problem #628):** -/
def Target_Disprove_Tihany_44 : Prop := ¬Target_Tihany 4 4

/-- **DISPROOF OF ERDŐS–LOVÁSZ TIHANY AT `(3, 6)` (Erdős Problem #628):** -/
def Target_Disprove_Tihany_36 : Prop := ¬Target_Tihany 3 6

/-- **FULL ERDŐS–LOVÁSZ TIHANY CONJECTURE (1968):** -/
def Target_Tihany_All : Prop :=
  ∀ s t : Nat, 2 ≤ s → 2 ≤ t → Target_Tihany s t

/-- Calibration target: Brown–Jung (1969) `(3, 3)` (`χ ≥ 5`, `K₅`-free). -/
abbrev Target_Tihany_33 : Prop := Target_Tihany 3 3

/-- Calibration target: Stiebitz (1987) `(3, 5)` (`χ ≥ 7`, `K₇`-free). -/
abbrev Target_Tihany_35 : Prop := Target_Tihany 3 5

/-- High-clique milestone for `(4, 4)`: all `K₇`-free `7`-chromatic graphs with `ω(G) ≥ 5` (or `= 6`). -/
def Target_Tihany_44_WithK5 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.ChromaticAtLeast 7 → G.CliqueAtMost 6 → G.HasClique 5 → G.IsTihanySplittable 4 4

/-- High-clique milestone for `(4, 4)`: all `K₇`-free `7`-chromatic graphs with `ω(G) ≥ 4`. -/
def Target_Tihany_44_WithK4 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.ChromaticAtLeast 7 → G.CliqueAtMost 6 → G.HasClique 4 → G.IsTihanySplittable 4 4

end Tihany
