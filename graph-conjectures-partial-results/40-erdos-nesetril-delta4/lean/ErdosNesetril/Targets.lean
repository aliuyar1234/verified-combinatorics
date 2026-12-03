import ErdosNesetril.Defs

namespace ErdosNesetril

/-- General strong edge-coloring bound: every finite simple graph with maximum degree `≤ Δ`
    admits a strong `k`-edge-coloring (`χ'_s(G) ≤ k`). -/
def Target_StrongEdgeColoring (Δ k : Nat) : Prop :=
  ∀ (n : Nat) (G : FinGraph n), G.MaxDegAtMost Δ → G.HasStrongEdgeColoring k

/-- **HEADLINE 41-YEAR-OLD OPEN CONJECTURE (Erdős–Nešetřil 1985 / Erdős Problem #149, Δ = 4):**
    Every finite simple graph with maximum degree at most 4 admits a strong 20-edge-coloring.
    (Best known upper bound: 21 by Huang, Santana, and Yu, 2018; sharp lower bound: 20 via `C₅ ⊠ E₂`.) -/
abbrev Target_ErdosNesetril_Delta4 : Prop :=
  Target_StrongEdgeColoring 4 20

/-- **DISPROOF OF ERDŐS–NEŠETŘIL (Δ = 4) / ERDŐS PROBLEM #149:**
    Existence of a finite simple graph with `Δ ≤ 4` requiring at least 21 strong edge colors. -/
def Target_Disprove_ErdosNesetril_Delta4 : Prop :=
  ¬Target_ErdosNesetril_Delta4

/-- Calibration / first Lean 4 formalization of Huang–Santana–Yu (2018):
    every finite simple graph with `Δ ≤ 4` admits a strong 21-edge-coloring. -/
abbrev Target_HSY2018_Delta4 : Prop :=
  Target_StrongEdgeColoring 4 21

/-- Open subclass milestone: strong 20-edge-coloring for all triangle-free `Δ ≤ 4` graphs. -/
def Target_ErdosNesetril_Delta4_TriangleFree : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.MaxDegAtMost 4 → G.TriangleFree → G.HasStrongEdgeColoring 20

/-- Open subclass milestone: strong 20-edge-coloring for all girth `≥ 5` `Δ ≤ 4` graphs. -/
def Target_ErdosNesetril_Delta4_Girth5 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.MaxDegAtMost 4 → G.TriangleFree → G.C4Free → G.HasStrongEdgeColoring 20

/-- **BONUS 33-YEAR-OLD OPEN CONJECTURE (Brualdi–Quinn 1993, Δ = 4):**
    Every finite bipartite graph with maximum degree at most 4 admits a strong 16-edge-coloring. -/
def Target_BrualdiQuinn_Delta4 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.MaxDegAtMost 4 → G.IsBipartite → G.HasStrongEdgeColoring 16

end ErdosNesetril
