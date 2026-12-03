import GallaiPath.Defs

namespace GallaiPath

/-- Calibration milestone (Yan 1998; Dean–Kouider 2000):
    every finite simple graph (not necessarily connected) decomposes into at most `⌊2n/3⌋` simple paths. -/
def Target_Gallai_TwoThirds : Prop :=
  ∀ (n : Nat) (G : FinGraph n), G.HasPathDecomp (2 * n / 3)

/-- Calibration milestone (Bonamy–Perrett 2019):
    every finite connected simple graph with `Δ(G) ≤ 5` decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_Delta5 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.MaxDegAtMost 5 → G.HasPathDecomp ((n + 1) / 2)

/-- Calibration milestone (Chu–Fan–Zhou 2022):
    every finite triangle-free simple graph decomposes into at most `⌊3n/5⌋` simple paths. -/
def Target_Gallai_TriangleFree_ThreeFifths : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsTriangleFree → G.HasPathDecomp (3 * n / 5)

/-- **HEADLINE OPEN FRONTIER #1 (Next Open Maximum Degree after Bonamy–Perrett 2019):**
    Every finite connected simple graph with `Δ(G) ≤ 6` decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_Delta6 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.MaxDegAtMost 6 → G.HasPathDecomp ((n + 1) / 2)

/-- **HEADLINE OPEN FRONTIER #1b (Eulerian Core of `Δ ≤ 6`):**
    Every finite connected Eulerian simple graph with `Δ(G) ≤ 6` decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_Eulerian_Delta6 : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.IsEulerian → G.MaxDegAtMost 6 → G.HasPathDecomp ((n + 1) / 2)

/-- **HEADLINE OPEN FRONTIER #2 (Smash the 28-Year-Old `⌊2n/3⌋` General Connected Bound!):**
    There exist rational slope `p / q < 2 / 3` and threshold `n₀` such that every connected simple graph
    on `n ≥ n₀` vertices decomposes into at most `⌊p * n / q⌋` simple paths. -/
def Target_Gallai_BeatTwoThirds : Prop :=
  ∃ (p q n₀ : Nat), 0 < q ∧ 3 * p < 2 * q ∧
    ∀ (n : Nat) (G : FinGraph n), n₀ ≤ n → G.IsConnected → G.HasPathDecomp (p * n / q)

/-- **CONCRETE GENERAL CONNECTED RECORD (`⌊3n/5⌋` for all connected `n ≥ 4`):** -/
def Target_Gallai_Connected_ThreeFifths : Prop :=
  ∀ (n : Nat) (G : FinGraph n), 4 ≤ n → G.IsConnected → G.HasPathDecomp (3 * n / 5)

/-- **HEADLINE OPEN FRONTIER #3 (Smash Chu–Fan–Zhou 2022 `⌊3n/5⌋` on Triangle-Free Graphs!):**
    There exist `p / q < 3 / 5` and threshold `n₀` such that every connected triangle-free simple graph
    on `n ≥ n₀` vertices decomposes into at most `⌊p * n / q⌋` simple paths. -/
def Target_Gallai_BeatThreeFifths_TriangleFree : Prop :=
  ∃ (p q n₀ : Nat), 0 < q ∧ 5 * p < 3 * q ∧
    ∀ (n : Nat) (G : FinGraph n), n₀ ≤ n → G.IsConnected → G.IsTriangleFree →
      G.HasPathDecomp (p * n / q)

/-- **HEADLINE OPEN FRONTIER #4 (All Connected Bipartite Graphs):**
    Every finite connected bipartite simple graph decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_Bipartite : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.IsBipartite → G.HasPathDecomp ((n + 1) / 2)

/-- **HEADLINE OPEN FRONTIER #5 (All Connected Triangle-Free Graphs):**
    Every finite connected triangle-free simple graph decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_TriangleFree : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.IsTriangleFree → G.HasPathDecomp ((n + 1) / 2)

/-- **HEADLINE OPEN FRONTIER #6 (4-Degenerate Graphs — Past 2024's 3-Degenerate Record):**
    Every finite connected 4-degenerate simple graph decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_4Degenerate : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.IsConnected → G.IsDegenerate 4 → G.HasPathDecomp ((n + 1) / 2)

/-- **FULL 60-YEAR-OLD OPEN CONJECTURE (Tibor Gallai 1966 / Erdős Problem #583):**
    Every finite connected simple graph on `n` vertices decomposes into at most `⌈n/2⌉` simple paths. -/
def Target_Gallai_Full : Prop :=
  ∀ (n : Nat) (G : FinGraph n), G.IsConnected → G.HasPathDecomp ((n + 1) / 2)

end GallaiPath
