namespace ErdosGyarfas

/-- A finite simple graph on `Fin n`, represented by a symmetric loopless adjacency function. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Degree of vertex `v` in `G`. -/
def FinGraph.deg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Minimum degree at least `d`. -/
def FinGraph.MinDegAtLeast {n : Nat} (G : FinGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, d ≤ G.deg v

/-- Maximum degree at most `d`. -/
def FinGraph.MaxDegAtMost {n : Nat} (G : FinGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, G.deg v ≤ d

/-- `G` is cubic (3-regular). -/
def FinGraph.IsCubic {n : Nat} (G : FinGraph n) : Prop :=
  ∀ v : Fin n, G.deg v = 3

/-- Number of vertices of degree exactly 3. -/
def FinGraph.deg3Count {n : Nat} (G : FinGraph n) : Nat :=
  ((List.finRange n).filter (fun v => decide (G.deg v = 3))).length

/-- `G` contains a simple cycle of exact length `L` (`L ≥ 3`). -/
def FinGraph.HasCycleOfLen {n : Nat} (G : FinGraph n) (L : Nat) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → Fin n,
    (∀ i j : Fin L, f i = f j → i = j) ∧
    (∀ i : Fin L, G.adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) = true)

/-- `L` is a power of two at least 4 (`2^k` for `k ≥ 2`). -/
def IsPow2AtLeast4 (L : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ L = 2 ^ k

/-- `G` satisfies the Erdős–Gyárfás conclusion: it has a simple cycle of length `2^k` (`k ≥ 2`). -/
def FinGraph.HasPow2Cycle {n : Nat} (G : FinGraph n) : Prop :=
  ∃ L : Nat, IsPow2AtLeast4 L ∧ G.HasCycleOfLen L

/-- `G` is `K_{1,m}`-free (no vertex has `m` pairwise nonadjacent neighbors). -/
def FinGraph.IsStarFree {n : Nat} (G : FinGraph n) (m : Nat) : Prop :=
  ¬∃ (u : Fin n) (s : Fin m → Fin n),
    (∀ i j : Fin m, s i = s j → i = j) ∧
    (∀ i : Fin m, G.adj u (s i) = true) ∧
    (∀ i j : Fin m, i ≠ j → G.adj (s i) (s j) = false)

/-- `G` is claw-free (`K_{1,3}`-free). -/
def FinGraph.IsClawFree {n : Nat} (G : FinGraph n) : Prop :=
  G.IsStarFree 3

/-- `G` contains an induced path on `k` vertices (`P_k`). -/
def FinGraph.HasInducedPath {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ i j : Fin k, f i = f j → i = j) ∧
    (∀ i j : Fin k, G.adj (f i) (f j) = true ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- `G` is `P_k`-free (contains no induced path on `k` vertices). -/
def FinGraph.IsPkFree {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ¬G.HasInducedPath k

/-- Every two distinct vertices have graph distance at most 2 (adjacent or share a common neighbor). -/
def FinGraph.HasDiamAtMost2 {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, u = v ∨ G.adj u v = true ∨ ∃ w : Fin n, G.adj u w = true ∧ G.adj w v = true

/-- Every two distinct vertices have graph distance at most 3. -/
def FinGraph.HasDiamAtMost3 {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n,
    u = v ∨ G.adj u v = true ∨
    (∃ w : Fin n, G.adj u w = true ∧ G.adj w v = true) ∨
    (∃ w₁ w₂ : Fin n, G.adj u w₁ = true ∧ G.adj w₁ w₂ = true ∧ G.adj w₂ v = true)

/-- `G` is a counterexample to Erdős–Gyárfás: nonempty, minimum degree `≥ 3`, and no `2^k`-cycle. -/
def FinGraph.IsEGCounterexample {n : Nat} (G : FinGraph n) : Prop :=
  0 < n ∧ G.MinDegAtLeast 3 ∧ ¬G.HasPow2Cycle

/-- `G` is a vertex-minimal counterexample to Erdős–Gyárfás. -/
def FinGraph.IsMinimalEGCounterexample {n : Nat} (G : FinGraph n) : Prop :=
  G.IsEGCounterexample ∧ ∀ m : Nat, m < n → ∀ H : FinGraph m, ¬H.IsEGCounterexample

end ErdosGyarfas
