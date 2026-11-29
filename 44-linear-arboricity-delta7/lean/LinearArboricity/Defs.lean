namespace LinearArboricity

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v : Fin n, adj u v → adj v u
  loopless : ∀ v : Fin n, ¬ adj v v

/-- Every vertex of `G` has at most `d` neighbors. -/
def DegreeAtMost {n : Nat} (G : SimpleGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, ∃ S : List (Fin n), S.length ≤ d ∧ ∀ u : Fin n, G.adj v u → u ∈ S

/-- Every vertex of `G` has exactly `d` distinct neighbors. -/
def Regular {n : Nat} (G : SimpleGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, ∃ S : List (Fin n), S.Nodup ∧ S.length = d ∧ ∀ u : Fin n, u ∈ S ↔ G.adj v u

/-- `G` contains a simple cycle of length `k ≥ 3`. -/
def HasCycleOfLength {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  3 ≤ k ∧ ∃ v : Fin k → Fin n,
    (∀ i j : Fin k, i ≠ j → v i ≠ v j) ∧
    (∀ i : Fin k, G.adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))

/-- `G` contains at least one simple cycle (of length `≥ 3`). -/
def HasCycle {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ k : Nat, HasCycleOfLength G k

/-- `G` has girth at least `g` (no simple cycle of length `< g`). -/
def GirthAtLeast {n : Nat} (G : SimpleGraph n) (g : Nat) : Prop :=
  ∀ k : Nat, k < g → ¬ HasCycleOfLength G k

/-- `G` is triangle-free (contains no `K₃`). -/
def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c : Fin n, G.adj a b → G.adj b c → ¬ G.adj a c

/-- `G` is `K₄`-free. -/
def K4Free {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c d : Fin n,
    G.adj a b → G.adj a c → G.adj a d →
    G.adj b c → G.adj b d → ¬ G.adj c d

/-- `G` is bipartite (2-vertex-colorable). -/
def Bipartite {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ side : Fin n → Bool, ∀ u v : Fin n, G.adj u v → side u ≠ side v

/-- `G` admits a proper `k`-edge-coloring (so `EdgeColorable G Δ` means Class 1). -/
def EdgeColorable {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ col : Fin n → Fin n → Fin k,
    (∀ u v : Fin n, col u v = col v u) ∧
    (∀ u v w : Fin n, G.adj u v → G.adj u w → v ≠ w → col u v ≠ col u w)

/-- A linear forest is an acyclic simple graph of maximum degree at most `2`
(equivalently, a vertex-disjoint union of paths). -/
def IsLinearForest {n : Nat} (F : SimpleGraph n) : Prop :=
  DegreeAtMost F 2 ∧ ¬ HasCycle F

/-- `G` has linear arboricity at most `k`: its edge set can be partitioned into `k`
edge-disjoint linear forests `F 0, ..., F (k - 1)` (each a subgraph of `G`). -/
def LinearArboricityAtMost {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ F : Fin k → SimpleGraph n,
    (∀ c : Fin k, IsLinearForest (F c)) ∧
    (∀ c : Fin k, ∀ u v : Fin n, (F c).adj u v → G.adj u v) ∧
    (∀ c₁ c₂ : Fin k, ∀ u v : Fin n, (F c₁).adj u v → (F c₂).adj u v → c₁ = c₂) ∧
    (∀ u v : Fin n, G.adj u v → ∃ c : Fin k, (F c).adj u v)

end LinearArboricity
