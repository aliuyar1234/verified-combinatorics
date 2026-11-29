namespace Folkman

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v : Fin n, adj u v → adj v u
  loopless : ∀ v : Fin n, ¬ adj v v

/-- `G` contains no complete subgraph on 4 vertices (`K₄`-free). -/
def K4Free {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ a b c d : Fin n,
    G.adj a b → G.adj a c → G.adj a d →
    G.adj b c → G.adj b d → ¬ G.adj c d

/-- Under symmetric 2-edge-coloring `col`, `G` contains a monochromatic triangle (`K₃`).
By `G.loopless`, `G.adj a b ∧ G.adj b c ∧ G.adj a c` implies `a, b, c` are pairwise distinct. -/
def HasMonoTriangle {n : Nat} (G : SimpleGraph n) (col : Fin n → Fin n → Bool) : Prop :=
  ∃ (a b c : Fin n) (k : Bool),
    G.adj a b ∧ G.adj b c ∧ G.adj a c ∧
    col a b = k ∧ col b c = k ∧ col a c = k

/-- `G → (3, 3)^e`: every symmetric 2-edge-coloring of `G` contains a monochromatic triangle. -/
def ArrowsTriangles {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ col : Fin n → Fin n → Bool,
    (∀ u v : Fin n, col u v = col v u) → HasMonoTriangle G col

/-- Upper bound `F_e(3, 3; 4) ≤ n`: there exists an `n`-vertex `K₄`-free graph that arrows
triangles in 2 edge colors. -/
def FolkmanUpper (n : Nat) : Prop :=
  ∃ G : SimpleGraph n, K4Free G ∧ ArrowsTriangles G

/-- Lower bound `F_e(3, 3; 4) > n`: every `n`-vertex `K₄`-free graph admits a 2-edge-coloring
with no monochromatic triangle. -/
def FolkmanLower (n : Nat) : Prop :=
  ∀ G : SimpleGraph n, K4Free G → ¬ ArrowsTriangles G

end Folkman
