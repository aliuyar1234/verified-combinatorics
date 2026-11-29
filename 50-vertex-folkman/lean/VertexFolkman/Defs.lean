namespace VertexFolkman

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace FinGraph

/-- `G` contains no `K₄` clique. (Looplessness forces all 4 vertices distinct.) -/
def IsK4Free {n : Nat} (G : FinGraph n) : Prop :=
  ∀ a b c d : Fin n,
    ¬(G.adj a b = true ∧ G.adj a c = true ∧ G.adj a d = true ∧
      G.adj b c = true ∧ G.adj b d = true ∧ G.adj c d = true)

/-- `G` contains no `K₅` clique. (Looplessness forces all 5 vertices distinct.) -/
def IsK5Free {n : Nat} (G : FinGraph n) : Prop :=
  ∀ a b c d e : Fin n,
    ¬(G.adj a b = true ∧ G.adj a c = true ∧ G.adj a d = true ∧ G.adj a e = true ∧
      G.adj b c = true ∧ G.adj b d = true ∧ G.adj b e = true ∧
      G.adj c d = true ∧ G.adj c e = true ∧ G.adj d e = true)

/-- Every 2-coloring of the vertices of `G` produces a monochromatic triangle (`K₃`). -/
def VertexArrows2Triangles {n : Nat} (G : FinGraph n) : Prop :=
  ∀ col : Fin n → Bool,
    ∃ a b c : Fin n,
      G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true ∧
      col a = col b ∧ col b = col c

/-- Every 3-coloring of the vertices of `G` produces a monochromatic triangle (`K₃`). -/
def VertexArrows3Triangles {n : Nat} (G : FinGraph n) : Prop :=
  ∀ col : Fin n → Fin 3,
    ∃ a b c : Fin n,
      G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true ∧
      col a = col b ∧ col b = col c

/-- Every 2-coloring of the vertices of `G` produces a monochromatic `K₄`. -/
def VertexArrows2K4 {n : Nat} (G : FinGraph n) : Prop :=
  ∀ col : Fin n → Bool,
    ∃ a b c d : Fin n,
      G.adj a b = true ∧ G.adj a c = true ∧ G.adj a d = true ∧
      G.adj b c = true ∧ G.adj b d = true ∧ G.adj c d = true ∧
      col a = col b ∧ col b = col c ∧ col c = col d

end FinGraph

/-- Upper bound `F_v(3, 3; 4) ≤ n`. -/
def Fv334Upper (n : Nat) : Prop :=
  ∃ G : FinGraph n, G.IsK4Free ∧ G.VertexArrows2Triangles

/-- Upper bound `F_v(3, 3, 3; 4) ≤ n`. -/
def Fv3334Upper (n : Nat) : Prop :=
  ∃ G : FinGraph n, G.IsK4Free ∧ G.VertexArrows3Triangles

/-- Upper bound `F_v(4, 4; 5) ≤ n`. -/
def Fv445Upper (n : Nat) : Prop :=
  ∃ G : FinGraph n, G.IsK5Free ∧ G.VertexArrows2K4

end VertexFolkman
