namespace CaccettaHaggkvist

/-- A finite oriented graph (simple directed graph with no self-loops and no 2-cycles / digons)
    on vertex set `Fin n`. -/
structure OrientedGraph (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, arc u u = false
  asymm : ∀ u v : Fin n, arc u v = true → arc v u = false

/-- Out-degree of vertex `v` in `G`. -/
def OrientedGraph.outDeg {n : Nat} (G : OrientedGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.arc v u)).length

/-- In-degree of vertex `v` in `G`. -/
def OrientedGraph.inDeg {n : Nat} (G : OrientedGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.arc u v)).length

/-- `G` contains a directed triangle `u → v → w → u`. -/
def OrientedGraph.HasDirectedTriangle {n : Nat} (G : OrientedGraph n) : Prop :=
  ∃ u v w : Fin n,
    G.arc u v = true ∧ G.arc v w = true ∧ G.arc w u = true

/-- `G` has minimum out-degree at least `p / q * n`, written without division as `p * n ≤ q * outDeg v`. -/
def OrientedGraph.MinOutDegRatio {n : Nat} (G : OrientedGraph n) (p q : Nat) : Prop :=
  ∀ v : Fin n, p * n ≤ q * G.outDeg v

/-- A general finite simple digraph (allowing 2-cycles, forbidding self-loops) on `Fin n`. -/
structure SimpleDigraph (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, arc u u = false

def SimpleDigraph.outDeg {n : Nat} (G : SimpleDigraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.arc v u)).length

/-- `G` contains a directed cycle of length 2 or 3. -/
def SimpleDigraph.HasDirectedCycleLe3 {n : Nat} (G : SimpleDigraph n) : Prop :=
  (∃ u v : Fin n, G.arc u v = true ∧ G.arc v u = true) ∨
  (∃ u v w : Fin n, G.arc u v = true ∧ G.arc v w = true ∧ G.arc w u = true)

end CaccettaHaggkvist
