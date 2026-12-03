import GallaiPath.Defs

namespace GallaiPath.Solution

private theorem chainCut {n} (G : FinGraph n) (l : List (Fin n)) (x) (r)
    (h : G.ChainAdj (l ++ x :: r)) : G.ChainAdj l ∧ G.ChainAdj r := by
  have tail (a : Fin n) (p : List (Fin n)) (hp : G.ChainAdj (a :: p)) : G.ChainAdj p := by
    cases p with
    | nil => trivial
    | cons b p => exact hp.2
  induction l with
  | nil => exact ⟨trivial,tail x r h⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨trivial, (ih h.2).2⟩
    | cons b l =>
      have cut := ih h.2
      exact ⟨⟨h.1,cut.1⟩,cut.2⟩

private theorem constantBranch {n} {G : FinGraph n} {x : Fin n} {α : Type}
    (label : Fin n → α)
    (barrier : ∀ u v, G.adj u v = true → u ≠ x → v ≠ x → label u = label v)
    (p : List (Fin n)) (h : G.ChainAdj p) (avoid : x ∉ p) :
    ∀ u ∈ p, ∀ v ∈ p, label u = label v := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      have ab := barrier a b h.1 (by grind) (by grind)
      have tail := ih h.2 (by grind)
      grind

/-- After deleting a cut vertex, a simple path visits at most two of the
    resulting branches. Labels need only be constant across surviving edges. -/
theorem path_at_cut_vertex {n} {G : FinGraph n} (x : Fin n) {α : Type}
    (label : Fin n → α)
    (barrier : ∀ u v, G.adj u v = true → u ≠ x → v ≠ x → label u = label v)
    (p : List (Fin n)) (hp : G.IsSimplePath p) {a b c : Fin n}
    (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p) (ax : a ≠ x) (bx : b ≠ x) (cx : c ≠ x) :
    label a = label b ∨ label b = label c ∨ label c = label a := by
  by_cases hit : x ∈ p
  · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hit
    have cut := chainCut G l x r hp.2
    have nd := List.nodup_append.mp hp.1
    have left := constantBranch label barrier l cut.1 (by grind)
    have right := constantBranch label barrier r cut.2 (by grind)
    grind
  · exact Or.inl (constantBranch label barrier p hp.2 hit a ha b hb)

private def branch (v : Fin 22) := (v.val-1) / 7
private abbrev port (v : Fin 22) := (v.val-1) % 7 < 2

/-- Three copies of a seven-clique with one edge missing. A common new
    vertex joins both ends of each missing edge. -/
def sixRegularCutGraph : FinGraph 22 where
  adj u v := decide (u ≠ v ∧ ((u = 0 ∧ port v) ∨ (v = 0 ∧ port u) ∨
    (u ≠ 0 ∧ v ≠ 0 ∧ branch u = branch v ∧ ¬(port u ∧ port v))))
  loopless v := by simp
  symm u v := by grind

/-- A single simple path need not meet every degree-six vertex, even when
    the graph is connected and every vertex has degree exactly six. -/
theorem six_regular_peeling_obstruction :
    sixRegularCutGraph.IsConnected ∧ (∀ v, sixRegularCutGraph.degree v = 6) ∧
    ¬∃ p, sixRegularCutGraph.IsSimplePath p ∧ ∀ v, sixRegularCutGraph.degree v = 6 → v ∈ p := by
  let G := sixRegularCutGraph
  have degree : ∀ v, G.degree v = 6 := by decide
  have radius : ∀ v : Fin 22, v = 0 ∨ G.adj v 0 = true ∨
      ∃ w, G.adj v w = true ∧ G.adj w 0 = true := by decide
  have prepend (u v : Fin 22) (h : G.Reach 0 v) : G.Reach u v := by
    rcases radius u with rfl | edge | ⟨w,e,f⟩
    · exact h
    · exact .step edge h
    · exact .step e (.step f h)
  refine ⟨?_,degree,?_⟩
  · intro u v
    apply prepend
    rcases radius v with rfl | e | ⟨w,e,f⟩
    · exact .refl _
    · exact .step ((G.symm ..).trans e) (.refl _)
    · exact .step ((G.symm ..).trans f) (.step ((G.symm ..).trans e) (.refl _))
  · rintro ⟨p,hp,hits⟩
    have barrier (u v : Fin 22) (e : G.adj u v = true) (hu : u ≠ 0) (hv : v ≠ 0) :
        branch u = branch v := by
      simp [G,sixRegularCutGraph,hu,hv] at e
      grind
    have eq := path_at_cut_vertex 0 branch barrier p hp (hits 1 (degree _))
      (hits 8 (degree _)) (hits 15 (degree _)) (by decide) (by decide) (by decide)
    exact (by decide : ¬(branch 1 = branch 8 ∨ branch 8 = branch 15 ∨ branch 15 = branch 1)) eq

end GallaiPath.Solution
