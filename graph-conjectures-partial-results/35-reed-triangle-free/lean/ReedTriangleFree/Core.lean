import ReedTriangleFree.Combine

namespace ReedTriangleFree
namespace FinGraph
variable {n : Nat} (G : FinGraph n)

/-- A two-coloring on the core extends over vertices of degree at most one. -/
theorem extend_bipartite_leaves (high : Fin n → Bool) (c : Fin n → Fin 2)
    (proper : ∀ u v, high u = true → high v = true → G.adj u v = true → c u ≠ c v)
    (leaf : ∀ u, high u = false → G.deg u ≤ 1) : G.Colorable 2 := by
  classical
  have uniqueNeighbor (u v w) (hu : high u = false) (ev : G.adj u v = true)
      (ew : G.adj u w = true) : v = w := by
    apply Classical.byContradiction
    intro ne
    have nd : [v,w].Nodup := by simp [ne]
    have sub : [v,w] ⊆ G.neighbors u := by
      intro x hx
      rcases List.mem_cons.mp hx with eq|rest
      · simpa [eq] using ev
      · have eq : x = w := by simpa using rest
        simpa [eq] using ew
    have two := nd.length_le_of_subset sub
    have one : (G.neighbors u).length ≤ 1 := leaf _ hu
    simp at two
    omega
  let tip (u v : Fin n) : Fin 2 := if high v then (c v).rev else if u.val < v.val then 0 else 1
  let f (u : Fin n) : Fin 2 := if high u then c u else
    if h : ∃ v, G.adj u v = true then tip u (Classical.choose h) else 0
  have atTip (u v) (hu : high u = false) (ev : G.adj u v = true) : f u = tip u v := by
    have ex : ∃ w, G.adj u w = true := ⟨v,ev⟩
    simp [f,hu,ex,uniqueNeighbor _ _ _ hu (Classical.choose_spec ex) ev]
  have flip : ∀ a : Fin 2, a.rev ≠ a := by decide
  refine ⟨f,fun u v e => ?_⟩
  have er := (G.symm v u).trans e
  have ne : u.val ≠ v.val := by intro eq; have he := Fin.ext eq; simp [he,G.loopless] at e
  cases hu : high u <;> cases hv : high v
  · rw [atTip u v hu e,atTip v u hv er]
    simp only [tip,hu,hv,Bool.false_eq_true,↓reduceIte]
    split <;> split <;> first | decide | omega
  · rw [atTip u v hu e]
    simpa [tip,hv,f] using flip (c v)
  · rw [atTip v u hv er]
    simpa [tip,hu,f] using Ne.symm (flip (c u))
  · simpa [f,hu,hv] using proper u v hu hv e

end FinGraph

/-- Degree-six Reed holds when the vertices of degree six induce a bipartite graph. -/
theorem delta6_of_bipartite_degree6 {n : Nat} (G : FinGraph n) (ht : G.TriangleFree)
    (hd : G.MaxDegAtMost 6)
    (core : (G.restrict fun u => decide (G.deg u = 6)).Colorable 2) : G.Colorable 5 := by
  let high := fun v => decide (G.deg v = 6)
  let budget := fun v => if high v then 2 else 1
  obtain ⟨s,hs⟩ := G.lovasz_partition (fun _ => 3) budget (by
    intro v
    have := hd v
    by_cases eq : G.deg v = 6 <;> simp [budget,high,eq] <;> omega)
  apply delta6_of_bipartite_removal ht s
  · obtain ⟨c,hc⟩ := core
    apply (G.restrict s).extend_bipartite_leaves high c
    · intro u v hu hv e
      apply hc
      change high u = true at hu
      simp only [FinGraph.restrict,Bool.and_eq_true] at e ⊢
      exact ⟨⟨e.1.1,hu⟩,hv⟩
    · intro u hu
      have bound := hs u
      cases su : s u <;> simp_all [G.deg_restrict,budget]
  · intro u
    have bound := hs u
    cases su : s u <;> simp_all [G.deg_restrict,FinGraph.neighborsIn]

/-- Degree-five Reed holds if no edge joins two vertices of degree five. -/
theorem delta5_of_independent_degree5 {n : Nat} (G : FinGraph n) (ht : G.TriangleFree)
    (hd : G.MaxDegAtMost 5)
    (core : ∀ u v, G.deg u = 5 → G.deg v = 5 → G.adj u v = false) : G.Colorable 4 := by
  let budget := fun v => if G.deg v = 5 then 1 else 0
  obtain ⟨s,hs⟩ := G.lovasz_partition (fun _ => 3) budget (by
    intro v
    have := hd v
    by_cases e : G.deg v = 5 <;> simp [budget,e] <;> omega)
  let keep := fun v => !s v
  apply G.extend_independent (s := keep)
  · apply brooks_delta3 n _ (G.triangleFree_restrict ht _)
    intro u
    have bound := hs u
    cases su : s u <;> simp_all [G.deg_restrict,keep,FinGraph.neighborsIn]
  · intro u v hu hv
    have su : s u = true := by simpa [keep] using hu
    have sv : s v = true := by simpa [keep] using hv
    have low (x y) (hx : s x = true) (hy : s y = true) (small : G.deg x ≠ 5) :
        G.adj x y = false := by
      apply G.zero_neighbors_independent (s := s) x y
      simpa [hx,hy,budget,small] using hs x
    by_cases du : G.deg u = 5
    · by_cases dv : G.deg v = 5
      · exact core u v du dv
      · exact (G.symm _ _).trans (low v u sv su dv)
    · exact low u v su sv du

end ReedTriangleFree
