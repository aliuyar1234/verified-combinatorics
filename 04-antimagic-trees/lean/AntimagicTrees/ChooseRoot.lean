import AntimagicTrees.TreeRoot

namespace AntimagicTrees

theorem adjacent_orientation {n} (T : FinTree n) (r a b : Fin n) (h : T.adj a b=true) :
    (parent T r a = b ∧ depth T r b < depth T r a) ∨
    (parent T r b = a ∧ depth T r a < depth T r b) := by
  have mem : orderedEdge a b ∈ T.edges := by
    have ne : a.val ≠ b.val := fun he => by
      have := Fin.ext he
      subst b
      simp [T.loopless] at h
    unfold orderedEdge
    split <;> simp [FinTree.edges, edgeList,List.mem_flatMap, T.symm b a, h] <;> omega
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((parentEdges_perm T r).mem_iff.mpr mem)
  have lt := (parent_spec T r w ((mem_nonroots ..).1 hw)).2
  unfold parentEdge orderedEdge at eq
  split at eq <;> split at eq <;> simp at eq <;> grind

theorem no_triangle {n} (T : FinTree n) {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    T.adj a b = false ∨ T.adj a c = false ∨ T.adj b c = false := by
  cases hab : T.adj a b <;> cases hac : T.adj a c <;> cases hbc : T.adj b c <;> simp
  rcases adjacent_orientation T a a b hab with h1 | h1 <;> rcases adjacent_orientation T a a c hac with h2 | h2 <;>
    rcases adjacent_orientation T a b c hbc with h3 | h3 <;> grind

/-- Among three degree-two vertices there is a root leaving precisely two nonadjacent
    one-child vertices. The root itself has two children. -/
theorem choose_three_root {n} (T : FinTree n) (count : T.deg2Count=3) :
    ∃ r a b : Fin n, r ≠ a ∧ r ≠ b ∧ a ≠ b ∧ T.adj a b = false ∧
      (children T r r).length=2 ∧
      ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b := by
  let ds := (List.finRange n).filter fun v => T.deg v == 2
  have hlen : ds.length=3 := count
  have arr : ∃ a b c, ds=[a,b,c] := by
    cases h : ds with
    | nil => simp_all
    | cons a tail =>
      cases tail with
      | nil => simp_all
      | cons b tail =>
        cases tail with
        | nil => simp_all
        | cons c tail =>
          have empty : tail=[] := by
            have len := hlen; rw [h] at len
            apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at len; omega
          subst tail
          exact ⟨a,b,c,rfl⟩
  obtain ⟨x,y,z,eq⟩ := arr
  have nd : ds.Nodup := (List.nodup_finRange n).filter _
  rw [eq] at nd
  simp at nd
  have deg (v) : T.deg v=2 ↔ v=x ∨ v=y ∨ v=z := by
    have H : v ∈ ds ↔ T.deg v=2 := by simp [ds]
    rw [eq] at H
    simpa using H.symm
  have solve (r a b : Fin n) (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b) (na : T.adj a b=false)
      (d : ∀ v, T.deg v=2 ↔ v=r ∨ v=a ∨ v=b) :
      r ≠ a ∧ r ≠ b ∧ a ≠ b ∧ T.adj a b=false ∧ (children T r r).length=2 ∧
        ∀ v, (children T r v).length=1 ↔ v=a ∨ v=b := by
    have dr := (d r).2 (.inl rfl)
    have root := degree_children T r r
    simp at root
    refine ⟨ra,rb,ab,na,by omega,?_⟩
    intro v
    by_cases vr : v=r
    · subst v; simp [ra,rb]; omega
    · have formula := degree_children T r v
      simp [vr] at formula
      have iff := d v
      simp [vr] at iff
      omega
  rcases no_triangle T nd.1.1 nd.1.2 nd.2 with h | h | h
  · exact ⟨z,x,y,solve z x y (Ne.symm nd.1.2) (Ne.symm nd.2) nd.1.1 h
      (fun v => by rw [deg]; grind)⟩
  · exact ⟨y,x,z,solve y x z (Ne.symm nd.1.1) nd.2 nd.1.2 h
      (fun v => by rw [deg]; grind)⟩
  · exact ⟨x,y,z,solve x y z nd.1.1 nd.1.2 nd.2 h deg⟩

end AntimagicTrees
