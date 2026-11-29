import ErdosGyarfas.Targets

namespace ErdosGyarfas.Local

variable {n : Nat} {G : FinGraph n}

abbrev Edge (G : FinGraph n) (a b : Fin n) := G.adj a b = true

theorem reverse {a b : Fin n} (h : Edge G a b) : Edge G b a := by
  change G.adj b a = true
  rw [G.symm b a]
  exact h

theorem distinct {a b : Fin n} (h : Edge G a b) : a ≠ b := by
  rintro rfl
  simp [Edge, G.loopless] at h

theorem neighborOutside (v : Fin n) (xs : List (Fin n)) (h : xs.length < G.deg v) :
    ∃ w, Edge G v w ∧ w ∉ xs := by
  apply Classical.byContradiction
  intro hn
  let ns := (List.finRange n).filter (G.adj v)
  have nd : ns.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : ns ⊆ xs := by
    intro w hw
    apply Classical.byContradiction
    intro hm
    exact hn ⟨w, (List.mem_filter.mp hw).2, hm⟩
  exact Nat.not_le_of_lt h (nd.length_le_of_subset sub)

theorem cycleFromList (xs : List (Fin n)) (h : 3 ≤ xs.length) (hd : xs.Nodup)
    (ha : ∀ i : Fin xs.length, Edge G xs[i.val]
      (xs.get ⟨(i.val + 1) % xs.length, Nat.mod_lt _ (by omega)⟩)) : G.HasCycleOfLen xs.length := by
  refine ⟨h, fun i => xs[i.val], ?_, ha⟩
  intro i j he
  apply Fin.ext
  have hp := List.pairwise_iff_getElem.mp hd
  apply Classical.byContradiction
  intro hn
  rcases Nat.lt_or_gt_of_ne hn with hl | hg
  · exact hp _ _ i.isLt j.isLt hl he
  · exact hp _ _ j.isLt i.isLt hg he.symm

theorem cycle4 (x0 x1 x2 x3 : Fin n)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d23 : x2 ≠ x3)
    (e0 : Edge G x0 x1)
    (e1 : Edge G x1 x2)
    (e2 : Edge G x2 x3)
    (e3 : Edge G x3 x0)
    : G.HasCycleOfLen 4 := by
  apply cycleFromList [x0, x1, x2, x3] (by simp)
  · simp [List.nodup_cons, *]
  · simp only [List.length_cons, List.length_nil, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨e0, e1, e2, e3, True.intro⟩

theorem cycle8 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
    (d01 : x0 ≠ x1)
    (d02 : x0 ≠ x2)
    (d03 : x0 ≠ x3)
    (d04 : x0 ≠ x4)
    (d05 : x0 ≠ x5)
    (d06 : x0 ≠ x6)
    (d07 : x0 ≠ x7)
    (d12 : x1 ≠ x2)
    (d13 : x1 ≠ x3)
    (d14 : x1 ≠ x4)
    (d15 : x1 ≠ x5)
    (d16 : x1 ≠ x6)
    (d17 : x1 ≠ x7)
    (d23 : x2 ≠ x3)
    (d24 : x2 ≠ x4)
    (d25 : x2 ≠ x5)
    (d26 : x2 ≠ x6)
    (d27 : x2 ≠ x7)
    (d34 : x3 ≠ x4)
    (d35 : x3 ≠ x5)
    (d36 : x3 ≠ x6)
    (d37 : x3 ≠ x7)
    (d45 : x4 ≠ x5)
    (d46 : x4 ≠ x6)
    (d47 : x4 ≠ x7)
    (d56 : x5 ≠ x6)
    (d57 : x5 ≠ x7)
    (d67 : x6 ≠ x7)
    (e0 : Edge G x0 x1)
    (e1 : Edge G x1 x2)
    (e2 : Edge G x2 x3)
    (e3 : Edge G x3 x4)
    (e4 : Edge G x4 x5)
    (e5 : Edge G x5 x6)
    (e6 : Edge G x6 x7)
    (e7 : Edge G x7 x0)
    : G.HasCycleOfLen 8 := by
  apply cycleFromList [x0, x1, x2, x3, x4, x5, x6, x7] (by simp)
  · simp [List.nodup_cons, *]
  · simp only [List.length_cons, List.length_nil, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, True.intro⟩

end ErdosGyarfas.Local
