import TuzaSplit.Books

namespace TuzaSplit

def AtMostTwoNeighbors (G : FinGraph n) (x : Fin n) : Prop :=
  ∃ y z, ∀ w, G.adj x w = true → w = y ∨ w = z

private theorem only_two {G : FinGraph n} {x y z} (h : AtMostTwoNeighbors G x)
    (ne : y ≠ z) (hy : G.adj x y = true) (hz : G.adj x z = true) :
    ∀ w, G.adj x w = true → w = y ∨ w = z := by
  obtain ⟨a,b,h⟩ := h
  intro w hw
  rcases h y hy with rfl|rfl <;> rcases h z hz with h'|h' <;> grind

private def OnTri (x : Fin n) (t : Triangle n) :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

private theorem neighbor_or_self {G : FinGraph n} {x y : Fin n} {t : Triangle n}
    (ht : G.IsTri t) (hx : OnTri x t) (hy : OnTri y t) :
    y = x ∨ G.adj x y = true := by
  have ⟨_,_,ab,bc,ac⟩ := ht
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> grind [G.symm]

private theorem triangle_unique {t u : Triangle n}
    (hu : u.1 < u.2.1 ∧ u.2.1 < u.2.2)
    (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (h : ∀ w, OnTri w u → OnTri w t) : u = t := by
  have ha := h u.1 (Or.inl rfl)
  have hb := h u.2.1 (.inr (.inl rfl))
  have hc := h u.2.2 (.inr (.inr rfl))
  obtain ⟨a,b,c⟩ := t
  obtain ⟨i,j,k⟩ := u
  simp only [OnTri] at ha hb hc
  rcases ha with rfl|rfl|rfl <;> rcases hb with h|h|h <;> rcases hc with h'|h'|h' <;>
    simp_all <;> omega

private theorem unique_at {G : FinGraph n} {t u : Triangle n} {x : Fin n}
    (ht : G.IsTri t) (hu : G.IsTri u) (xt : OnTri x t) (xu : OnTri x u)
    (low : AtMostTwoNeighbors G x) : u = t := by
  apply triangle_unique ⟨hu.1,hu.2.1⟩ ⟨ht.1,ht.2.1⟩
  intro w hw
  rcases neighbor_or_self hu xu hw with rfl|adj
  · exact xt
  have ⟨ab,bc,h₁,h₂,h₃⟩ := ht
  rcases xt with rfl|rfl|rfl
  · rcases only_two low (by exact Fin.ne_of_lt bc) h₁ h₃ w adj with h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rw [G.symm] at h₁
    rcases only_two low (Fin.ne_of_lt (Nat.lt_trans ab bc)) h₁ h₂ w adj with h|h
    · exact .inl h
    · exact .inr (.inr h)
  · rw [G.symm] at h₂ h₃
    rcases only_two low (Fin.ne_of_lt ab) h₃ h₂ w adj with h|h
    · exact .inl h
    · exact .inr (.inl h)

private theorem endpoints {u : Triangle n} {e : Edge n} (h : e ∈ triEdges u) :
    OnTri e.1 u ∧ OnTri e.2 u := by
  simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [OnTri]

/-- A triangle through a vertex of degree at most two has its opposite edge as a book base. -/
theorem book_of_low_degree (G : FinGraph n) (t : Triangle n) (ht : G.IsTri t)
    (low : AtMostTwoNeighbors G t.1 ∨ AtMostTwoNeighbors G t.2.1 ∨ AtMostTwoNeighbors G t.2.2) :
    HasBookBase G t := by
  have aux (x : Fin n) (e : Edge n) (hx : OnTri x t) (hlo : AtMostTwoNeighbors G x)
      (he : e ∈ triEdges t) (other : ∀ f ∈ triEdges t, f = e ∨ f.1 = x ∨ f.2 = x) :
      HasBookBase G t := by
    refine ⟨e,he,fun u hu hn => ?_⟩
    apply Classical.byContradiction
    intro h
    apply hn
    intro f hf hf'
    rcases other f hf with rfl|h₁|h₂
    · exact h hf'
    · obtain rfl := unique_at ht hu hx (h₁ ▸ (endpoints hf').1) hlo
      exact h he
    · obtain rfl := unique_at ht hu hx (h₂ ▸ (endpoints hf').2) hlo
      exact h he
  rcases low with ha|hb|hc
  · apply aux t.1 (t.2.1,t.2.2) (.inl rfl) ha
    all_goals simp [triEdges]
  · apply aux t.2.1 (t.1,t.2.2) (.inr (.inl rfl)) hb
    all_goals simp [triEdges]
  · apply aux t.2.2 (t.1,t.2.1) (.inr (.inr rfl)) hc
    all_goals simp [triEdges]

end TuzaSplit
