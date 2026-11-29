import TreePacking.Certificates.Trees15
import TreePacking.Certificates.Orders

namespace TreePacking.Catalog.Data

private def firstFourteen (T : Family 15) : Family 14 := fun i => T ⟨i.val,by omega⟩

private def prefixInput {T : Family 15} (I : Input T trees15) : Input (firstFourteen T) trees where
  id k := if h : k = 15 then ⟨0,positive _⟩ else (I.id k).cast (by simp [trees15,h])
  copy i := by
    have h : i.val+1 ≠ 15 := by omega
    let k := i.val+1
    have E : trees15 k = trees k := ite_eq_right h
    have cp := I.copy ⟨i.val,by omega⟩
    change Nonempty (Copy (T ⟨i.val,_⟩) (bitEdge ((trees15 k).lookup (I.id k).val))) at cp
    rw [show (trees15 k).lookup (I.id k).val = (trees k).lookup (I.id k).val from
      congrArg (fun a : Masks => a.lookup (I.id k).val) E] at cp
    simp only [dite_eq_right h,Fin.getElem_fin,Fin.val_cast]
    exact cp

private theorem liftPrefix {T : Family 15} {ss m p}
    (bound : ∀ x ∈ ss, x ≤ 14) (a : Layout (firstFourteen T) ss m p) : Nonempty (Layout T ss m p) := by
  let f (i : Fin 15) (u : Fin (i.val+1)) := if h : i.val < 14 then a.f ⟨i.val,h⟩ u else 0
  have lt (i : Fin 15) (h : i.val+1 ∈ ss) : i.val < 14 := by have := bound _ h; omega
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · intro i h u; simpa [f,lt i h] using a.bound ⟨_,lt i h⟩ h u
  · intro i h u v eq; exact a.inj ⟨_,lt i h⟩ h _ _ (by simpa [f,lt i h] using eq)
  · intro i h u v e; simpa [f,lt i h] using a.edge ⟨_,lt i h⟩ h _ _ e
  · intro i j hi hj ne u v x y eu ex eq eq'
    exact a.sep ⟨_,lt i hi⟩ ⟨_,lt j hj⟩ hi hj (fun h => ne (Fin.ext (congrArg (Fin.val (n:=14)) h))) _ _ _ _ eu ex
      (by simpa [f,lt i hi,lt j hj] using eq) (by simpa [f,lt i hi,lt j hj] using eq')

theorem lower9 {T : Family 15} (I : Input T trees15) (j : Fin hosts9.size)
    (h : Allowed (hosts9.get j) (I.id 9)) : Can I 9 (hosts9.get j) := by
  obtain ⟨l⟩ := level9 (prefixInput I) j h
  exact liftPrefix (ss := sizes 9) (by intro x hx; simp [sizes] at hx; omega) l

theorem lower11 {T : Family 15} (I : Input T trees15) (j : Fin hosts11.size)
    (h : Allowed (hosts11.get j) (I.id 11)) : Can I 11 (hosts11.get j) := by
  obtain ⟨l⟩ := level11 (prefixInput I) j h
  exact liftPrefix (ss := sizes 11) (by intro x hx; simp [sizes] at hx; omega) l

theorem lower13 {T : Family 15} (I : Input T trees15) : Can I 13 (hosts13.get 0) := by
  obtain ⟨l⟩ := level13 (prefixInput I) ⟨0,by decide⟩ (Or.inl rfl)
  exact liftPrefix (ss := sizes 13) (by intro x hx; simp [sizes] at hx; omega) l

theorem lower14 {T : Family 15} (I : Input T trees15) : Can I 14 (hosts14.get 0) := by
  obtain ⟨l⟩ := level14 (prefixInput I) ⟨0,by decide⟩ (Or.inl rfl)
  exact liftPrefix (ss := sizes 14) (by intro x hx; simp [sizes] at hx; omega) l

end TreePacking.Catalog.Data
