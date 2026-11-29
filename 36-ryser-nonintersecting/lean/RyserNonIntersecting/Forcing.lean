import RyserNonIntersecting.Targets

namespace RyserNonIntersecting.PartiteHypergraph

theorem avoidingEdge {H : PartiteHypergraph r m} {t : Nat}
    (hn : ¬H.HasTransversalAtMost t) (S : List (Fin r × Nat)) (hs : S.length ≤ t) :
    ∃ a : Fin m, ∀ p ∈ S, H.edge a p.1 ≠ p.2 := by
  classical
  apply Classical.byContradiction
  intro h
  apply hn
  refine ⟨S, hs, fun a => ?_⟩
  apply Classical.byContradiction
  intro bad
  exact h ⟨a, fun p hp eq => bad ⟨p, hp, eq⟩⟩

private def exceptPart (H : PartiteHypergraph r m) (a : Fin m) (i : Fin r) :=
  ((List.finRange r).erase i).map (fun j => (j, H.edge a j))

private theorem exceptPart_length (H : PartiteHypergraph r m) (a : Fin m) (i : Fin r) :
    (exceptPart H a i).length = r - 1 := by
  simp [exceptPart, List.length_erase_of_mem (List.mem_finRange i)]

private theorem exceptPart_mem (H : PartiteHypergraph r m) (a : Fin m) {i j : Fin r}
    (hne : j ≠ i) : (j, H.edge a j) ∈ exceptPart H a i := by
  apply List.mem_map_of_mem
  exact (List.mem_erase_of_ne hne).2 (List.mem_finRange j)

/-- In each part there is a witness meeting the base edge exactly in that part. -/
theorem privateWitness {H : PartiteHypergraph r m} (hi : H.IsIntersecting)
    (hn : ¬H.HasTransversalAtMost (r-1)) (a : Fin m) (i : Fin r) :
    ∃ b, ∀ j, H.edge b j = H.edge a j ↔ j = i := by
  obtain ⟨b, hb⟩ := avoidingEdge hn _ (Nat.le_of_eq (exceptPart_length H a i))
  have fixed (j) (eq : H.edge b j = H.edge a j) : j = i := by
    apply Classical.byContradiction
    intro hne
    exact hb _ (exceptPart_mem H a hne) eq
  obtain ⟨k, hk⟩ := hi b a
  obtain rfl := fixed k hk
  exact ⟨b, fun j => ⟨fixed j, fun h => h ▸ hk⟩⟩

/-- At least two unequal coordinates separate any two unequal edge rows. -/
theorem secondDifference {H : PartiteHypergraph r m} (hi : H.IsIntersecting)
    (hn : ¬H.HasTransversalAtMost (r-1)) {a b : Fin m} {i : Fin r}
    (hne : H.edge a i ≠ H.edge b i) : ∃ j, j ≠ i ∧ H.edge a j ≠ H.edge b j := by
  obtain ⟨w, hw⟩ := privateWitness hi hn a i
  obtain ⟨j, hj⟩ := hi w b
  have hji : j ≠ i := by
    intro e
    subst j
    exact hne (((hw i).2 rfl).symm.trans hj)
  exact ⟨j, hji, fun eq => hji ((hw j).1 (hj.trans eq.symm))⟩

/-- Witnesses in different parts meet outside the base edge. -/
theorem witnessesMeetOutside {H : PartiteHypergraph r m} (hi : H.IsIntersecting)
    {a b d : Fin m} {i j : Fin r} (hne : i ≠ j)
    (hb : ∀ k, H.edge b k = H.edge a k ↔ k = i)
    (hd : ∀ k, H.edge d k = H.edge a k ↔ k = j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ H.edge b k = H.edge d k ∧ H.edge b k ≠ H.edge a k := by
  obtain ⟨k, hk⟩ := hi b d
  have hout : H.edge b k ≠ H.edge a k := fun eq =>
    hne (((hb k).1 eq).symm.trans ((hd k).1 (hk.symm.trans eq)))
  exact ⟨k, fun e => hout ((hb k).2 e), fun e => hout (hk.trans ((hd k).2 e)), hk, hout⟩

/-- A pair differing in just two parts forces both crossed orientations. -/
theorem crossedWitness {H : PartiteHypergraph r m} (hi : H.IsIntersecting)
    (hn : ¬H.HasTransversalAtMost (r-1)) {a b : Fin m} {p q : Fin r}
    (hp : H.edge a p ≠ H.edge b p)
    (hag : ∀ k, k ≠ p → k ≠ q → H.edge a k = H.edge b k) :
    ∃ w, (∀ k, H.edge w k = H.edge a k ↔ k = p) ∧ H.edge w q = H.edge b q := by
  obtain ⟨w, hw⟩ := privateWitness hi hn a p
  refine ⟨w, hw, ?_⟩
  obtain ⟨k, hk⟩ := hi w b
  have hkp : k ≠ p := by
    intro e
    subst k
    exact hp (((hw p).2 rfl).symm.trans hk)
  have ek : k = q := by
    apply Classical.byContradiction
    intro hkq
    exact hkp ((hw k).1 (hk.trans (hag k hkp hkq).symm))
  exact ek ▸ hk

end RyserNonIntersecting.PartiteHypergraph
