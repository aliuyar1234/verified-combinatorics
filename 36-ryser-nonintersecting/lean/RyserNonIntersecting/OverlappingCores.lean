import RyserNonIntersecting.FiveIncidence

namespace RyserNonIntersecting
open PartiteHypergraph

namespace CoreOverlap

private abbrev Vertex := Fin 5 × Nat

private def usesVertex (H : PartiteHypergraph 5 m) (A : List (Fin m)) (v : Vertex) :=
  ∃ a ∈ A, H.edge a v.1 = v.2

private def meetsAll (H : PartiteHypergraph 5 m) (A : List (Fin m)) (e : Fin m) :=
  ∀ a ∈ A, H.EdgesIntersect e a

private def vertices (H : PartiteHypergraph 5 m) (e : Fin m) : List Vertex :=
  (List.finRange 5).map (fun p => (p,H.edge e p))

private theorem vertex_mem (H : PartiteHypergraph 5 m) (e : Fin m) (p : Fin 5) :
    (p,H.edge e p) ∈ vertices H e := List.mem_map_of_mem (List.mem_finRange p)

private theorem counts (l : List Vertex) (p : Vertex → Bool) :
    (l.filter p).length + (l.filter (fun v => !(p v))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] at * <;> omega

/-- Two four-cover cores sharing at most one vertex force an eight-cover
in every rank-five extension of matching number at most two. -/
theorem cover {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (A B : List (Fin m)) (z : Fin 5 × Nat)
    (shared : ∀ a ∈ A, ∀ b ∈ B, ∀ p, H.edge a p = H.edge b p → (p,H.edge a p) = z)
    (largeA : ¬(H.subgraph A).HasTransversalAtMost 3)
    (largeB : ¬(H.subgraph B).HasTransversalAtMost 3) : H.HasTransversalAtMost 8 := by
  classical
  have split (e) : meetsAll H A e ∨ meetsAll H B e := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ha,ea⟩ : ∃ a ∈ A, ¬H.EdgesIntersect e a := by
      apply Classical.byContradiction; intro h; exact no (.inl (fun a ha =>
        Classical.byContradiction fun ne => h ⟨a,ha,ne⟩))
    obtain ⟨b,hb,eb⟩ : ∃ b ∈ B, ¬H.EdgesIntersect e b := by
      apply Classical.byContradiction; intro h; exact no (.inr (fun b hb =>
        Classical.byContradiction fun ne => h ⟨b,hb,ne⟩))
    let belongs (v : Vertex) := decide (usesVertex H A v ∧ v ≠ z)
    let l := vertices H e
    let left := l.filter belongs
    let right := l.filter (fun v => !(belongs v))
    have len : left.length + right.length = 5 := by simpa [left,right,l,vertices] using counts l belongs
    have coverA : (H.subgraph A).HasTransversalAtMost (1 + left.length) := by
      refine ⟨z :: left,by simp [Nat.add_comm],fun j => ?_⟩
      let x := A[j.val]
      have hx : x ∈ A := List.getElem_mem ..
      change ∃ v ∈ z :: left, H.edge x v.1 = v.2
      by_cases meet : H.EdgesIntersect e x
      · obtain ⟨p,hp⟩ := meet
        let v : Vertex := (p,H.edge e p)
        by_cases vz : v = z
        · exact ⟨v,by simp [vz],hp.symm⟩
        · have u : usesVertex H A v := ⟨x,hx,hp.symm⟩
          exact ⟨v,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨vertex_mem ..,by simp [belongs,u,vz]⟩),hp.symm⟩
      · obtain ⟨p,hp⟩ := meet_of_common_disjoint hm meet eb
        exact ⟨(p,H.edge x p),by simp [shared x hx b hb p hp],rfl⟩
    have coverB : (H.subgraph B).HasTransversalAtMost (1 + right.length) := by
      refine ⟨z :: right,by simp [Nat.add_comm],fun j => ?_⟩
      let x := B[j.val]
      have hx : x ∈ B := List.getElem_mem ..
      change ∃ v ∈ z :: right, H.edge x v.1 = v.2
      by_cases meet : H.EdgesIntersect e x
      · obtain ⟨p,hp⟩ := meet
        let v : Vertex := (p,H.edge e p)
        have outside : ¬(usesVertex H A v ∧ v ≠ z) := by
          rintro ⟨⟨y,hy,eq⟩,ne⟩
          exact ne (by simpa [v,eq] using shared y hy x hx p (eq.trans hp))
        exact ⟨v,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨vertex_mem ..,by unfold belongs; rw [decide_eq_false outside]; rfl⟩),hp.symm⟩
      · obtain ⟨p,hp⟩ := meet_of_common_disjoint hm ea meet
        exact ⟨(p,H.edge a p),by simp [shared a ha x hx p hp],hp.symm⟩
    obtain ⟨s,hs,c⟩ := coverA
    obtain ⟨t,ht,d⟩ := coverB
    by_cases small : left.length ≤ 2
    · exact largeA ⟨s,by omega,c⟩
    · exact largeB ⟨t,by omega,d⟩
  have intersectClass (C D : List (Fin m))
      (big : ¬(H.subgraph C).HasTransversalAtMost 3)
      (other : ¬(H.subgraph D).HasTransversalAtMost 3)
      (cross : ∀ c ∈ C, ∀ d ∈ D, ∀ p, H.edge c p = H.edge d p → (p,H.edge c p) = z)
      (e f) (he : meetsAll H C e) (hf : meetsAll H C f) : H.EdgesIntersect e f := by
    apply Classical.byContradiction
    intro dis
    let outside (g) := (vertices H g).filter (fun v => !(decide (usesVertex H C v)))
    have short (g) (hg : meetsAll H C g) : (outside g).length ≤ 1 := by
      let inside := (vertices H g).filter (fun v => decide (usesVertex H C v))
      have len : inside.length + (outside g).length = 5 := by
        simpa [inside,outside,vertices] using counts (vertices H g) (fun v => decide (usesVertex H C v))
      apply Classical.byContradiction
      intro no
      apply big
      refine ⟨inside,by omega,fun j => ?_⟩
      obtain ⟨p,hp⟩ := hg C[j.val] (List.getElem_mem ..)
      exact ⟨(p,H.edge g p),List.mem_filter.mpr ⟨vertex_mem ..,decide_eq_true ⟨_,List.getElem_mem ..,hp.symm⟩⟩,hp.symm⟩
    apply other
    refine ⟨z :: (outside e ++ outside f),by have := short e he; have := short f hf; simp; omega,fun j => ?_⟩
    let d := D[j.val]
    have hd : d ∈ D := List.getElem_mem ..
    have hit (g) (h : H.EdgesIntersect d g) : ∃ v ∈ z :: outside g, H.edge d v.1 = v.2 := by
      obtain ⟨p,hp⟩ := h
      by_cases present : usesVertex H C (p,H.edge g p)
      · obtain ⟨c,hc,eq⟩ := present
        exact ⟨(p,H.edge c p),by simp [cross c hc d hd p (eq.trans hp.symm)],hp.trans eq.symm⟩
      · exact ⟨(p,H.edge g p),List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨vertex_mem ..,by simp [present]⟩),hp⟩
    by_cases yes : H.EdgesIntersect d e
    · obtain ⟨v,hv,eq⟩ := hit e yes
      exact ⟨v,by simp only [List.mem_cons,List.mem_append] at *; grind,eq⟩
    · have df : H.EdgesIntersect d f := Classical.byContradiction fun h => dis (meet_of_common_disjoint hm yes h)
      obtain ⟨v,hv,eq⟩ := hit f df
      exact ⟨v,by simp only [List.mem_cons,List.mem_append] at *; grind,eq⟩
  have reverse (b) (hb : b ∈ B) (a) (ha : a ∈ A) (p) (eq : H.edge b p = H.edge a p) :
      (p,H.edge b p) = z := by rw [eq]; exact shared a ha b hb p eq.symm
  have classCover (C : List (Fin m)) (hi : ∀ e f, meetsAll H C e → meetsAll H C f → H.EdgesIntersect e f) :
      ∃ s : List Vertex, s.length ≤ 4 ∧ ∀ e, meetsAll H C e → ∃ v ∈ s, H.edge e v.1 = v.2 := by
    let L := (List.finRange m).filter (fun e => decide (meetsAll H C e))
    have mem (e) : e ∈ L ↔ meetsAll H C e := by simp [L,List.mem_finRange]
    obtain ⟨s,hs,hits⟩ := intersecting_five _ (H.subgraph L)
      (fun i j => hi _ _ ((mem _).mp (List.getElem_mem ..)) ((mem _).mp (List.getElem_mem ..)))
    refine ⟨s,hs,fun e h => ?_⟩
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem _).mpr h)
    simpa [subgraph,eq] using hits ⟨j,hj⟩
  obtain ⟨s,hs,ha⟩ := classCover A (intersectClass A B largeA largeB shared)
  obtain ⟨t,ht,hb⟩ := classCover B (intersectClass B A largeB largeA reverse)
  refine ⟨s ++ t,by simp; omega,fun e => ?_⟩
  rcases split e with h|h
  · obtain ⟨v,hv,eq⟩ := ha e h
    exact ⟨v,List.mem_append_left _ hv,eq⟩
  · obtain ⟨v,hv,eq⟩ := hb e h
    exact ⟨v,List.mem_append_right _ hv,eq⟩

end CoreOverlap
end RyserNonIntersecting
