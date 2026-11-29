import RyserConjecture.Defs

namespace RyserConjecture.PartiteHypergraph

private def Covers (H : PartiteHypergraph r m) (S : List (Fin r × Nat)) (L : List (Fin m)) :=
  ∀ a ∈ L, ∃ p ∈ S, H.edge a p.1 = p.2

private theorem pairCover (H : PartiteHypergraph r m) (part : Fin r) (hm : H.MatchingAtMost ν)
    (L : List (Fin m)) (nd : L.Nodup) : ∃ S, 2*S.length ≤ L.length+ν ∧ Covers H S L := by
  classical
  induction hn : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases hh : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ H.EdgesIntersect a b
    · obtain ⟨a,ha,b,hb,ne,i,he⟩ := hh
      let R := (L.erase a).erase b
      have hb' := (List.mem_erase_of_ne ne.symm).2 hb
      have len : R.length + 2 = n := by
        dsimp [R]
        have h₁ := List.length_erase_of_mem ha
        have h₂ := List.length_erase_of_mem hb'
        have h₃ := List.length_pos_of_mem hb'
        omega
      obtain ⟨S,hs,hit⟩ := ih R.length (by omega) R ((nd.erase _).erase _) rfl
      refine ⟨(i,H.edge a i)::S,by simp; omega,?_⟩
      intro x hx
      by_cases xa : x=a
      · exact ⟨_,List.mem_cons_self,by subst x; rfl⟩
      by_cases xb : x=b
      · exact ⟨_,List.mem_cons_self,by subst x; exact he.symm⟩
      obtain ⟨p,hp,h⟩ := hit x ((List.mem_erase_of_ne xb).2 ((List.mem_erase_of_ne xa).2 hx))
      exact ⟨p,List.mem_cons_of_mem _ hp,h⟩
    · have small : L.length ≤ ν := by
        apply Classical.byContradiction
        intro big
        let f (i : Fin (ν+1)) := L[i.val]'(by omega)
        apply hm
        refine ⟨f,fun i j ne eq => hh ⟨_,List.getElem_mem ..,_,List.getElem_mem ..,?_,eq⟩⟩
        intro hij
        apply ne
        apply Fin.ext
        have e := congrArg (L.idxOf ·) hij
        simpa only [f,nd.idxOf_getElem] using e
      let c (a : Fin m) := (part,H.edge a part)
      exact ⟨L.map c,by simp; omega,fun a ha => ⟨c a,List.mem_map_of_mem ha,rfl⟩⟩

private theorem indexOutside (S : List (Fin m)) (short : S.length < m) : ∃ j, j ∉ S := by
  apply Classical.byContradiction
  intro h
  have sub : List.finRange m ⊆ S := fun x _ => Classical.byContradiction (fun no => h ⟨x,no⟩)
  have := (List.nodup_finRange m).length_le_of_subset sub
  simp at this
  omega

private theorem smallNeighborhood (H : PartiteHypergraph r m)
    (hm : H.MatchingAtMost ν) (N : Fin m → List (Fin m)) (bound : ∀ a, (N a).length ≤ d)
    (contains : ∀ a b, H.EdgesIntersect a b → b ∈ N a) : m ≤ d*ν := by
  classical
  apply Classical.byContradiction
  intro big
  have build (n : Nat) (hn : n ≤ ν+1) : ∃ f : Fin n → Fin m,
      ∀ i j, i ≠ j → ¬H.EdgesIntersect (f i) (f j) := by
    induction n with
    | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      let S := (List.finRange n).flatMap fun i => N (f i)
      have num (L : List (Fin n)) : (L.flatMap fun i => N (f i)).length ≤ d*L.length := by
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
          have := bound (f a)
          omega
      have hlen : S.length ≤ d*n := by simpa [S] using num (List.finRange n)
      have hle := Nat.mul_le_mul_left d (show n ≤ ν by omega)
      obtain ⟨b,hb⟩ := indexOutside S (by omega)
      have out (i) : ¬ H.EdgesIntersect (f i) b :=
        fun he => hb (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,contains _ _ he⟩)
      let g (i : Fin (n+1)) := if h : i.val < n then f ⟨i.val,h⟩ else b
      refine ⟨g,?_⟩
      intro i j ne hi
      unfold g at hi
      split at hi <;> split at hi
      · exact hf _ _ (fun e => ne (Fin.ext (congrArg (Fin.val (n := n)) e))) hi
      · exact out _ hi
      · obtain ⟨p,h⟩ := hi
        exact out _ ⟨p,h.symm⟩
      · exact ne (Fin.ext (by omega))
  exact hm (build (ν+1) (Nat.le_refl _))

/-- A four-partite hypergraph of matching number at most three with at most
seventeen rows admits a nine-vertex transversal. -/
theorem four_three_small (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 3) (small : m ≤ 17) :
    H.HasTransversalAtMost 9 := by
  classical
  let L := List.finRange m
  by_cases short : m ≤ 16
  · obtain ⟨S,hs,hit⟩ := pairCover H 0 hm L (List.nodup_finRange m)
    have len : L.length=m := List.length_finRange
    exact ⟨S,by omega,fun a => hit a (List.mem_finRange a)⟩
  by_cases triple : ∃ (i : Fin 4) (a b c : Fin m), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      H.edge a i = H.edge b i ∧ H.edge a i = H.edge c i
  · obtain ⟨i,a,b,c,hab,hac,hbc,eb,ec⟩ := triple
    let R := ((L.erase a).erase b).erase c
    have h₁ : a ∈ L := List.mem_finRange a
    have h₂ : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).2 (List.mem_finRange b)
    have h₃ : c ∈ (L.erase a).erase b := (List.mem_erase_of_ne hbc.symm).2
      ((List.mem_erase_of_ne hac.symm).2 (List.mem_finRange c))
    have rlen : R.length = 14 := by
      simp [R,List.length_erase_of_mem h₃,List.length_erase_of_mem h₂,List.length_erase_of_mem h₁,L]
      omega
    obtain ⟨S,hs,hit⟩ := pairCover H 0 hm R ((((List.nodup_finRange m).erase _).erase _).erase _)
    refine ⟨(i,H.edge a i)::S,by simp; omega,?_⟩
    intro x
    by_cases xa : x=a
    · exact ⟨_,List.mem_cons_self,by subst x; rfl⟩
    by_cases xb : x=b
    · exact ⟨_,List.mem_cons_self,by subst x; exact eb.symm⟩
    by_cases xc : x=c
    · exact ⟨_,List.mem_cons_self,by subst x; exact ec.symm⟩
    obtain ⟨p,hp,he⟩ := hit x ((List.mem_erase_of_ne xc).2 ((List.mem_erase_of_ne xb).2
      ((List.mem_erase_of_ne xa).2 (List.mem_finRange x))))
    exact ⟨_,List.mem_cons_of_mem _ hp,he⟩
  · let other (a : Fin m) (i : Fin 4) :=
      if h : ∃ b, a ≠ b ∧ H.edge a i = H.edge b i then Classical.choose h else a
    let N (a : Fin m) := a :: (List.finRange 4).map (other a)
    have bound (a) : (N a).length ≤ 5 := by simp [N]
    have h := smallNeighborhood H hm N bound (by
      intro a b ⟨i,eq⟩
      by_cases e : a=b
      · exact List.mem_cons.mpr (Or.inl e.symm)
      · have ex : ∃ b, a ≠ b ∧ H.edge a i = H.edge b i := ⟨b,e,eq⟩
        have spec := Classical.choose_spec ex
        have eb : other a i = b := by
          dsimp [other]
          rw [dite_eq_left ex]
          apply Classical.byContradiction
          intro ne
          exact triple ⟨i,a,Classical.choose ex,b,spec.1,e,ne,spec.2,eq⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,eb⟩)))
    omega

end RyserConjecture.PartiteHypergraph
