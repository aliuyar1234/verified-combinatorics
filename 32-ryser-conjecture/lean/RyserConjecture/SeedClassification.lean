import RyserConjecture.AllSeedCoverage
import RyserConjecture.CatalogMembers
import RyserConjecture.OrbitDistinct.Theorem

namespace RyserConjecture.Replay

/-- The catalog contains exactly one orbit representative for every admissible
six-row projected matching. `catalogMember` verifies admissibility of all
5,919 representatives themselves. -/
theorem six_seed_orbit_classification (s : SixSeed) (hs : s.admissible) :
    ∃ i : Fin 5919, Nonempty (OrbitInvariant.Action s.board (orbitBoard6 i)) ∧
      ∀ j : Fin 5919, Nonempty (OrbitInvariant.Action s.board (orbitBoard6 j)) → j = i := by
  obtain ⟨i,hi,⟨T⟩⟩ := allSeedCoverage s hs
  refine ⟨⟨i,hi⟩,⟨T⟩,?_⟩
  rintro j ⟨U⟩
  apply Fin.ext
  exact (OrbitInvariant.representative_id j j.isLt).symm.trans
    ((OrbitInvariant.identify_eq U).symm.trans ((OrbitInvariant.identify_eq T).trans
      (OrbitInvariant.representative_id i hi)))

/-- The same exact classification on arbitrary natural-number vertex names.
The two distinguished columns may use any six distinct names. -/
theorem six_projected_matching_classification (H : PartiteHypergraph 6 6)
    (intersect : H.IsIntersecting)
    (four : ∀ a b, H.edge a 4 = H.edge b 4 → a = b)
    (five : ∀ a b, H.edge a 5 = H.edge b 5 → a = b) :
    ∃ i : Fin 5919,
      Nonempty (OrbitInvariant.Action ((List.finRange 6).map (values H)) (orbitBoard6 i)) ∧
      ∀ j : Fin 5919,
        Nonempty (OrbitInvariant.Action ((List.finRange 6).map (values H)) (orbitBoard6 j)) → j = i := by
  classical
  let label (p : Fin 6) (v : Nat) : Fin 6 :=
    if h : ∃ a, H.edge a p = v then h.choose else 0
  let s : SixSeed := fun a p => label p (H.edge a p)
  have get (a p) : H.edge (s a p) p = H.edge a p := by
    have h : ∃ b, H.edge b p = H.edge a p := ⟨a,rfl⟩
    simpa only [s,label,dite_eq_left h] using h.choose_spec
  have eq (a b p) : H.edge a p = H.edge b p ↔ s a p = s b p :=
    ⟨congrArg (label p), fun e => (get a p).symm.trans
      ((congrArg (fun t => H.edge t p) e).trans (get b p))⟩
  have hs : s.admissible := by
    refine ⟨fun a => ⟨four _ _ (get a 4),five _ _ (get a 5)⟩,?_⟩
    intro a b
    obtain ⟨p,e⟩ := intersect a b
    exact ⟨p,(eq a b p).mp e⟩
  let raw := (List.finRange 6).map (values H)
  have same (a b : Fin 6) (p : Fin 4) :
      seedEntry raw a p = seedEntry raw b p ↔
      seedEntry s.board a p = seedEntry s.board b p := by
    let j : Fin 6 := ⟨p.val,by omega⟩
    have e : H.edge a j = H.edge b j ↔ (s a j).val = (s b j).val :=
      (eq a b j).trans ⟨congrArg Fin.val,Fin.ext⟩
    simpa [raw,values,seedEntry,atPart,SixSeed.board,j,a.isLt,b.isLt,
      show p.val < 6 by omega] using e
  have transfer (B : Board) :
      Nonempty (OrbitInvariant.Action raw B) ↔ Nonempty (OrbitInvariant.Action s.board B) := by
    constructor
    · rintro ⟨T⟩
      exact ⟨⟨T.row,T.part,T.rowPerm,T.partPerm,T.rowInj,fun a b p =>
        (same _ _ _).symm.trans (T.pattern a b p)⟩⟩
    · rintro ⟨T⟩
      exact ⟨⟨T.row,T.part,T.rowPerm,T.partPerm,T.rowInj,fun a b p =>
        (same _ _ _).trans (T.pattern a b p)⟩⟩
  obtain ⟨i,hi,unique⟩ := six_seed_orbit_classification s hs
  exact ⟨i,(transfer _).mpr hi,fun j hj => unique j ((transfer _).mp hj)⟩

end RyserConjecture.Replay
