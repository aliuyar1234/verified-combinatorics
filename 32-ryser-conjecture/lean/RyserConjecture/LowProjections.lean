import RyserConjecture.Induction
import RyserConjecture.Projection
import RyserConjecture.MaskReplay

namespace RyserConjecture

theorem ryser_r2_nu1 : Target_Ryser_Intersecting 2 := by
  intro m H hi
  apply Classical.byContradiction
  intro no
  obtain ⟨f,hf⟩ := PartiteHypergraph.projectedMatching_of_noCover (t := 1) no 0 1
  obtain ⟨p,e⟩ := hi (f 0) (f 1)
  have hp : p = 0 ∨ p = 1 := by omega
  have impossible : (0 : Fin 2) ≠ 1 := by decide
  rcases hp with rfl|rfl
  · exact impossible (hf.1 _ _ e)
  · exact impossible (hf.2 _ _ e)

open Replay in
theorem ryser_r3_nu1 : Target_Ryser_Intersecting 3 := by
  intro m H hi
  apply Classical.byContradiction
  intro no
  have closed : Model 3 1 [] → False :=
    maskCheck_sound 3 1 4 [] (.node [] [([0,0,0],.node [(0,0),(1,0)]
      [([1,1,0],.node [(0,0),(0,1)] [([2,2,0],.node [(2,0),(0,0)] [])])])]) (by decide +kernel)
  apply closed
  refine ⟨m,H,hi,no,?_,by simp⟩
  intro a b
  have coords (p : Fin 3) : p=0 ∨ p=1 ∨ p=2 := by omega
  have meet : H.edge a 0 = H.edge b 0 ∨ H.edge a 1 = H.edge b 1 ∨ H.edge a 2 = H.edge b 2 := by
    obtain ⟨p,h⟩ := hi a b
    rcases coords p with rfl|rfl|rfl <;> simp_all
  have other (p : Fin 3) (ne : H.edge a p ≠ H.edge b p) :
      (p≠0 ∧ H.edge a 0 ≠ H.edge b 0) ∨ (p≠1 ∧ H.edge a 1 ≠ H.edge b 1) ∨
        (p≠2 ∧ H.edge a 2 ≠ H.edge b 2) := by
    obtain ⟨j,hj,h⟩ := PartiteHypergraph.secondDifference hi no ne
    rcases coords j with rfl|rfl|rfl <;> simp_all [ne_comm]
  simp only [values,overlap,show List.finRange 3 = [0,1,2] by decide,
    List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left]
  by_cases e0 : H.edge a 0 = H.edge b 0 <;> by_cases e1 : H.edge a 1 = H.edge b 1 <;>
    by_cases e2 : H.edge a 2 = H.edge b 2 <;> simp_all
  all_goals first | have := other 0 e0; simp_all | have := other 1 e1; simp_all | have := other 2 e2; simp_all

theorem six_forces_three_projection {H : PartiteHypergraph 6 m}
    (hn : ¬ H.HasTransversalAtMost 5) (S : List (Fin 6 × Nat)) (hs : S.length ≤ 3)
    (parts : Fin 3 → Fin 6) :
    ∃ a b, (∀ v ∈ S, H.edge a v.1 ≠ v.2) ∧ (∀ v ∈ S, H.edge b v.1 ≠ v.2) ∧
      ∀ j, H.edge a (parts j) ≠ H.edge b (parts j) :=
  PartiteHypergraph.disjointProjection ryser_r3_nu1 hn S (by omega) parts

theorem six_forces_two_projection {H : PartiteHypergraph 6 m}
    (hn : ¬ H.HasTransversalAtMost 5) (S : List (Fin 6 × Nat)) (hs : S.length ≤ 4)
    (parts : Fin 2 → Fin 6) :
    ∃ a b, (∀ v ∈ S, H.edge a v.1 ≠ v.2) ∧ (∀ v ∈ S, H.edge b v.1 ≠ v.2) ∧
      ∀ j, H.edge a (parts j) ≠ H.edge b (parts j) :=
  PartiteHypergraph.disjointProjection ryser_r2_nu1 hn S (by omega) parts

end RyserConjecture
