import RyserNonIntersecting.FiveSize
import RyserNonIntersecting.OverlappingCores
import RyserNonIntersecting.WhiteInduction
import RyserNonIntersecting.WhiteColorable
import RyserNonIntersecting.FiveSeven
import RyserNonIntersecting.FiveIncidence
import RyserNonIntersecting.WhiteClasses.Complete
import RyserNonIntersecting.ProjectionObstructions
import RyserNonIntersecting.MixedProjection
import RyserNonIntersecting.Cores
import RyserNonIntersecting.Planes
import RyserNonIntersecting.RankFive
import RyserNonIntersecting.ColorClasses
import RyserNonIntersecting.FiniteWitness

namespace RyserNonIntersecting

/-- Baseline sanity theorem: a hypergraph with 0 edges has an empty transversal. -/
theorem empty_transversal (r t : Nat) (H : PartiteHypergraph r 0) : H.HasTransversalAtMost t :=
  ⟨[], Nat.zero_le t, fun a => Fin.elim0 a⟩

open PartiteHypergraph

theorem ryser_r5_nu1 : Target_Ryser_r5_nu1 :=
  fun m H hm => intersecting_five m H (intersecting_of_one hm)

theorem ryser_r4_nu2 : Target_Ryser_r4_nu2 := White.four_two

theorem cover_nine {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2) :
    H.HasTransversalAtMost 9 := cover_step (k := 1) (t := 4) ryser_r5_nu1 hm

theorem cover_ten {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3) :
    H.HasTransversalAtMost 10 := cover_step (k := 2) (t := 6) ryser_r4_nu2 hm

theorem tight_residual_five {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (e : Fin m) :
    (H.residual e).HasTransversalAtMost 4 ∧ ¬(H.residual e).HasTransversalAtMost 3 :=
  ⟨ryser_r5_nu1 _ _ (residual_matching hm e),fun h => no (lift_residual_cover h)⟩

theorem tight_residual_four {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 9) (e : Fin m) :
    (H.residual e).HasTransversalAtMost 6 ∧ ¬(H.residual e).HasTransversalAtMost 5 :=
  ⟨ryser_r4_nu2 _ _ (residual_matching hm e),fun h => no (lift_residual_cover h)⟩

/-- The disjointness graph of at least one tight residual is not bipartite. -/
theorem nonbipartite_residual {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 9) :
    ∃ e, ∀ c : Fin (H.disjointRows e).length → Bool,
      ¬ (∀ a b, c a = c b → (H.residual e).EdgesIntersect a b) := by
  obtain ⟨e,f,proj,_⟩ := White.obstruction_four_three hm no
  exact ⟨e,White.no_two_classes f proj (tight_residual_four hm no e).2⟩

theorem separated_five {H : PartiteHypergraph 5 m} (C : SeparatedCores H k)
    (hm : H.MatchingAtMost k) : H.HasTransversalAtMost (k*4) :=
  C.cover (by decide) hm intersecting_five

theorem separated_four {H : PartiteHypergraph 4 m} (C : SeparatedCores H k)
    (hm : H.MatchingAtMost k) : H.HasTransversalAtMost (k*3) := by
  apply C.cover (by decide) hm
  intro n G hi
  apply Classical.byContradiction
  intro no
  obtain ⟨f,proj⟩ := projectedMatching_of_noCover no 0 1
  obtain ⟨S,hs,hit⟩ := White.projectionLemma hi f proj
  exact no ⟨S,by omega,hit⟩

theorem residual_without_mixed_core {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 9) : ∃ e, ¬Nonempty (MixedCore.Embedding (H.residual e)) := by
  obtain ⟨e,f,proj,_⟩ := White.obstruction_four_three hm no
  exact ⟨e,fun ⟨core⟩ => MixedCore.excludes_seven core (residual_matching hm e) f proj⟩

/-- A thirteen-edge counterexample to the proposed rank-five projection lemma. -/
theorem proj5_counterexample : ∃ H : PartiteHypergraph 5 13, H.IsIntersecting ∧
    (∃ f : Fin 5 → Fin 13, H.ProjectedMatching 0 1 f) ∧
    H.HasTransversalAtMost 4 ∧ ¬H.HasTransversalAtMost 3 := by
  obtain ⟨hi,proj,no⟩ := ProjectionFive.counterexample
  exact ⟨_,hi,proj,intersecting_five _ _ hi,no⟩

/-- Seven rows disjoint on the first pair of parts save a vertex in rank four. -/
theorem White7 {R : PartiteHypergraph 4 m} (hm : R.MatchingAtMost 2)
    (f : Fin 7 → Fin m) (hf : R.ProjectedMatching 0 1 f) : R.HasTransversalAtMost 5 :=
  WhiteSearch.whiteSeven hm f hf

theorem ryser_r4_nu3 : Target_Ryser_r4_nu3 := by
  intro m H hm
  apply Classical.byContradiction
  intro no
  obtain ⟨e,f,proj,_⟩ := White.obstruction_four_three hm no
  exact no (lift_residual_cover (White7 (residual_matching hm e) f proj))

/-- Removing one edge leaves the proved matching-three case. -/
theorem cover_thirteen {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 4) :
    H.HasTransversalAtMost 13 := cover_step (k := 3) (t := 9) ryser_r4_nu3 hm

end RyserNonIntersecting

namespace Solution
export RyserNonIntersecting (ryser_r4_nu3)
end Solution
