import RyserConjecture.LowProjections
import RyserConjecture.SeedClassification
import RyserConjecture.Terminal4.Theorem
import RyserConjecture.Terminal2.Theorem
import RyserConjecture.CapTwo
import RyserConjecture.SeedReduction
import RyserConjecture.FiniteWitness
import RyserConjecture.Induction
import RyserConjecture.SmallMatching
import RyserConjecture.SixReduction
import RyserConjecture.Projection
import RyserConjecture.RankFive
import RyserConjecture.RankFour
import RyserConjecture.Equivalence
import RyserConjecture.Forcing
import RyserConjecture.Targets

namespace RyserConjecture

/-- One part, one vertex and one edge. -/
def singletonEdge : PartiteHypergraph 1 1 := ⟨fun _ _ => 0⟩

theorem singletonEdge_matching : singletonEdge.MatchingAtMost 1 := by
  intro ⟨f, hf⟩
  exact hf 0 1 (by decide) ⟨0, rfl⟩

theorem singletonEdge_no_empty_cover : ¬singletonEdge.HasTransversalAtMost 0 := by
  rintro ⟨S, hs, hit⟩
  cases S with
  | nil => simpa using hit 0
  | cons _ _ => simp at hs

theorem singletonEdge_exact :
    ¬ singletonEdge.MatchingAtMost 0 ∧ singletonEdge.HasTransversalAtMost 1 := by
  constructor
  · intro h
    exact h ⟨fun _ => 0,fun i j ne => False.elim (ne (Fin.ext (by omega)))⟩
  · exact ⟨[(0,0)],by decide,fun _ => ⟨(0,0),by simp,rfl⟩⟩

/-- The frozen global target includes rank one, where its bound is zero. -/
theorem not_target_Ryser_General : ¬Target_Ryser_General := by
  intro h
  exact singletonEdge_no_empty_cover (h 1 1 (by decide) 1 singletonEdge singletonEdge_matching)

/-- After avoiding any one vertex, projection onto any five selected parts
must contain two disjoint rows in a rank-six counterexample. -/
theorem six_forces_five_projection {H : PartiteHypergraph 6 m}
    (hn : ¬ H.HasTransversalAtMost 5) (v : Fin 6 × Nat) (parts : Fin 5 → Fin 6) :
    ∃ a b, H.edge a v.1 ≠ v.2 ∧ H.edge b v.1 ≠ v.2 ∧
      ∀ j, H.edge a (parts j) ≠ H.edge b (parts j) := by
  simpa using PartiteHypergraph.disjointProjection ryser_r5_nu1 hn [v] (by simp) parts

/-- The corresponding four-part projection after avoiding any two vertices. -/
theorem six_forces_four_projection {H : PartiteHypergraph 6 m}
    (hn : ¬ H.HasTransversalAtMost 5) (S : List (Fin 6 × Nat)) (hs : S.length ≤ 2)
    (parts : Fin 4 → Fin 6) :
    ∃ a b, (∀ v ∈ S, H.edge a v.1 ≠ v.2) ∧ (∀ v ∈ S, H.edge b v.1 ≠ v.2) ∧
      ∀ j, H.edge a (parts j) ≠ H.edge b (parts j) :=
  PartiteHypergraph.disjointProjection ryser_r4_nu1 hn S (by omega) parts

/-- The complete-graph target follows by the proved equivalence at six parts. -/
theorem Solution.gyarfas_r6 : Target_Gyarfas_r6 :=
  ryser_r6_iff_gyarfas_r6.mp Solution.ryser_r6_nu1

end RyserConjecture
