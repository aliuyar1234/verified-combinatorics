import RyserConjecture.FurtherSeeds
import RyserConjecture.LinearReplay
import RyserConjecture.SixSeeds

namespace RyserConjecture
open Replay

theorem sixConditions (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (hn : ¬ H.HasTransversalAtMost 5) (a b : Fin m) :
    0 < overlap (values H a) (values H b) ∧
    (overlap (values H a) (values H b) ≤ 4 ∨ values H a = values H b) := by
  have coords (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have meet : H.edge a 0 = H.edge b 0 ∨ H.edge a 1 = H.edge b 1 ∨ H.edge a 2 = H.edge b 2 ∨ H.edge a 3 = H.edge b 3 ∨ H.edge a 4 = H.edge b 4 ∨ H.edge a 5 = H.edge b 5 := by
    obtain ⟨i,h⟩ := hi a b
    rcases coords i with e | e | e | e | e | e <;> subst i <;> simp_all
  have near (i : Fin 6) (h : H.edge a i ≠ H.edge b i) : (0 ≠ i ∧ H.edge a 0 ≠ H.edge b 0) ∨ (1 ≠ i ∧ H.edge a 1 ≠ H.edge b 1) ∨ (2 ≠ i ∧ H.edge a 2 ≠ H.edge b 2) ∨ (3 ≠ i ∧ H.edge a 3 ≠ H.edge b 3) ∨ (4 ≠ i ∧ H.edge a 4 ≠ H.edge b 4) ∨ (5 ≠ i ∧ H.edge a 5 ≠ H.edge b 5) := by
    obtain ⟨j,hj,hh⟩ := PartiteHypergraph.secondDifference hi hn h
    rcases coords j with e | e | e | e | e | e <;> subst j <;> simp_all
  have fr : List.finRange 6 = [0,1,2,3,4,5] := by decide
  simp only [values,overlap,fr,List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left]
  by_cases e0 : H.edge a 0 = H.edge b 0 <;>
    by_cases e1 : H.edge a 1 = H.edge b 1 <;>
    by_cases e2 : H.edge a 2 = H.edge b 2 <;>
    by_cases e3 : H.edge a 3 = H.edge b 3 <;>
    by_cases e4 : H.edge a 4 = H.edge b 4 <;>
    by_cases e5 : H.edge a 5 = H.edge b 5 <;> simp_all
  all_goals first
    | have h := near 0 e0; simp_all
    | have h := near 1 e1; simp_all
    | have h := near 2 e2; simp_all
    | have h := near 3 e3; simp_all
    | have h := near 4 e4; simp_all
    | have h := near 5 e5; simp_all

/-- Each enumerated six-row configuration forces a five-vertex cover in any
intersecting six-partite hypergraph that contains it, regardless of its other rows. -/
theorem six_cover_of_seed (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (A : Board) (hA : A ∈ eliminatedCap4)
    (present : ∀ a ∈ A, ∃ e, values H e = a) : H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro hn
  exact eliminatedCap4_sound A hA ⟨m,H,hi,hn,sixConditions H hi hn,present⟩

/-- Later searches eliminate these additional seeds without a linearity hypothesis. -/
theorem six_cover_of_further_seed (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (A : Board) (hA : A ∈ furtherCap4)
    (present : ∀ a ∈ A, ∃ e, values H e = a) : H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro hn
  exact furtherCap4_sound A hA ⟨m,H,hi,hn,sixConditions H hi hn,present⟩

/-- The rank-six linear case, allowing duplicate indices for the same edge row. -/
theorem six_linear_cover (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (linear : ∀ a b, H.edge a ≠ H.edge b → overlap (values H a) (values H b) ≤ 1) :
    H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro hn
  apply linearModel_of_rainbow rainbowClosed
  refine ⟨m,H,hi,hn,?_,by simp⟩
  intro a b
  refine ⟨(sixConditions H hi hn a b).1,?_⟩
  by_cases same : H.edge a = H.edge b
  · exact Or.inr (congrArg (fun f => (List.finRange 6).map f) same)
  · exact Or.inl (linear a b same)

/-- An unrestricted counterexample must have two different rows sharing
between two and four vertices. -/
theorem six_nonlinear_obstruction (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (hn : ¬ H.HasTransversalAtMost 5) :
    ∃ a b, H.edge a ≠ H.edge b ∧ 2 ≤ overlap (values H a) (values H b) ∧
      overlap (values H a) (values H b) ≤ 4 := by
  apply Classical.byContradiction
  intro no
  apply hn (six_linear_cover H hi ?_)
  intro a b ne
  have separate : values H a ≠ values H b := by
    intro e
    apply ne
    funext i
    have := congrArg (fun row => atPart row i) e
    simpa [atPart,values,i.isLt] using this
  have cap := (sixConditions H hi hn a b).2.resolve_right separate
  have h : ¬ 2 ≤ overlap (values H a) (values H b) := fun lower => no ⟨a,b,ne,lower,cap⟩
  omega

end RyserConjecture
