import RyserNonIntersecting.FiveReduction
import RyserNonIntersecting.FiveCap1
import RyserNonIntersecting.FiveCap2
import RyserNonIntersecting.FiveCap3

namespace RyserNonIntersecting
open Replay

private theorem fiveConditions (H : PartiteHypergraph 5 m) (hi : H.IsIntersecting)
    (hn : ¬ H.HasTransversalAtMost 4) (a b : Fin m) :
    0 < overlap (values H a) (values H b) ∧
    (overlap (values H a) (values H b) ≤ 3 ∨ values H a = values H b) := by
  have coords (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have meet : H.edge a 0 = H.edge b 0 ∨ H.edge a 1 = H.edge b 1 ∨ H.edge a 2 = H.edge b 2 ∨
      H.edge a 3 = H.edge b 3 ∨ H.edge a 4 = H.edge b 4 := by
    obtain ⟨i,h⟩ := hi a b
    rcases coords i with e | e | e | e | e <;> subst i <;> simp_all
  have near (i : Fin 5) (h : H.edge a i ≠ H.edge b i) :
      (0 ≠ i ∧ H.edge a 0 ≠ H.edge b 0) ∨ (1 ≠ i ∧ H.edge a 1 ≠ H.edge b 1) ∨
      (2 ≠ i ∧ H.edge a 2 ≠ H.edge b 2) ∨ (3 ≠ i ∧ H.edge a 3 ≠ H.edge b 3) ∨
      (4 ≠ i ∧ H.edge a 4 ≠ H.edge b 4) := by
    obtain ⟨j,hj,hh⟩ := PartiteHypergraph.secondDifference hi hn h
    rcases coords j with e | e | e | e | e <;> subst j <;> simp_all
  have fr : List.finRange 5 = [0,1,2,3,4] := by decide
  simp only [values,overlap,fr,List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left]
  by_cases e0 : H.edge a 0 = H.edge b 0 <;> by_cases e1 : H.edge a 1 = H.edge b 1 <;>
    by_cases e2 : H.edge a 2 = H.edge b 2 <;> by_cases e3 : H.edge a 3 = H.edge b 3 <;>
    by_cases e4 : H.edge a 4 = H.edge b 4 <;>
    simp_all <;>
    first | have h := near 0 e0; simp_all | have h := near 1 e1; simp_all |
      have h := near 2 e2; simp_all | have h := near 3 e3; simp_all | have h := near 4 e4; simp_all

theorem intersecting_five : ∀ m (H : PartiteHypergraph 5 m), H.IsIntersecting → H.HasTransversalAtMost 4 := by
  intro m H hi
  apply Classical.byContradiction
  intro hn
  let M : Model 5 3 [] := ⟨m,H,hi,hn,fiveConditions H hi hn,by simp⟩
  obtain ⟨M₂⟩ := reduceCap M fiveCap3
  obtain ⟨M₁⟩ := reduceCap M₂ fiveCap2
  obtain ⟨M₀⟩ := reduceCap M₁ fiveCap1
  exact zeroCap M₀

end RyserNonIntersecting
