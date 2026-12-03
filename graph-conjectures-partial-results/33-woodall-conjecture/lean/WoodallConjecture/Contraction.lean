import WoodallConjecture.Targets
import Std

namespace WoodallConjecture

private def merge {n} (u v x : Fin n) := if x = v then u else x

/-- Identify v with u and leave the now-unused vertex label in place. -/
def FinMultiDigraph.contractPair {n m} (D : FinMultiDigraph n m) (u v : Fin n) :
    FinMultiDigraph n m := ⟨merge u v ∘ D.src, merge u v ∘ D.dst⟩

theorem minDicut_contractPair {n m k} (D : FinMultiDigraph n m) (u v)
    (h : D.MinDicutAtLeast k) : (D.contractPair u v).MinDicutAtLeast k :=
  fun S => h (S ∘ merge u v)

/-- If there are k parallel arcs from u to v, contraction preserves the existence
of k disjoint dijoins in both directions, even when other parallel arcs exist. -/
theorem packing_contract_parallel {n m k} (D : FinMultiDigraph n m) (u v)
    (e : Fin k → Fin m) (distinct : ∀ i j, e i = e j → i = j)
    (tails : ∀ i, D.src (e i) = u) (heads : ∀ i, D.dst (e i) = v) :
    (D.contractPair u v).HasDisjointDijoins k ↔ D.HasDisjointDijoins k := by
  classical
  constructor
  · rintro ⟨J, hit, disj⟩
    let reserved (a : Fin m) := ∃ i, e i = a
    let C (i : Fin k) (a : Fin m) := if reserved a then a == e i else J i a
    refine ⟨C, ?_, ?_⟩
    · intro i S cut
      by_cases same : S u = S v
      · have stable (x) : S (merge u v x) = S x := by
          by_cases eq : x = v <;> simp [merge, eq, same]
        have contracted : (D.contractPair u v).IsDicutSet S := by
          simpa [FinMultiDigraph.IsDicutSet, FinMultiDigraph.contractPair, stable] using cut
        obtain ⟨a, mem, hs, ht⟩ := hit i S contracted
        simp [FinMultiDigraph.contractPair, stable] at hs ht
        have free : ¬reserved a := by
          rintro ⟨j, rfl⟩
          rw [tails] at hs
          rw [heads] at ht
          simp_all
        exact ⟨a, by simpa [C, free] using mem, hs, ht⟩
      · have enter := cut.2 (e i)
        rw [tails, heads] at enter
        have r : reserved (e i) := ⟨i, rfl⟩
        refine ⟨e i, by simp [C, r], ?_⟩
        rw [tails, heads]
        cases hu : S u <;> cases hv : S v <;> simp_all
    · intro i j a ij
      by_cases r : reserved a
      · simp [C, r]
        grind
      · simpa [C, r] using disj i j a ij
  · rintro ⟨J, hit, disj⟩
    exact ⟨J, fun i S => hit i (S ∘ merge u v), disj⟩

end WoodallConjecture
