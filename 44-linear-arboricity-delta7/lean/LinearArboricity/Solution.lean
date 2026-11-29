import LinearArboricity.Four
import LinearArboricity.Exchange
import LinearArboricity.HighGirth
import LinearArboricity.Core
import LinearArboricity.Five

namespace LinearArboricity.Solution

/-- Empty simple graph on `Fin n`. -/
def emptyGraph (n : Nat) : SimpleGraph n where
  adj _ _ := False
  symm _ _ h := h
  loopless _ h := h

/-- The empty graph is a linear forest. -/
theorem emptyGraph_isLinearForest (n : Nat) : IsLinearForest (emptyGraph n) := by
  refine ⟨?_, ?_⟩
  · intro v
    exact ⟨[], by simp, fun _ h => False.elim h⟩
  · rintro ⟨k, hk, v, _, hadj⟩
    exact hadj ⟨0, by omega⟩

/-- Calibration: every graph with `Δ ≤ 1` has `la(G) ≤ 1`. -/
theorem lac_delta1 (n : Nat) (G : SimpleGraph n) (hΔ : DegreeAtMost G 1) :
    LinearArboricityAtMost G 1 := by
  refine ⟨fun _ => G, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨?_, ?_⟩
    · intro v
      rcases hΔ v with ⟨S, hlen, hmem⟩
      exact ⟨S, by omega, hmem⟩
    · rintro ⟨k, hk, v, hinj, hadj⟩
      rcases hΔ (v ⟨0, by omega⟩) with ⟨S, hlen, hmem⟩
      have h1 : v ⟨1, by omega⟩ ∈ S := by
        have h := hadj ⟨0, by omega⟩
        have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(0 + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (show (0 : Nat) < k by omega))⟩ : Fin k) = ⟨1, by omega⟩ :=
          Fin.ext hmod
        rw [hfin] at h
        exact hmem _ h
      have h2 : v ⟨k - 1, by omega⟩ ∈ S := by
        have h := hadj ⟨k - 1, by omega⟩
        have hmod : (k - 1 + 1) % k = 0 := by
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1]
          exact Nat.mod_self k
        have hfin : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (show k - 1 < k by omega))⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [hfin] at h
        exact hmem _ (G.symm _ _ h)
      have hne : v ⟨1, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := by
        apply hinj
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      cases S with
      | nil => cases h1
      | cons x rest =>
        cases rest with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          exact hne (h1.trans h2.symm)
        | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
  · intro _ _ _ h; exact h
  · intro c₁ c₂ _ _ _ _; exact Fin.ext (by omega)
  · intro u v h; exact ⟨⟨0, by omega⟩, h⟩

end LinearArboricity.Solution
