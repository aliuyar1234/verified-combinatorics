import ListEdgeKn.Targets
import ListEdgeKn.Canonical
import ListEdgeKn.Six
import ListEdgeKn.Symmetry
import ListEdgeKn.Sieve

namespace ListEdgeKn.Solution

/-- Trivial base case: `K_2` is 1-edge-choosable. -/
theorem lec_k2 : KnEdgeChoosable 2 1 := by
  intro A
  let v0 : Fin 2 := ⟨0, by decide⟩
  let v1 : Fin 2 := ⟨1, by decide⟩
  have h01 : v0 ≠ v1 := by decide
  have hlen : 1 ≤ (A.list v0 v1).length := A.card_ge v0 v1 h01
  match hL : A.list v0 v1 with
  | [] =>
    rw [hL] at hlen
    simp at hlen
  | c :: _ =>
    refine ⟨fun _ _ => c, fun _ _ => rfl, ?_, ?_⟩
    · intro u v hne
      match u, v with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
      | ⟨0, _⟩, ⟨1, _⟩ => change c ∈ A.list v0 v1; rw [hL]; exact List.mem_cons_self
      | ⟨1, _⟩, ⟨0, _⟩ => change c ∈ A.list v1 v0; rw [A.symm, hL]; exact List.mem_cons_self
    · intro u v w huv huw hvw
      have hu := u.isLt; have hv := v.isLt; have hw := w.isLt
      have h1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have h2 : u.val ≠ w.val := fun h => huw (Fin.ext h)
      have h3 : v.val ≠ w.val := fun h => hvw (Fin.ext h)
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem lineCoefficient_four : lineCoefficient 4 = 6 := by decide

theorem lec_k4 : Target_LEC_K4 :=
  alon_tarsi_kn 4 (by decide) (by rw [lineCoefficient_four]; decide)

end ListEdgeKn.Solution
