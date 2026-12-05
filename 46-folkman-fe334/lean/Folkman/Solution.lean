import Folkman.RoundTwoConstruction
import Folkman.RoundTwoCounts
import Folkman.PackedGram
import Folkman.RoundTwoInstance
import Folkman.Basis
import Folkman.PhaseBounds
import Folkman.Record.Certified

namespace Folkman.Solution

/-- Trivial sanity check: no 5-vertex `K₄`-free graph arrows triangles (in fact `R(3,3) = 6`,
so even `K₅` itself has a triangle-free 2-edge-coloring via the 5-cycle). -/
theorem folkman_lower_5 : FolkmanLower 5 := by
  intro G _ hArr
  let col : Fin 5 → Fin 5 → Bool := fun u v =>
    let d := (u.val + 5 - v.val) % 5
    decide (d = 1 ∨ d = 4)
  have hsym : ∀ u v : Fin 5, col u v = col v u := by
    intro u v
    dsimp [col]
    have hu := u.isLt; have hv := v.isLt
    by_cases h1 : (u.val + 5 - v.val) % 5 = 1 ∨ (u.val + 5 - v.val) % 5 = 4
    · have h2 : (v.val + 5 - u.val) % 5 = 1 ∨ (v.val + 5 - u.val) % 5 = 4 := by omega
      simp [h1, h2]
    · have h2 : ¬ ((v.val + 5 - u.val) % 5 = 1 ∨ (v.val + 5 - u.val) % 5 = 4) := by omega
      simp [h1, h2]
  obtain ⟨a, b, c, k, hab, hbc, hac, h1, h2, h3⟩ := hArr col hsym
  have hne1 : a ≠ b := fun h => G.loopless a (h ▸ hab)
  have hne2 : b ≠ c := fun h => G.loopless b (h ▸ hbc)
  have hne3 : a ≠ c := fun h => G.loopless a (h ▸ hac)
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hnab : a.val ≠ b.val := fun h => hne1 (Fin.ext h)
  have hnbc : b.val ≠ c.val := fun h => hne2 (Fin.ext h)
  have hnac : a.val ≠ c.val := fun h => hne3 (Fin.ext h)
  dsimp [col] at h1 h2 h3
  cases k <;> simp_all <;> omega

/-- The 652-vertex witness arrows triangles in every symmetric edge coloring. -/
theorem fe334_record : FolkmanUpper 652 := RoundTwo.Record.certified_upper

theorem fe334_record_of_matrixBound (h : RoundTwo.MatrixBound) : FolkmanUpper RoundTwo.order :=
  RoundTwo.upper_of_integerCertificate (RoundTwo.integerCertificate_of_matrixBound h)

theorem fe334_milestones_of_matrixBound (h : RoundTwo.MatrixBound) :
    Target_Fe334_Beat786 ∧ Target_Fe334_Beat785 ∧ Target_Fe334_Le700 :=
  RoundTwo.milestones_of_integerCertificate (RoundTwo.integerCertificate_of_matrixBound h)

end Folkman.Solution
