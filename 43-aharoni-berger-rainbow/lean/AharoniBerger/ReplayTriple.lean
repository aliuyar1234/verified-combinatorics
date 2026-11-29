import AharoniBerger.FiveSAT

namespace AharoniBerger.FiveModel

/- A blocked family with the same four left endpoints in its three short
rows has an edge in all three short matchings. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 160000 in
theorem shared_on_board (u v : Inc) (hu : Valid u) (hv : Valid v) (ha : Aligned u)
    (hb : Blocked u v) (h₁ : ∀ i, u.ab i i = true) (h₂ : ∀ i, u.ac i i = true) :
    ∃ i, v.ab i i = true ∧ v.ac i i = true := by
  classical
  apply Classical.byContradiction
  intro h
  have hs (i : Fin 4) (h₃ : v.ab i i = true) (h₄ : v.ac i i = true) : False :=
    h ⟨i,h₃,h₄⟩
  triple_sat u v hu hv hs ha hb h₁ h₂

end AharoniBerger.FiveModel
