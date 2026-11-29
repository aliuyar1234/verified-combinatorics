import RyserConjecture.Orbit.Classification
import RyserConjecture.Terminal4.Group0
import RyserConjecture.Terminal4.Group512
import RyserConjecture.Terminal4.Group1024
import RyserConjecture.Terminal4.Group1536
import RyserConjecture.Terminal4.Group2048
import RyserConjecture.Terminal4.Group2560
import RyserConjecture.Terminal4.Group3072
import RyserConjecture.Terminal4.Group3584
import RyserConjecture.Terminal4.Group4096
import RyserConjecture.Terminal4.Group4608
import RyserConjecture.Terminal4.Group5120
import RyserConjecture.Terminal4.Group5632

namespace RyserConjecture

open Replay

private theorem checkedAll (i : Nat) (hi : i < 5919) : terminalCheck4 i = true := by
  by_cases h0 : i < 512
  · exact term4Group0 i (by omega) h0
  by_cases h512 : i < 1024
  · exact term4Group512 i (by omega) h512
  by_cases h1024 : i < 1536
  · exact term4Group1024 i (by omega) h1024
  by_cases h1536 : i < 2048
  · exact term4Group1536 i (by omega) h1536
  by_cases h2048 : i < 2560
  · exact term4Group2048 i (by omega) h2048
  by_cases h2560 : i < 3072
  · exact term4Group2560 i (by omega) h2560
  by_cases h3072 : i < 3584
  · exact term4Group3072 i (by omega) h3072
  by_cases h3584 : i < 4096
  · exact term4Group3584 i (by omega) h3584
  by_cases h4096 : i < 4608
  · exact term4Group4096 i (by omega) h4096
  by_cases h4608 : i < 5120
  · exact term4Group4608 i (by omega) h4608
  by_cases h5120 : i < 5632
  · exact term4Group5120 i (by omega) h5120
  exact term4Group5632 i (by omega) hi

private theorem closeModel (M : Model 6 4 []) : False := by
  obtain ⟨i,hi,⟨S⟩⟩ := projectedSeedClassification M
  have h : finishedBoard (orbitBoard6 i) = (unrestrictedRoot i).board := beq_iff_eq.mp (checkedAll i hi)
  exact (unrestrictedRoot i).closed (h ▸ S)

theorem Solution.ryser_r6_nu1 : Target_Ryser_r6_nu1 := by
  intro m H hi
  apply Classical.byContradiction
  intro hn
  exact closeModel ⟨m,H,hi,hn,sixConditions H hi hn,by simp⟩

end RyserConjecture
