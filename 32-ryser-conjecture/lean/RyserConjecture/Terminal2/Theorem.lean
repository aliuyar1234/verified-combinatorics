import RyserConjecture.Orbit.Classification
import RyserConjecture.Terminal2.Group0
import RyserConjecture.Terminal2.Group512
import RyserConjecture.Terminal2.Group1024
import RyserConjecture.Terminal2.Group1536
import RyserConjecture.Terminal2.Group2048
import RyserConjecture.Terminal2.Group2560
import RyserConjecture.Terminal2.Group3072
import RyserConjecture.Terminal2.Group3584
import RyserConjecture.Terminal2.Group4096
import RyserConjecture.Terminal2.Group4608
import RyserConjecture.Terminal2.Group5120
import RyserConjecture.Terminal2.Group5632

namespace RyserConjecture

open Replay

private theorem checkedAll (i : Nat) (hi : i < 5919) : terminalCheck2 i = true := by
  by_cases h0 : i < 512
  · exact term2Group0 i (by omega) h0
  by_cases h512 : i < 1024
  · exact term2Group512 i (by omega) h512
  by_cases h1024 : i < 1536
  · exact term2Group1024 i (by omega) h1024
  by_cases h1536 : i < 2048
  · exact term2Group1536 i (by omega) h1536
  by_cases h2048 : i < 2560
  · exact term2Group2048 i (by omega) h2048
  by_cases h2560 : i < 3072
  · exact term2Group2560 i (by omega) h2560
  by_cases h3072 : i < 3584
  · exact term2Group3072 i (by omega) h3072
  by_cases h3584 : i < 4096
  · exact term2Group3584 i (by omega) h3584
  by_cases h4096 : i < 4608
  · exact term2Group4096 i (by omega) h4096
  by_cases h4608 : i < 5120
  · exact term2Group4608 i (by omega) h4608
  by_cases h5120 : i < 5632
  · exact term2Group5120 i (by omega) h5120
  exact term2Group5632 i (by omega) hi

private theorem closeModel (M : Model 6 2 []) : False := by
  obtain ⟨i,hi,⟨S⟩⟩ := projectedSeedClassification M
  exact rootTest_sound _ (cap2Root (terminalSlot2 i)) (checkedAll i hi) S

theorem six_overlap_two_cover (H : PartiteHypergraph 6 m) (hi : H.IsIntersecting)
    (cap : ∀ a b, H.edge a ≠ H.edge b → overlap (values H a) (values H b) ≤ 2) :
    H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro hn
  apply closeModel
  refine ⟨m,H,hi,hn,?_,by simp⟩
  intro a b
  refine ⟨(sixConditions H hi hn a b).1,?_⟩
  by_cases h : H.edge a = H.edge b
  · exact Or.inr (congrArg (fun f => (List.finRange 6).map f) h)
  · exact Or.inl (cap a b h)

end RyserConjecture
