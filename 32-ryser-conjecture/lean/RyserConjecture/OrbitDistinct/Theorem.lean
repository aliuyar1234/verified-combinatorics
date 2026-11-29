import RyserConjecture.OrbitDistinct.Group0
import RyserConjecture.OrbitDistinct.Group256
import RyserConjecture.OrbitDistinct.Group512
import RyserConjecture.OrbitDistinct.Group768
import RyserConjecture.OrbitDistinct.Group1024
import RyserConjecture.OrbitDistinct.Group1280
import RyserConjecture.OrbitDistinct.Group1536
import RyserConjecture.OrbitDistinct.Group1792
import RyserConjecture.OrbitDistinct.Group2048
import RyserConjecture.OrbitDistinct.Group2304
import RyserConjecture.OrbitDistinct.Group2560
import RyserConjecture.OrbitDistinct.Group2816
import RyserConjecture.OrbitDistinct.Group3072
import RyserConjecture.OrbitDistinct.Group3328
import RyserConjecture.OrbitDistinct.Group3584
import RyserConjecture.OrbitDistinct.Group3840
import RyserConjecture.OrbitDistinct.Group4096
import RyserConjecture.OrbitDistinct.Group4352
import RyserConjecture.OrbitDistinct.Group4608
import RyserConjecture.OrbitDistinct.Group4864
import RyserConjecture.OrbitDistinct.Group5120
import RyserConjecture.OrbitDistinct.Group5376
import RyserConjecture.OrbitDistinct.Group5632
import RyserConjecture.OrbitDistinct.Group5888

namespace RyserConjecture.Replay.OrbitInvariant

theorem representative_id (i : Nat) (h : i < 5919) : identify (orbitBoard6 i) = i := by
  by_cases h0 : i < 256
  · exact ids0 i (by omega) h0
  by_cases h256 : i < 512
  · exact ids256 i (by omega) h256
  by_cases h512 : i < 768
  · exact ids512 i (by omega) h512
  by_cases h768 : i < 1024
  · exact ids768 i (by omega) h768
  by_cases h1024 : i < 1280
  · exact ids1024 i (by omega) h1024
  by_cases h1280 : i < 1536
  · exact ids1280 i (by omega) h1280
  by_cases h1536 : i < 1792
  · exact ids1536 i (by omega) h1536
  by_cases h1792 : i < 2048
  · exact ids1792 i (by omega) h1792
  by_cases h2048 : i < 2304
  · exact ids2048 i (by omega) h2048
  by_cases h2304 : i < 2560
  · exact ids2304 i (by omega) h2304
  by_cases h2560 : i < 2816
  · exact ids2560 i (by omega) h2560
  by_cases h2816 : i < 3072
  · exact ids2816 i (by omega) h2816
  by_cases h3072 : i < 3328
  · exact ids3072 i (by omega) h3072
  by_cases h3328 : i < 3584
  · exact ids3328 i (by omega) h3328
  by_cases h3584 : i < 3840
  · exact ids3584 i (by omega) h3584
  by_cases h3840 : i < 4096
  · exact ids3840 i (by omega) h3840
  by_cases h4096 : i < 4352
  · exact ids4096 i (by omega) h4096
  by_cases h4352 : i < 4608
  · exact ids4352 i (by omega) h4352
  by_cases h4608 : i < 4864
  · exact ids4608 i (by omega) h4608
  by_cases h4864 : i < 5120
  · exact ids4864 i (by omega) h4864
  by_cases h5120 : i < 5376
  · exact ids5120 i (by omega) h5120
  by_cases h5376 : i < 5632
  · exact ids5376 i (by omega) h5376
  by_cases h5632 : i < 5888
  · exact ids5632 i (by omega) h5632
  exact ids5888 i (by omega) h

theorem representatives_distinct {i j : Nat} (hi : i < 5919) (hj : j < 5919)
    (T : Action (orbitBoard6 i) (orbitBoard6 j)) : i = j :=
  (representative_id i hi).symm.trans ((identify_eq T).trans (representative_id j hj))

end RyserConjecture.Replay.OrbitInvariant
