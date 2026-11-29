import RyserConjecture.CatalogPrefix
import RyserConjecture.Orbit.Classification

namespace RyserConjecture.Replay

/-- Every admissible six-row pattern, whether or not it has any no-cover
extension, is equivalent to a representative in the finite catalog. -/
theorem allSeedCoverage (s : SixSeed) (hs : s.admissible) :
    ∃ i < 5919, Nonempty (OrbitInvariant.Action s.board (orbitBoard6 i)) := by
  have start : CatalogPrefix s (orbitBoard0 0) :=
    ⟨id,id,fun _ _ h => h,by simp,by decide,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨j1,h1,⟨s1⟩⟩ := catalogStep_sound hs start (layer0_checked 0 (by decide))
  obtain ⟨j2,h2,⟨s2⟩⟩ := catalogStep_sound hs s1 (layer1_checked j1 h1)
  obtain ⟨j3,h3,⟨s3⟩⟩ := catalogStep_sound hs s2 (layer2_checked j2 h2)
  obtain ⟨j4,h4,⟨s4⟩⟩ := catalogStep_sound hs s3 (layer3_checked j3 h3)
  obtain ⟨j5,h5,⟨s5⟩⟩ := catalogStep_sound hs s4 (layer4_checked j4 h4)
  obtain ⟨j6,h6,⟨s6⟩⟩ := catalogStep_sound hs s5 (layer5_checked j5 h5)
  exact ⟨_,h6,catalogAction s6 (by simp [orbitBoard6,unpackSeed])⟩

end RyserConjecture.Replay
