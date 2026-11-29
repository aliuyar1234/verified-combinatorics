import RyserConjecture.Orbit.Layer0Group0
import RyserConjecture.Orbit.Layer1Group0
import RyserConjecture.Orbit.Layer2Group0
import RyserConjecture.Orbit.Layer3Group0
import RyserConjecture.Orbit.Layer4Group0
import RyserConjecture.Orbit.Layer4Group64
import RyserConjecture.Orbit.Layer5Group0
import RyserConjecture.Orbit.Layer5Group32
import RyserConjecture.Orbit.Layer5Group64
import RyserConjecture.Orbit.Layer5Group96
import RyserConjecture.Orbit.Layer5Group128
import RyserConjecture.Orbit.Layer5Group160
import RyserConjecture.Orbit.Layer5Group192
import RyserConjecture.Orbit.Layer5Group224
import RyserConjecture.Orbit.Layer5Group256
import RyserConjecture.Orbit.Layer5Group288
import RyserConjecture.Orbit.Layer5Group320
import RyserConjecture.Orbit.Layer5Group352
import RyserConjecture.Orbit.Layer5Group384
import RyserConjecture.Orbit.Layer5Group416
import RyserConjecture.Orbit.Layer5Group448
import RyserConjecture.Orbit.Layer5Group480
import RyserConjecture.Orbit.Layer5Group512
import RyserConjecture.Orbit.Layer5Group544
import RyserConjecture.Orbit.Layer5Group576
import RyserConjecture.Orbit.Layer5Group608
import RyserConjecture.Orbit.Layer5Group640
import RyserConjecture.Orbit.Layer5Group672

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem layer0_checked (j : Nat) (hj : j < 1) : orbitStep (orbitBoard0 j) orbitBoard1 1 (orbitMove0 j) = true := by
  exact checkedLayer0Group0 j (by omega) hj

private theorem step0 (j : Nat) (hj : j < 1) (S : PartialSeed k (orbitBoard0 j)) : ∃ i < 1, Nonempty (PartialSeed k (orbitBoard1 i)) :=
  orbitStep_sound S (layer0_checked j hj)

theorem layer1_checked (j : Nat) (hj : j < 1) : orbitStep (orbitBoard1 j) orbitBoard2 4 (orbitMove1 j) = true := by
  exact checkedLayer1Group0 j (by omega) hj

private theorem step1 (j : Nat) (hj : j < 1) (S : PartialSeed k (orbitBoard1 j)) : ∃ i < 4, Nonempty (PartialSeed k (orbitBoard2 i)) :=
  orbitStep_sound S (layer1_checked j hj)

theorem layer2_checked (j : Nat) (hj : j < 4) : orbitStep (orbitBoard2 j) orbitBoard3 16 (orbitMove2 j) = true := by
  exact checkedLayer2Group0 j (by omega) hj

private theorem step2 (j : Nat) (hj : j < 4) (S : PartialSeed k (orbitBoard2 j)) : ∃ i < 16, Nonempty (PartialSeed k (orbitBoard3 i)) :=
  orbitStep_sound S (layer2_checked j hj)

theorem layer3_checked (j : Nat) (hj : j < 16) : orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j) = true := by
  exact checkedLayer3Group0 j (by omega) hj

private theorem step3 (j : Nat) (hj : j < 16) (S : PartialSeed k (orbitBoard3 j)) : ∃ i < 106, Nonempty (PartialSeed k (orbitBoard4 i)) :=
  orbitStep_sound S (layer3_checked j hj)

theorem layer4_checked (j : Nat) (hj : j < 106) : orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j) = true := by
  by_cases h0 : j < 64
  · exact checkedLayer4Group0 j (by omega) h0
  exact checkedLayer4Group64 j (by omega) hj

private theorem step4 (j : Nat) (hj : j < 106) (S : PartialSeed k (orbitBoard4 j)) : ∃ i < 697, Nonempty (PartialSeed k (orbitBoard5 i)) :=
  orbitStep_sound S (layer4_checked j hj)

theorem layer5_checked (j : Nat) (hj : j < 697) : orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j) = true := by
  by_cases h0 : j < 32
  · exact checkedLayer5Group0 j (by omega) h0
  by_cases h32 : j < 64
  · exact checkedLayer5Group32 j (by omega) h32
  by_cases h64 : j < 96
  · exact checkedLayer5Group64 j (by omega) h64
  by_cases h96 : j < 128
  · exact checkedLayer5Group96 j (by omega) h96
  by_cases h128 : j < 160
  · exact checkedLayer5Group128 j (by omega) h128
  by_cases h160 : j < 192
  · exact checkedLayer5Group160 j (by omega) h160
  by_cases h192 : j < 224
  · exact checkedLayer5Group192 j (by omega) h192
  by_cases h224 : j < 256
  · exact checkedLayer5Group224 j (by omega) h224
  by_cases h256 : j < 288
  · exact checkedLayer5Group256 j (by omega) h256
  by_cases h288 : j < 320
  · exact checkedLayer5Group288 j (by omega) h288
  by_cases h320 : j < 352
  · exact checkedLayer5Group320 j (by omega) h320
  by_cases h352 : j < 384
  · exact checkedLayer5Group352 j (by omega) h352
  by_cases h384 : j < 416
  · exact checkedLayer5Group384 j (by omega) h384
  by_cases h416 : j < 448
  · exact checkedLayer5Group416 j (by omega) h416
  by_cases h448 : j < 480
  · exact checkedLayer5Group448 j (by omega) h448
  by_cases h480 : j < 512
  · exact checkedLayer5Group480 j (by omega) h480
  by_cases h512 : j < 544
  · exact checkedLayer5Group512 j (by omega) h512
  by_cases h544 : j < 576
  · exact checkedLayer5Group544 j (by omega) h544
  by_cases h576 : j < 608
  · exact checkedLayer5Group576 j (by omega) h576
  by_cases h608 : j < 640
  · exact checkedLayer5Group608 j (by omega) h608
  by_cases h640 : j < 672
  · exact checkedLayer5Group640 j (by omega) h640
  exact checkedLayer5Group672 j (by omega) hj

private theorem step5 (j : Nat) (hj : j < 697) (S : PartialSeed k (orbitBoard5 j)) : ∃ i < 5919, Nonempty (PartialSeed k (orbitBoard6 i)) :=
  orbitStep_sound S (layer5_checked j hj)

theorem projectedSeedClassification (M : Model 6 k []) :
    ∃ i < 5919, Nonempty (Model 6 k (finishedBoard (orbitBoard6 i))) := by
  obtain ⟨s0⟩ := partialSeed_empty M
  obtain ⟨j1,h1,⟨s1⟩⟩ := step0 0 (by decide) s0
  obtain ⟨j2,h2,⟨s2⟩⟩ := step1 j1 h1 s1
  obtain ⟨j3,h3,⟨s3⟩⟩ := step2 j2 h2 s2
  obtain ⟨j4,h4,⟨s4⟩⟩ := step3 j3 h3 s3
  obtain ⟨j5,h5,⟨s5⟩⟩ := step4 j4 h4 s4
  obtain ⟨j6,h6,⟨s6⟩⟩ := step5 j5 h5 s5
  exact ⟨_,h6,partialSeed_complete s6 (by simp [orbitBoard6,unpackSeed])⟩

end RyserConjecture.Replay
