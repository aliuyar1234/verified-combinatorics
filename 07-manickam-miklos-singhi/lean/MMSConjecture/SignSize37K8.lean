import MMSConjecture.PoolFinish
import MMSConjecture.SignMix37P5Lift
import MMSConjecture.SignMix37P6Lift
import MMSConjecture.SignMix37P7Lift
import MMSConjecture.SignBlock37P8Lift
import MMSConjecture.SignBlock37P9Lift
import MMSConjecture.SignBlock37P10Lift
import MMSConjecture.SignBlock37P11Lift
import MMSConjecture.SignBlock37P12Lift
import MMSConjecture.SignBlock37P13Lift
import MMSConjecture.SignBlock37P14Lift
import MMSConjecture.SignBlock37P15Lift
import MMSConjecture.SignBlock37P16Lift
import MMSConjecture.SignBlock37P17Lift
import MMSConjecture.SignBlock37P18Lift
import MMSConjecture.SignBlock37P19Lift
import MMSConjecture.SignBlock37P20Lift
import MMSConjecture.SignBlock37P21Lift
import MMSConjecture.SignBlock37P22Lift
import MMSConjecture.SignBlock37P23Lift
import MMSConjecture.SignBlock37P24Lift
import MMSConjecture.SignBlock37P25Lift
import MMSConjecture.SignBlock37P26Lift
import MMSConjecture.SignMix37P27Lift
import MMSConjecture.SignMix37P28Lift
import MMSConjecture.SignMix37P29Lift
import MMSConjecture.SignMix37P30Lift
import MMSConjecture.SignMix37P31Lift

namespace MMSConjecture
open PoolSignGeometry
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem size_37_8_signed : MMSHolds 37 8 := by
  apply from_support_cases (by decide)
  intro p hs hb hp
  have hmax : p≤31 := by
    by_cases h : p≤31
    · exact h
    · have hm := binom_mono (show 32≤p by omega) 8
      have hg : binom (37-1) 7≤binom 32 8 := by decide +kernel
      omega
  have cases : p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 ∨ p=29 ∨ p=30 ∨ p=31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SignMixN37P5.checked
  · exact SignMixN37P6.checked
  · exact SignMixN37P7.checked
  · exact SignBlockN37P8.checked
  · exact SignBlockN37P9.checked
  · exact SignBlockN37P10.checked
  · exact SignBlockN37P11.checked
  · exact SignBlockN37P12.checked
  · exact SignBlockN37P13.checked
  · exact SignBlockN37P14.checked
  · exact SignBlockN37P15.checked
  · exact SignBlockN37P16.checked
  · exact SignBlockN37P17.checked
  · exact SignBlockN37P18.checked
  · exact SignBlockN37P19.checked
  · exact SignBlockN37P20.checked
  · exact SignBlockN37P21.checked
  · exact SignBlockN37P22.checked
  · exact SignBlockN37P23.checked
  · exact SignBlockN37P24.checked
  · exact SignBlockN37P25.checked
  · exact SignBlockN37P26.checked
  · exact SignMixN37P27.checked
  · exact SignMixN37P28.checked
  · exact SignMixN37P29.checked
  · exact SignMixN37P30.checked
  · exact SignMixN37P31.checked

#print axioms size_37_8_signed
end MMSConjecture
