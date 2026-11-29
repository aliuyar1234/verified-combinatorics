import MMSConjecture.PoolFinish
import MMSConjecture.SignMix35P5Lift
import MMSConjecture.SignMix35P6Lift
import MMSConjecture.SignMix35P7Lift
import MMSConjecture.SignMix35P8Lift
import MMSConjecture.SignBlock35P9Lift
import MMSConjecture.SignBlock35P10Lift
import MMSConjecture.SignBlock35P11Lift
import MMSConjecture.SignMix35P12Lift
import MMSConjecture.SignBlock35P13Lift
import MMSConjecture.SignBlock35P14Lift
import MMSConjecture.SignBlock35P15Lift
import MMSConjecture.SignBlock35P16Lift
import MMSConjecture.SignBlock35P17Lift
import MMSConjecture.SignBlock35P18Lift
import MMSConjecture.SignBlock35P19Lift
import MMSConjecture.SignBlock35P20Lift
import MMSConjecture.SignBlock35P21Lift
import MMSConjecture.SignBlock35P22Lift
import MMSConjecture.SignBlock35P23Lift
import MMSConjecture.SignMix35P24Lift
import MMSConjecture.SignBlock35P25Lift
import MMSConjecture.SignBlock35P26Lift
import MMSConjecture.SignMix35P27Lift
import MMSConjecture.SignMix35P28Lift
import MMSConjecture.SignMix35P29Lift

namespace MMSConjecture
open PoolSignGeometry
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem size_35_8_signed : MMSHolds 35 8 := by
  apply from_support_cases (by decide)
  intro p hs hb hp
  have hmax : p≤29 := by
    by_cases h : p≤29
    · exact h
    · have hm := binom_mono (show 30≤p by omega) 8
      have hg : binom (35-1) 7≤binom 30 8 := by decide +kernel
      omega
  have cases : p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 ∨ p=29 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SignMixN35P5.checked
  · exact SignMixN35P6.checked
  · exact SignMixN35P7.checked
  · exact SignMixN35P8.checked
  · exact SignBlockN35P9.checked
  · exact SignBlockN35P10.checked
  · exact SignBlockN35P11.checked
  · exact SignMixN35P12.checked
  · exact SignBlockN35P13.checked
  · exact SignBlockN35P14.checked
  · exact SignBlockN35P15.checked
  · exact SignBlockN35P16.checked
  · exact SignBlockN35P17.checked
  · exact SignBlockN35P18.checked
  · exact SignBlockN35P19.checked
  · exact SignBlockN35P20.checked
  · exact SignBlockN35P21.checked
  · exact SignBlockN35P22.checked
  · exact SignBlockN35P23.checked
  · exact SignMixN35P24.checked
  · exact SignBlockN35P25.checked
  · exact SignBlockN35P26.checked
  · exact SignMixN35P27.checked
  · exact SignMixN35P28.checked
  · exact SignMixN35P29.checked

#print axioms size_35_8_signed
end MMSConjecture
