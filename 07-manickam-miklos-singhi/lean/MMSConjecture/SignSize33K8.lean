import MMSConjecture.PoolFinish
import MMSConjecture.SignMix33P5Lift
import MMSConjecture.SignMix33P6Lift
import MMSConjecture.SignMix33P7Lift
import MMSConjecture.SignMix33P8Lift
import MMSConjecture.SignMix33P9Lift
import MMSConjecture.SignMix33P10Lift
import MMSConjecture.SignMix33P11Lift
import MMSConjecture.SignMix33P12Lift
import MMSConjecture.SignMix33P13Lift
import MMSConjecture.SignMix33P14Lift
import MMSConjecture.SignMix33P15Lift
import MMSConjecture.SignFlex33P16Lift
import MMSConjecture.SignMix33P17Lift
import MMSConjecture.SignAlt33P18Lift
import MMSConjecture.SignMix33P19Lift
import MMSConjecture.SignMix33P20Lift
import MMSConjecture.SignMix33P21Lift
import MMSConjecture.SignMix33P22Lift
import MMSConjecture.SignMix33P23Lift
import MMSConjecture.SignMix33P24Lift
import MMSConjecture.SignMix33P25Lift
import MMSConjecture.SignMix33P26Lift
import MMSConjecture.SignMix33P27Lift
import MMSConjecture.SignMix33P28Lift

namespace MMSConjecture
open PoolSignGeometry
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem size_33_8_signed : MMSHolds 33 8 := by
  apply from_support_cases (by decide)
  intro p hs hb hp
  have hmax : p≤28 := by
    by_cases h : p≤28
    · exact h
    · have hm := binom_mono (show 29≤p by omega) 8
      have hg : binom (33-1) 7≤binom 29 8 := by decide +kernel
      omega
  have cases : p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SignMixN33P5.checked
  · exact SignMixN33P6.checked
  · exact SignMixN33P7.checked
  · exact SignMixN33P8.checked
  · exact SignMixN33P9.checked
  · exact SignMixN33P10.checked
  · exact SignMixN33P11.checked
  · exact SignMixN33P12.checked
  · exact SignMixN33P13.checked
  · exact SignMixN33P14.checked
  · exact SignMixN33P15.checked
  · exact SignFlexN33P16.checked
  · exact SignMixN33P17.checked
  · exact SignAltN33P18.checked
  · exact SignMixN33P19.checked
  · exact SignMixN33P20.checked
  · exact SignMixN33P21.checked
  · exact SignMixN33P22.checked
  · exact SignMixN33P23.checked
  · exact SignMixN33P24.checked
  · exact SignMixN33P25.checked
  · exact SignMixN33P26.checked
  · exact SignMixN33P27.checked
  · exact SignMixN33P28.checked

#print axioms size_33_8_signed
end MMSConjecture
