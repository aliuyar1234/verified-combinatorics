import CaccettaHaggkvist.ClassScoreDefs6
import CaccettaHaggkvist.BatchScore6
import CaccettaHaggkvist.LinearTags6
import CaccettaHaggkvist.LinearCacheCheck6_0
import CaccettaHaggkvist.LinearCacheCheck6_8
import CaccettaHaggkvist.LinearCacheCheck6_16
import CaccettaHaggkvist.LinearCacheCheck6_24
import CaccettaHaggkvist.LinearCacheCheck6_32
import CaccettaHaggkvist.LinearCacheCheck6_40
import CaccettaHaggkvist.LinearCacheCheck6_48
import CaccettaHaggkvist.LinearCacheCheck6_56
import CaccettaHaggkvist.LinearCacheCheck6_64
import CaccettaHaggkvist.LinearCacheCheck6_72
import CaccettaHaggkvist.LinearCacheCheck6_80
import CaccettaHaggkvist.LinearCacheCheck6_88
import CaccettaHaggkvist.LinearCacheCheck6_96
import CaccettaHaggkvist.LinearCacheCheck6_104
import CaccettaHaggkvist.LinearCacheCheck6_112
import CaccettaHaggkvist.LinearCacheCheck6_120
import CaccettaHaggkvist.LinearCacheCheck6_128
import CaccettaHaggkvist.LinearCacheCheck6_136
import CaccettaHaggkvist.LinearCacheCheck6_144
import CaccettaHaggkvist.LinearCacheCheck6_152
import CaccettaHaggkvist.LinearCacheCheck6_160
import CaccettaHaggkvist.LinearCacheCheck6_168
import CaccettaHaggkvist.LinearCacheCheck6_176
import CaccettaHaggkvist.LinearCacheCheck6_184
import CaccettaHaggkvist.LinearCacheCheck6_192
import CaccettaHaggkvist.LinearCacheCheck6_200
import CaccettaHaggkvist.LinearCacheCheck6_208
import CaccettaHaggkvist.LinearCacheCheck6_216
import CaccettaHaggkvist.LinearCacheCheck6_224
import CaccettaHaggkvist.LinearCacheCheck6_232
import CaccettaHaggkvist.LinearCacheCheck6_240
import CaccettaHaggkvist.LinearCacheCheck6_248
import CaccettaHaggkvist.LinearCacheCheck6_256
import CaccettaHaggkvist.LinearCacheCheck6_264
import CaccettaHaggkvist.LinearCacheCheck6_272
import CaccettaHaggkvist.LinearCacheCheck6_280
import CaccettaHaggkvist.LinearCacheCheck6_288
import CaccettaHaggkvist.LinearCacheCheck6_296
import CaccettaHaggkvist.LinearCacheCheck6_304
import CaccettaHaggkvist.LinearCacheCheck6_312

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Flag6Data
theorem linCache_ok (i e : Nat) (hi : i < 317) (he : e < 243) :
    linearCache i e = linAt (repCode5 i) e := by
  by_cases h160 : i < 160
  · by_cases h80 : i < 80
    · by_cases h40 : i < 40
      · by_cases h16 : i < 16
        · by_cases h8 : i < 8
          · exact linearRows_spec linRows_0 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_8 i e (by omega) (by omega) he
        · by_cases h24 : i < 24
          · exact linearRows_spec linRows_16 i e (by omega) (by omega) he
          · by_cases h32 : i < 32
            · exact linearRows_spec linRows_24 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_32 i e (by omega) (by omega) he
      · by_cases h56 : i < 56
        · by_cases h48 : i < 48
          · exact linearRows_spec linRows_40 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_48 i e (by omega) (by omega) he
        · by_cases h64 : i < 64
          · exact linearRows_spec linRows_56 i e (by omega) (by omega) he
          · by_cases h72 : i < 72
            · exact linearRows_spec linRows_64 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_72 i e (by omega) (by omega) he
    · by_cases h120 : i < 120
      · by_cases h96 : i < 96
        · by_cases h88 : i < 88
          · exact linearRows_spec linRows_80 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_88 i e (by omega) (by omega) he
        · by_cases h104 : i < 104
          · exact linearRows_spec linRows_96 i e (by omega) (by omega) he
          · by_cases h112 : i < 112
            · exact linearRows_spec linRows_104 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_112 i e (by omega) (by omega) he
      · by_cases h136 : i < 136
        · by_cases h128 : i < 128
          · exact linearRows_spec linRows_120 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_128 i e (by omega) (by omega) he
        · by_cases h144 : i < 144
          · exact linearRows_spec linRows_136 i e (by omega) (by omega) he
          · by_cases h152 : i < 152
            · exact linearRows_spec linRows_144 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_152 i e (by omega) (by omega) he
  · by_cases h240 : i < 240
    · by_cases h200 : i < 200
      · by_cases h176 : i < 176
        · by_cases h168 : i < 168
          · exact linearRows_spec linRows_160 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_168 i e (by omega) (by omega) he
        · by_cases h184 : i < 184
          · exact linearRows_spec linRows_176 i e (by omega) (by omega) he
          · by_cases h192 : i < 192
            · exact linearRows_spec linRows_184 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_192 i e (by omega) (by omega) he
      · by_cases h216 : i < 216
        · by_cases h208 : i < 208
          · exact linearRows_spec linRows_200 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_208 i e (by omega) (by omega) he
        · by_cases h224 : i < 224
          · exact linearRows_spec linRows_216 i e (by omega) (by omega) he
          · by_cases h232 : i < 232
            · exact linearRows_spec linRows_224 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_232 i e (by omega) (by omega) he
    · by_cases h280 : i < 280
      · by_cases h256 : i < 256
        · by_cases h248 : i < 248
          · exact linearRows_spec linRows_240 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_248 i e (by omega) (by omega) he
        · by_cases h264 : i < 264
          · exact linearRows_spec linRows_256 i e (by omega) (by omega) he
          · by_cases h272 : i < 272
            · exact linearRows_spec linRows_264 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_272 i e (by omega) (by omega) he
      · by_cases h296 : i < 296
        · by_cases h288 : i < 288
          · exact linearRows_spec linRows_280 i e (by omega) (by omega) he
          · exact linearRows_spec linRows_288 i e (by omega) (by omega) he
        · by_cases h304 : i < 304
          · exact linearRows_spec linRows_296 i e (by omega) (by omega) he
          · by_cases h312 : i < 312
            · exact linearRows_spec linRows_304 i e (by omega) (by omega) he
            · exact linearRows_spec linRows_312 i e (by omega) (by omega) he

theorem cachedLin_eq (h e : Nat) : cachedLin h e = linAt h e := by
  unfold cachedLin
  split
  · rename_i hr
    by_cases empty : fiveIndex h = 0
    · simp [empty,linAt]
    · rw [if_neg empty]
      have tags := everyNat_spec tagChecked h hr.1
      simp [tagOK, empty] at tags
      rw [linCache_ok _ _ tags.1 hr.2, tags.2]
  · rfl

theorem lane_agrees (u : Nat) : checkedLane u = laneEval u := by
  have eqf : cachedLin = linAt := by funext h e; exact cachedLin_eq h e
  simp only [checkedLane, laneEval, cachedFromKeys, fromKeys, eqf]

theorem class_score_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    classScore (sampled G xs) = symmetricScore Flag6Data.score (sampled G xs) := by
  unfold classScore
  rw [show checkedLane = laneEval from funext lane_agrees]
  exact fast_sample G xs len

end CaccettaHaggkvist.Canon6
