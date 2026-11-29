import CaccettaHaggkvist.Canon6Check0_0
import CaccettaHaggkvist.Canon6Check1_0
import CaccettaHaggkvist.Canon6Check2_0
import CaccettaHaggkvist.Canon6Check3_0
import CaccettaHaggkvist.Canon6Check4_0
import CaccettaHaggkvist.Canon6Check5_0
import CaccettaHaggkvist.Canon6Check5_8
import CaccettaHaggkvist.Canon6Check5_16
import CaccettaHaggkvist.Canon6Check5_24
import CaccettaHaggkvist.Canon6Check5_32
import CaccettaHaggkvist.Canon6Check5_40
import CaccettaHaggkvist.Canon6Check5_48
import CaccettaHaggkvist.Canon6Check5_56
import CaccettaHaggkvist.Canon6Check5_64
import CaccettaHaggkvist.Canon6Check5_72
import CaccettaHaggkvist.Canon6Check5_80
import CaccettaHaggkvist.Canon6Check5_88
import CaccettaHaggkvist.Canon6Check5_96
import CaccettaHaggkvist.Canon6Check5_104
import CaccettaHaggkvist.Canon6Check5_112
import CaccettaHaggkvist.Canon6Check5_120
import CaccettaHaggkvist.Canon6Check5_128
import CaccettaHaggkvist.Canon6Check5_136
import CaccettaHaggkvist.Canon6Check5_144
import CaccettaHaggkvist.Canon6Check5_152
import CaccettaHaggkvist.Canon6Check5_160
import CaccettaHaggkvist.Canon6Check5_168
import CaccettaHaggkvist.Canon6Check5_176
import CaccettaHaggkvist.Canon6Check5_184
import CaccettaHaggkvist.Canon6Check5_192
import CaccettaHaggkvist.Canon6Check5_200
import CaccettaHaggkvist.Canon6Check5_208
import CaccettaHaggkvist.Canon6Check5_216
import CaccettaHaggkvist.Canon6Check5_224
import CaccettaHaggkvist.Canon6Check5_232
import CaccettaHaggkvist.Canon6Check5_240
import CaccettaHaggkvist.Canon6Check5_248
import CaccettaHaggkvist.Canon6Check5_256
import CaccettaHaggkvist.Canon6Check5_264
import CaccettaHaggkvist.Canon6Check5_272
import CaccettaHaggkvist.Canon6Check5_280
import CaccettaHaggkvist.Canon6Check5_288
import CaccettaHaggkvist.Canon6Check5_296
import CaccettaHaggkvist.Canon6Check5_304
import CaccettaHaggkvist.Canon6Check5_312

namespace CaccettaHaggkvist.Canon6
theorem level0 (i e : Nat) (hi : i < 1) (he : e < 3^0) : step tables 0 i e = true := by
  exact rows_spec rows0_0 i e (by omega) (by omega) he

theorem level1 (i e : Nat) (hi : i < 1) (he : e < 3^1) : step tables 1 i e = true := by
  exact rows_spec rows1_0 i e (by omega) (by omega) he

theorem level2 (i e : Nat) (hi : i < 2) (he : e < 3^2) : step tables 2 i e = true := by
  exact rows_spec rows2_0 i e (by omega) (by omega) he

theorem level3 (i e : Nat) (hi : i < 6) (he : e < 3^3) : step tables 3 i e = true := by
  exact rows_spec rows3_0 i e (by omega) (by omega) he

theorem level4 (i e : Nat) (hi : i < 32) (he : e < 3^4) : step tables 4 i e = true := by
  exact rows_spec rows4_0 i e (by omega) (by omega) he

theorem level5 (i e : Nat) (hi : i < 317) (he : e < 3^5) : step tables 5 i e = true := by
  by_cases h160 : i < 160
  · by_cases h80 : i < 80
    · by_cases h40 : i < 40
      · by_cases h16 : i < 16
        · by_cases h8 : i < 8
          · exact rows_spec rows5_0 i e (by omega) (by omega) he
          · exact rows_spec rows5_8 i e (by omega) (by omega) he
        · by_cases h24 : i < 24
          · exact rows_spec rows5_16 i e (by omega) (by omega) he
          · by_cases h32 : i < 32
            · exact rows_spec rows5_24 i e (by omega) (by omega) he
            · exact rows_spec rows5_32 i e (by omega) (by omega) he
      · by_cases h56 : i < 56
        · by_cases h48 : i < 48
          · exact rows_spec rows5_40 i e (by omega) (by omega) he
          · exact rows_spec rows5_48 i e (by omega) (by omega) he
        · by_cases h64 : i < 64
          · exact rows_spec rows5_56 i e (by omega) (by omega) he
          · by_cases h72 : i < 72
            · exact rows_spec rows5_64 i e (by omega) (by omega) he
            · exact rows_spec rows5_72 i e (by omega) (by omega) he
    · by_cases h120 : i < 120
      · by_cases h96 : i < 96
        · by_cases h88 : i < 88
          · exact rows_spec rows5_80 i e (by omega) (by omega) he
          · exact rows_spec rows5_88 i e (by omega) (by omega) he
        · by_cases h104 : i < 104
          · exact rows_spec rows5_96 i e (by omega) (by omega) he
          · by_cases h112 : i < 112
            · exact rows_spec rows5_104 i e (by omega) (by omega) he
            · exact rows_spec rows5_112 i e (by omega) (by omega) he
      · by_cases h136 : i < 136
        · by_cases h128 : i < 128
          · exact rows_spec rows5_120 i e (by omega) (by omega) he
          · exact rows_spec rows5_128 i e (by omega) (by omega) he
        · by_cases h144 : i < 144
          · exact rows_spec rows5_136 i e (by omega) (by omega) he
          · by_cases h152 : i < 152
            · exact rows_spec rows5_144 i e (by omega) (by omega) he
            · exact rows_spec rows5_152 i e (by omega) (by omega) he
  · by_cases h240 : i < 240
    · by_cases h200 : i < 200
      · by_cases h176 : i < 176
        · by_cases h168 : i < 168
          · exact rows_spec rows5_160 i e (by omega) (by omega) he
          · exact rows_spec rows5_168 i e (by omega) (by omega) he
        · by_cases h184 : i < 184
          · exact rows_spec rows5_176 i e (by omega) (by omega) he
          · by_cases h192 : i < 192
            · exact rows_spec rows5_184 i e (by omega) (by omega) he
            · exact rows_spec rows5_192 i e (by omega) (by omega) he
      · by_cases h216 : i < 216
        · by_cases h208 : i < 208
          · exact rows_spec rows5_200 i e (by omega) (by omega) he
          · exact rows_spec rows5_208 i e (by omega) (by omega) he
        · by_cases h224 : i < 224
          · exact rows_spec rows5_216 i e (by omega) (by omega) he
          · by_cases h232 : i < 232
            · exact rows_spec rows5_224 i e (by omega) (by omega) he
            · exact rows_spec rows5_232 i e (by omega) (by omega) he
    · by_cases h280 : i < 280
      · by_cases h256 : i < 256
        · by_cases h248 : i < 248
          · exact rows_spec rows5_240 i e (by omega) (by omega) he
          · exact rows_spec rows5_248 i e (by omega) (by omega) he
        · by_cases h264 : i < 264
          · exact rows_spec rows5_256 i e (by omega) (by omega) he
          · by_cases h272 : i < 272
            · exact rows_spec rows5_264 i e (by omega) (by omega) he
            · exact rows_spec rows5_272 i e (by omega) (by omega) he
      · by_cases h296 : i < 296
        · by_cases h288 : i < 288
          · exact rows_spec rows5_280 i e (by omega) (by omega) he
          · exact rows_spec rows5_288 i e (by omega) (by omega) he
        · by_cases h304 : i < 304
          · exact rows_spec rows5_296 i e (by omega) (by omega) he
          · by_cases h312 : i < 312
            · exact rows_spec rows5_304 i e (by omega) (by omega) he
            · exact rows_spec rows5_312 i e (by omega) (by omega) he

theorem checked : ∀ k < 6, ∀ i < tables.count k, ∀ e < 3^k, step tables k i e = true := by
  intro k hk i hi e he
  by_cases h : k = 0
  · subst k; exact level0 i e hi he
  by_cases h : k = 1
  · subst k; exact level1 i e hi he
  by_cases h : k = 2
  · subst k; exact level2 i e hi he
  by_cases h : k = 3
  · subst k; exact level3 i e hi he
  by_cases h : k = 4
  · subst k; exact level4 i e hi he
  by_cases h : k = 5
  · subst k; exact level5 i e hi he
  omega

end CaccettaHaggkvist.Canon6
