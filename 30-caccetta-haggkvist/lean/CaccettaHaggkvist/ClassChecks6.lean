import CaccettaHaggkvist.ClassCheck6_0
import CaccettaHaggkvist.ClassCheck6_64
import CaccettaHaggkvist.ClassCheck6_128
import CaccettaHaggkvist.ClassCheck6_192
import CaccettaHaggkvist.ClassCheck6_256
import CaccettaHaggkvist.ClassCheck6_320
import CaccettaHaggkvist.ClassCheck6_384
import CaccettaHaggkvist.ClassCheck6_448
import CaccettaHaggkvist.ClassCheck6_512
import CaccettaHaggkvist.ClassCheck6_576
import CaccettaHaggkvist.ClassCheck6_640
import CaccettaHaggkvist.ClassCheck6_704
import CaccettaHaggkvist.ClassCheck6_768
import CaccettaHaggkvist.ClassCheck6_832
import CaccettaHaggkvist.ClassCheck6_896
import CaccettaHaggkvist.ClassCheck6_960
import CaccettaHaggkvist.ClassCheck6_1024
import CaccettaHaggkvist.ClassCheck6_1088
import CaccettaHaggkvist.ClassCheck6_1152
import CaccettaHaggkvist.ClassCheck6_1216
import CaccettaHaggkvist.ClassCheck6_1280
import CaccettaHaggkvist.ClassCheck6_1344
import CaccettaHaggkvist.ClassCheck6_1408
import CaccettaHaggkvist.ClassCheck6_1472
import CaccettaHaggkvist.ClassCheck6_1536
import CaccettaHaggkvist.ClassCheck6_1600
import CaccettaHaggkvist.ClassCheck6_1664
import CaccettaHaggkvist.ClassCheck6_1728
import CaccettaHaggkvist.ClassCheck6_1792
import CaccettaHaggkvist.ClassCheck6_1856
import CaccettaHaggkvist.ClassCheck6_1920
import CaccettaHaggkvist.ClassCheck6_1984
import CaccettaHaggkvist.ClassCheck6_2048
import CaccettaHaggkvist.ClassCheck6_2112
import CaccettaHaggkvist.ClassCheck6_2176
import CaccettaHaggkvist.ClassCheck6_2240
import CaccettaHaggkvist.ClassCheck6_2304
import CaccettaHaggkvist.ClassCheck6_2368
import CaccettaHaggkvist.ClassCheck6_2432
import CaccettaHaggkvist.ClassCheck6_2496
import CaccettaHaggkvist.ClassCheck6_2560
import CaccettaHaggkvist.ClassCheck6_2624
import CaccettaHaggkvist.ClassCheck6_2688
import CaccettaHaggkvist.ClassCheck6_2752
import CaccettaHaggkvist.ClassCheck6_2816
import CaccettaHaggkvist.ClassCheck6_2880
import CaccettaHaggkvist.ClassCheck6_2944
import CaccettaHaggkvist.ClassCheck6_3008
import CaccettaHaggkvist.ClassCheck6_3072
import CaccettaHaggkvist.ClassCheck6_3136
import CaccettaHaggkvist.ClassCheck6_3200
import CaccettaHaggkvist.ClassCheck6_3264
import CaccettaHaggkvist.ClassCheck6_3328
import CaccettaHaggkvist.ClassCheck6_3392
import CaccettaHaggkvist.ClassCheck6_3456
import CaccettaHaggkvist.ClassCheck6_3520
import CaccettaHaggkvist.ClassCheck6_3584
import CaccettaHaggkvist.ClassCheck6_3648
import CaccettaHaggkvist.ClassCheck6_3712
import CaccettaHaggkvist.ClassCheck6_3776
import CaccettaHaggkvist.ClassCheck6_3840
import CaccettaHaggkvist.ClassCheck6_3904
import CaccettaHaggkvist.ClassCheck6_3968
import CaccettaHaggkvist.ClassCheck6_4032
import CaccettaHaggkvist.ClassCheck6_4096
import CaccettaHaggkvist.ClassCheck6_4160
import CaccettaHaggkvist.ClassCheck6_4224
import CaccettaHaggkvist.ClassCheck6_4288
import CaccettaHaggkvist.ClassCheck6_4352
import CaccettaHaggkvist.ClassCheck6_4416
import CaccettaHaggkvist.ClassCheck6_4480
import CaccettaHaggkvist.ClassCheck6_4544
import CaccettaHaggkvist.ClassCheck6_4608
import CaccettaHaggkvist.ClassCheck6_4672
import CaccettaHaggkvist.ClassCheck6_4736
import CaccettaHaggkvist.ClassCheck6_4800
import CaccettaHaggkvist.ClassCheck6_4864
import CaccettaHaggkvist.ClassCheck6_4928
import CaccettaHaggkvist.ClassCheck6_4992
import CaccettaHaggkvist.ClassCheck6_5056
import CaccettaHaggkvist.ClassCheck6_5120
import CaccettaHaggkvist.ClassCheck6_5184
import CaccettaHaggkvist.ClassCheck6_5248
import CaccettaHaggkvist.ClassCheck6_5312
import CaccettaHaggkvist.ClassCheck6_5376
import CaccettaHaggkvist.ClassCheck6_5440
import CaccettaHaggkvist.ClassCheck6_5504
import CaccettaHaggkvist.ClassCheck6_5568
import CaccettaHaggkvist.ClassCheck6_5632
import CaccettaHaggkvist.ClassCheck6_5696
import CaccettaHaggkvist.ClassCheck6_5760
import CaccettaHaggkvist.ClassCheck6_5824
import CaccettaHaggkvist.ClassCheck6_5888
import CaccettaHaggkvist.ClassCheck6_5952
import CaccettaHaggkvist.ClassCheck6_6016
import CaccettaHaggkvist.ClassCheck6_6080
import CaccettaHaggkvist.ClassCheck6_6144
import CaccettaHaggkvist.ClassCheck6_6208
import CaccettaHaggkvist.ClassCheck6_6272
import CaccettaHaggkvist.ClassCheck6_6336
import CaccettaHaggkvist.ClassCheck6_6400
import CaccettaHaggkvist.ClassCheck6_6464
import CaccettaHaggkvist.ClassCheck6_6528

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem negative_classes (i : Nat) (hi : i < 6583) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3264 : i < 3264
  · by_cases h1600 : i < 1600
    · by_cases h768 : i < 768
      · by_cases h384 : i < 384
        · by_cases h192 : i < 192
          · by_cases h64 : i < 64
            · exact negativeFrom0 i (by omega) (by omega)
            · by_cases h128 : i < 128
              · exact negativeFrom64 i (by omega) (by omega)
              · exact negativeFrom128 i (by omega) (by omega)
          · by_cases h256 : i < 256
            · exact negativeFrom192 i (by omega) (by omega)
            · by_cases h320 : i < 320
              · exact negativeFrom256 i (by omega) (by omega)
              · exact negativeFrom320 i (by omega) (by omega)
        · by_cases h576 : i < 576
          · by_cases h448 : i < 448
            · exact negativeFrom384 i (by omega) (by omega)
            · by_cases h512 : i < 512
              · exact negativeFrom448 i (by omega) (by omega)
              · exact negativeFrom512 i (by omega) (by omega)
          · by_cases h640 : i < 640
            · exact negativeFrom576 i (by omega) (by omega)
            · by_cases h704 : i < 704
              · exact negativeFrom640 i (by omega) (by omega)
              · exact negativeFrom704 i (by omega) (by omega)
      · by_cases h1152 : i < 1152
        · by_cases h960 : i < 960
          · by_cases h832 : i < 832
            · exact negativeFrom768 i (by omega) (by omega)
            · by_cases h896 : i < 896
              · exact negativeFrom832 i (by omega) (by omega)
              · exact negativeFrom896 i (by omega) (by omega)
          · by_cases h1024 : i < 1024
            · exact negativeFrom960 i (by omega) (by omega)
            · by_cases h1088 : i < 1088
              · exact negativeFrom1024 i (by omega) (by omega)
              · exact negativeFrom1088 i (by omega) (by omega)
        · by_cases h1344 : i < 1344
          · by_cases h1216 : i < 1216
            · exact negativeFrom1152 i (by omega) (by omega)
            · by_cases h1280 : i < 1280
              · exact negativeFrom1216 i (by omega) (by omega)
              · exact negativeFrom1280 i (by omega) (by omega)
          · by_cases h1472 : i < 1472
            · by_cases h1408 : i < 1408
              · exact negativeFrom1344 i (by omega) (by omega)
              · exact negativeFrom1408 i (by omega) (by omega)
            · by_cases h1536 : i < 1536
              · exact negativeFrom1472 i (by omega) (by omega)
              · exact negativeFrom1536 i (by omega) (by omega)
    · by_cases h2432 : i < 2432
      · by_cases h1984 : i < 1984
        · by_cases h1792 : i < 1792
          · by_cases h1664 : i < 1664
            · exact negativeFrom1600 i (by omega) (by omega)
            · by_cases h1728 : i < 1728
              · exact negativeFrom1664 i (by omega) (by omega)
              · exact negativeFrom1728 i (by omega) (by omega)
          · by_cases h1856 : i < 1856
            · exact negativeFrom1792 i (by omega) (by omega)
            · by_cases h1920 : i < 1920
              · exact negativeFrom1856 i (by omega) (by omega)
              · exact negativeFrom1920 i (by omega) (by omega)
        · by_cases h2176 : i < 2176
          · by_cases h2048 : i < 2048
            · exact negativeFrom1984 i (by omega) (by omega)
            · by_cases h2112 : i < 2112
              · exact negativeFrom2048 i (by omega) (by omega)
              · exact negativeFrom2112 i (by omega) (by omega)
          · by_cases h2304 : i < 2304
            · by_cases h2240 : i < 2240
              · exact negativeFrom2176 i (by omega) (by omega)
              · exact negativeFrom2240 i (by omega) (by omega)
            · by_cases h2368 : i < 2368
              · exact negativeFrom2304 i (by omega) (by omega)
              · exact negativeFrom2368 i (by omega) (by omega)
      · by_cases h2816 : i < 2816
        · by_cases h2624 : i < 2624
          · by_cases h2496 : i < 2496
            · exact negativeFrom2432 i (by omega) (by omega)
            · by_cases h2560 : i < 2560
              · exact negativeFrom2496 i (by omega) (by omega)
              · exact negativeFrom2560 i (by omega) (by omega)
          · by_cases h2688 : i < 2688
            · exact negativeFrom2624 i (by omega) (by omega)
            · by_cases h2752 : i < 2752
              · exact negativeFrom2688 i (by omega) (by omega)
              · exact negativeFrom2752 i (by omega) (by omega)
        · by_cases h3008 : i < 3008
          · by_cases h2880 : i < 2880
            · exact negativeFrom2816 i (by omega) (by omega)
            · by_cases h2944 : i < 2944
              · exact negativeFrom2880 i (by omega) (by omega)
              · exact negativeFrom2944 i (by omega) (by omega)
          · by_cases h3136 : i < 3136
            · by_cases h3072 : i < 3072
              · exact negativeFrom3008 i (by omega) (by omega)
              · exact negativeFrom3072 i (by omega) (by omega)
            · by_cases h3200 : i < 3200
              · exact negativeFrom3136 i (by omega) (by omega)
              · exact negativeFrom3200 i (by omega) (by omega)
  · by_cases h4928 : i < 4928
    · by_cases h4096 : i < 4096
      · by_cases h3648 : i < 3648
        · by_cases h3456 : i < 3456
          · by_cases h3328 : i < 3328
            · exact negativeFrom3264 i (by omega) (by omega)
            · by_cases h3392 : i < 3392
              · exact negativeFrom3328 i (by omega) (by omega)
              · exact negativeFrom3392 i (by omega) (by omega)
          · by_cases h3520 : i < 3520
            · exact negativeFrom3456 i (by omega) (by omega)
            · by_cases h3584 : i < 3584
              · exact negativeFrom3520 i (by omega) (by omega)
              · exact negativeFrom3584 i (by omega) (by omega)
        · by_cases h3840 : i < 3840
          · by_cases h3712 : i < 3712
            · exact negativeFrom3648 i (by omega) (by omega)
            · by_cases h3776 : i < 3776
              · exact negativeFrom3712 i (by omega) (by omega)
              · exact negativeFrom3776 i (by omega) (by omega)
          · by_cases h3968 : i < 3968
            · by_cases h3904 : i < 3904
              · exact negativeFrom3840 i (by omega) (by omega)
              · exact negativeFrom3904 i (by omega) (by omega)
            · by_cases h4032 : i < 4032
              · exact negativeFrom3968 i (by omega) (by omega)
              · exact negativeFrom4032 i (by omega) (by omega)
      · by_cases h4480 : i < 4480
        · by_cases h4288 : i < 4288
          · by_cases h4160 : i < 4160
            · exact negativeFrom4096 i (by omega) (by omega)
            · by_cases h4224 : i < 4224
              · exact negativeFrom4160 i (by omega) (by omega)
              · exact negativeFrom4224 i (by omega) (by omega)
          · by_cases h4352 : i < 4352
            · exact negativeFrom4288 i (by omega) (by omega)
            · by_cases h4416 : i < 4416
              · exact negativeFrom4352 i (by omega) (by omega)
              · exact negativeFrom4416 i (by omega) (by omega)
        · by_cases h4672 : i < 4672
          · by_cases h4544 : i < 4544
            · exact negativeFrom4480 i (by omega) (by omega)
            · by_cases h4608 : i < 4608
              · exact negativeFrom4544 i (by omega) (by omega)
              · exact negativeFrom4608 i (by omega) (by omega)
          · by_cases h4800 : i < 4800
            · by_cases h4736 : i < 4736
              · exact negativeFrom4672 i (by omega) (by omega)
              · exact negativeFrom4736 i (by omega) (by omega)
            · by_cases h4864 : i < 4864
              · exact negativeFrom4800 i (by omega) (by omega)
              · exact negativeFrom4864 i (by omega) (by omega)
    · by_cases h5760 : i < 5760
      · by_cases h5312 : i < 5312
        · by_cases h5120 : i < 5120
          · by_cases h4992 : i < 4992
            · exact negativeFrom4928 i (by omega) (by omega)
            · by_cases h5056 : i < 5056
              · exact negativeFrom4992 i (by omega) (by omega)
              · exact negativeFrom5056 i (by omega) (by omega)
          · by_cases h5184 : i < 5184
            · exact negativeFrom5120 i (by omega) (by omega)
            · by_cases h5248 : i < 5248
              · exact negativeFrom5184 i (by omega) (by omega)
              · exact negativeFrom5248 i (by omega) (by omega)
        · by_cases h5504 : i < 5504
          · by_cases h5376 : i < 5376
            · exact negativeFrom5312 i (by omega) (by omega)
            · by_cases h5440 : i < 5440
              · exact negativeFrom5376 i (by omega) (by omega)
              · exact negativeFrom5440 i (by omega) (by omega)
          · by_cases h5632 : i < 5632
            · by_cases h5568 : i < 5568
              · exact negativeFrom5504 i (by omega) (by omega)
              · exact negativeFrom5568 i (by omega) (by omega)
            · by_cases h5696 : i < 5696
              · exact negativeFrom5632 i (by omega) (by omega)
              · exact negativeFrom5696 i (by omega) (by omega)
      · by_cases h6144 : i < 6144
        · by_cases h5952 : i < 5952
          · by_cases h5824 : i < 5824
            · exact negativeFrom5760 i (by omega) (by omega)
            · by_cases h5888 : i < 5888
              · exact negativeFrom5824 i (by omega) (by omega)
              · exact negativeFrom5888 i (by omega) (by omega)
          · by_cases h6016 : i < 6016
            · exact negativeFrom5952 i (by omega) (by omega)
            · by_cases h6080 : i < 6080
              · exact negativeFrom6016 i (by omega) (by omega)
              · exact negativeFrom6080 i (by omega) (by omega)
        · by_cases h6336 : i < 6336
          · by_cases h6208 : i < 6208
            · exact negativeFrom6144 i (by omega) (by omega)
            · by_cases h6272 : i < 6272
              · exact negativeFrom6208 i (by omega) (by omega)
              · exact negativeFrom6272 i (by omega) (by omega)
          · by_cases h6464 : i < 6464
            · by_cases h6400 : i < 6400
              · exact negativeFrom6336 i (by omega) (by omega)
              · exact negativeFrom6400 i (by omega) (by omega)
            · by_cases h6528 : i < 6528
              · exact negativeFrom6464 i (by omega) (by omega)
              · exact negativeFrom6528 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
