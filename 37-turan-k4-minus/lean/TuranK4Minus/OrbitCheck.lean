import TuranK4Minus.OrbitData

namespace TuranK4Minus.Orbit


-- A token either identifies a forbidden pattern, an edge already present,
-- or the permutation and representative whose image is the extension.
def step (i j : Nat) : Bool :=
  let base := host i
  let enlarged := base ||| (1 <<< j)
  let val := ((tokens i) >>> (26*j)) &&& 67108863
  if val < 140 then
    let bad := forbidden val
    (enlarged &&& bad) == bad
  else if val = 140 then enlarged == base
  else
    let u := val-141
    let target := u / 5040
    let perm := u % 5040
    decide (target < 8157) &&
      (((expanded target * kernels perm) >>> 1394) &&& 2199023255551 == enlarged)

def orbitChunk (k : Nat) : Bool := (List.range (min 64 (8157-k*64))).all fun ix =>
  (List.range 35).all (step (k*64+ix))

set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem part0 : orbitChunk 0 = true := by decide +kernel
private theorem part1 : orbitChunk 1 = true := by decide +kernel
private theorem part2 : orbitChunk 2 = true := by decide +kernel
private theorem part3 : orbitChunk 3 = true := by decide +kernel
private theorem part4 : orbitChunk 4 = true := by decide +kernel
private theorem part5 : orbitChunk 5 = true := by decide +kernel
private theorem part6 : orbitChunk 6 = true := by decide +kernel
private theorem part7 : orbitChunk 7 = true := by decide +kernel
private theorem part8 : orbitChunk 8 = true := by decide +kernel
private theorem part9 : orbitChunk 9 = true := by decide +kernel
private theorem part10 : orbitChunk 10 = true := by decide +kernel
private theorem part11 : orbitChunk 11 = true := by decide +kernel
private theorem part12 : orbitChunk 12 = true := by decide +kernel
private theorem part13 : orbitChunk 13 = true := by decide +kernel
private theorem part14 : orbitChunk 14 = true := by decide +kernel
private theorem part15 : orbitChunk 15 = true := by decide +kernel
private theorem part16 : orbitChunk 16 = true := by decide +kernel
private theorem part17 : orbitChunk 17 = true := by decide +kernel
private theorem part18 : orbitChunk 18 = true := by decide +kernel
private theorem part19 : orbitChunk 19 = true := by decide +kernel
private theorem part20 : orbitChunk 20 = true := by decide +kernel
private theorem part21 : orbitChunk 21 = true := by decide +kernel
private theorem part22 : orbitChunk 22 = true := by decide +kernel
private theorem part23 : orbitChunk 23 = true := by decide +kernel
private theorem part24 : orbitChunk 24 = true := by decide +kernel
private theorem part25 : orbitChunk 25 = true := by decide +kernel
private theorem part26 : orbitChunk 26 = true := by decide +kernel
private theorem part27 : orbitChunk 27 = true := by decide +kernel
private theorem part28 : orbitChunk 28 = true := by decide +kernel
private theorem part29 : orbitChunk 29 = true := by decide +kernel
private theorem part30 : orbitChunk 30 = true := by decide +kernel
private theorem part31 : orbitChunk 31 = true := by decide +kernel
private theorem part32 : orbitChunk 32 = true := by decide +kernel
private theorem part33 : orbitChunk 33 = true := by decide +kernel
private theorem part34 : orbitChunk 34 = true := by decide +kernel
private theorem part35 : orbitChunk 35 = true := by decide +kernel
private theorem part36 : orbitChunk 36 = true := by decide +kernel
private theorem part37 : orbitChunk 37 = true := by decide +kernel
private theorem part38 : orbitChunk 38 = true := by decide +kernel
private theorem part39 : orbitChunk 39 = true := by decide +kernel
private theorem part40 : orbitChunk 40 = true := by decide +kernel
private theorem part41 : orbitChunk 41 = true := by decide +kernel
private theorem part42 : orbitChunk 42 = true := by decide +kernel
private theorem part43 : orbitChunk 43 = true := by decide +kernel
private theorem part44 : orbitChunk 44 = true := by decide +kernel
private theorem part45 : orbitChunk 45 = true := by decide +kernel
private theorem part46 : orbitChunk 46 = true := by decide +kernel
private theorem part47 : orbitChunk 47 = true := by decide +kernel
private theorem part48 : orbitChunk 48 = true := by decide +kernel
private theorem part49 : orbitChunk 49 = true := by decide +kernel
private theorem part50 : orbitChunk 50 = true := by decide +kernel
private theorem part51 : orbitChunk 51 = true := by decide +kernel
private theorem part52 : orbitChunk 52 = true := by decide +kernel
private theorem part53 : orbitChunk 53 = true := by decide +kernel
private theorem part54 : orbitChunk 54 = true := by decide +kernel
private theorem part55 : orbitChunk 55 = true := by decide +kernel
private theorem part56 : orbitChunk 56 = true := by decide +kernel
private theorem part57 : orbitChunk 57 = true := by decide +kernel
private theorem part58 : orbitChunk 58 = true := by decide +kernel
private theorem part59 : orbitChunk 59 = true := by decide +kernel
private theorem part60 : orbitChunk 60 = true := by decide +kernel
private theorem part61 : orbitChunk 61 = true := by decide +kernel
private theorem part62 : orbitChunk 62 = true := by decide +kernel
private theorem part63 : orbitChunk 63 = true := by decide +kernel
private theorem part64 : orbitChunk 64 = true := by decide +kernel
private theorem part65 : orbitChunk 65 = true := by decide +kernel
private theorem part66 : orbitChunk 66 = true := by decide +kernel
private theorem part67 : orbitChunk 67 = true := by decide +kernel
private theorem part68 : orbitChunk 68 = true := by decide +kernel
private theorem part69 : orbitChunk 69 = true := by decide +kernel
private theorem part70 : orbitChunk 70 = true := by decide +kernel
private theorem part71 : orbitChunk 71 = true := by decide +kernel
private theorem part72 : orbitChunk 72 = true := by decide +kernel
private theorem part73 : orbitChunk 73 = true := by decide +kernel
private theorem part74 : orbitChunk 74 = true := by decide +kernel
private theorem part75 : orbitChunk 75 = true := by decide +kernel
private theorem part76 : orbitChunk 76 = true := by decide +kernel
private theorem part77 : orbitChunk 77 = true := by decide +kernel
private theorem part78 : orbitChunk 78 = true := by decide +kernel
private theorem part79 : orbitChunk 79 = true := by decide +kernel
private theorem part80 : orbitChunk 80 = true := by decide +kernel
private theorem part81 : orbitChunk 81 = true := by decide +kernel
private theorem part82 : orbitChunk 82 = true := by decide +kernel
private theorem part83 : orbitChunk 83 = true := by decide +kernel
private theorem part84 : orbitChunk 84 = true := by decide +kernel
private theorem part85 : orbitChunk 85 = true := by decide +kernel
private theorem part86 : orbitChunk 86 = true := by decide +kernel
private theorem part87 : orbitChunk 87 = true := by decide +kernel
private theorem part88 : orbitChunk 88 = true := by decide +kernel
private theorem part89 : orbitChunk 89 = true := by decide +kernel
private theorem part90 : orbitChunk 90 = true := by decide +kernel
private theorem part91 : orbitChunk 91 = true := by decide +kernel
private theorem part92 : orbitChunk 92 = true := by decide +kernel
private theorem part93 : orbitChunk 93 = true := by decide +kernel
private theorem part94 : orbitChunk 94 = true := by decide +kernel
private theorem part95 : orbitChunk 95 = true := by decide +kernel
private theorem part96 : orbitChunk 96 = true := by decide +kernel
private theorem part97 : orbitChunk 97 = true := by decide +kernel
private theorem part98 : orbitChunk 98 = true := by decide +kernel
private theorem part99 : orbitChunk 99 = true := by decide +kernel
private theorem part100 : orbitChunk 100 = true := by decide +kernel
private theorem part101 : orbitChunk 101 = true := by decide +kernel
private theorem part102 : orbitChunk 102 = true := by decide +kernel
private theorem part103 : orbitChunk 103 = true := by decide +kernel
private theorem part104 : orbitChunk 104 = true := by decide +kernel
private theorem part105 : orbitChunk 105 = true := by decide +kernel
private theorem part106 : orbitChunk 106 = true := by decide +kernel
private theorem part107 : orbitChunk 107 = true := by decide +kernel
private theorem part108 : orbitChunk 108 = true := by decide +kernel
private theorem part109 : orbitChunk 109 = true := by decide +kernel
private theorem part110 : orbitChunk 110 = true := by decide +kernel
private theorem part111 : orbitChunk 111 = true := by decide +kernel
private theorem part112 : orbitChunk 112 = true := by decide +kernel
private theorem part113 : orbitChunk 113 = true := by decide +kernel
private theorem part114 : orbitChunk 114 = true := by decide +kernel
private theorem part115 : orbitChunk 115 = true := by decide +kernel
private theorem part116 : orbitChunk 116 = true := by decide +kernel
private theorem part117 : orbitChunk 117 = true := by decide +kernel
private theorem part118 : orbitChunk 118 = true := by decide +kernel
private theorem part119 : orbitChunk 119 = true := by decide +kernel
private theorem part120 : orbitChunk 120 = true := by decide +kernel
private theorem part121 : orbitChunk 121 = true := by decide +kernel
private theorem part122 : orbitChunk 122 = true := by decide +kernel
private theorem part123 : orbitChunk 123 = true := by decide +kernel
private theorem part124 : orbitChunk 124 = true := by decide +kernel
private theorem part125 : orbitChunk 125 = true := by decide +kernel
private theorem part126 : orbitChunk 126 = true := by decide +kernel
private theorem part127 : orbitChunk 127 = true := by decide +kernel

private theorem chunk_ok (k : Nat) (h : orbitChunk k = true) (i j : Nat)
    (lo : 64*k ≤ i) (hi : i < 64*k+64) (bound : i < 8157) (hj : j < 35) :
    step i j = true := by
  have hix : i-k*64 ∈ List.range (min 64 (8157-k*64)) := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h _ hix
  simpa [Nat.add_sub_of_le (show k*64 ≤ i by omega)] using List.all_eq_true.mp hrow j (List.mem_range.mpr hj)

theorem all_steps (i j : Nat) (hi : i < 8157) (hj : j < 35) : step i j = true := by
  by_cases h64 : i < 4096
  · by_cases h32 : i < 2048
    · by_cases h16 : i < 1024
      · by_cases h8 : i < 512
        · by_cases h4 : i < 256
          · by_cases h2 : i < 128
            · by_cases h1 : i < 64
              · exact chunk_ok 0 part0 i j (by omega) (by omega) hi hj
              · exact chunk_ok 1 part1 i j (by omega) (by omega) hi hj
            · by_cases h3 : i < 192
              · exact chunk_ok 2 part2 i j (by omega) (by omega) hi hj
              · exact chunk_ok 3 part3 i j (by omega) (by omega) hi hj
          · by_cases h6 : i < 384
            · by_cases h5 : i < 320
              · exact chunk_ok 4 part4 i j (by omega) (by omega) hi hj
              · exact chunk_ok 5 part5 i j (by omega) (by omega) hi hj
            · by_cases h7 : i < 448
              · exact chunk_ok 6 part6 i j (by omega) (by omega) hi hj
              · exact chunk_ok 7 part7 i j (by omega) (by omega) hi hj
        · by_cases h12 : i < 768
          · by_cases h10 : i < 640
            · by_cases h9 : i < 576
              · exact chunk_ok 8 part8 i j (by omega) (by omega) hi hj
              · exact chunk_ok 9 part9 i j (by omega) (by omega) hi hj
            · by_cases h11 : i < 704
              · exact chunk_ok 10 part10 i j (by omega) (by omega) hi hj
              · exact chunk_ok 11 part11 i j (by omega) (by omega) hi hj
          · by_cases h14 : i < 896
            · by_cases h13 : i < 832
              · exact chunk_ok 12 part12 i j (by omega) (by omega) hi hj
              · exact chunk_ok 13 part13 i j (by omega) (by omega) hi hj
            · by_cases h15 : i < 960
              · exact chunk_ok 14 part14 i j (by omega) (by omega) hi hj
              · exact chunk_ok 15 part15 i j (by omega) (by omega) hi hj
      · by_cases h24 : i < 1536
        · by_cases h20 : i < 1280
          · by_cases h18 : i < 1152
            · by_cases h17 : i < 1088
              · exact chunk_ok 16 part16 i j (by omega) (by omega) hi hj
              · exact chunk_ok 17 part17 i j (by omega) (by omega) hi hj
            · by_cases h19 : i < 1216
              · exact chunk_ok 18 part18 i j (by omega) (by omega) hi hj
              · exact chunk_ok 19 part19 i j (by omega) (by omega) hi hj
          · by_cases h22 : i < 1408
            · by_cases h21 : i < 1344
              · exact chunk_ok 20 part20 i j (by omega) (by omega) hi hj
              · exact chunk_ok 21 part21 i j (by omega) (by omega) hi hj
            · by_cases h23 : i < 1472
              · exact chunk_ok 22 part22 i j (by omega) (by omega) hi hj
              · exact chunk_ok 23 part23 i j (by omega) (by omega) hi hj
        · by_cases h28 : i < 1792
          · by_cases h26 : i < 1664
            · by_cases h25 : i < 1600
              · exact chunk_ok 24 part24 i j (by omega) (by omega) hi hj
              · exact chunk_ok 25 part25 i j (by omega) (by omega) hi hj
            · by_cases h27 : i < 1728
              · exact chunk_ok 26 part26 i j (by omega) (by omega) hi hj
              · exact chunk_ok 27 part27 i j (by omega) (by omega) hi hj
          · by_cases h30 : i < 1920
            · by_cases h29 : i < 1856
              · exact chunk_ok 28 part28 i j (by omega) (by omega) hi hj
              · exact chunk_ok 29 part29 i j (by omega) (by omega) hi hj
            · by_cases h31 : i < 1984
              · exact chunk_ok 30 part30 i j (by omega) (by omega) hi hj
              · exact chunk_ok 31 part31 i j (by omega) (by omega) hi hj
    · by_cases h48 : i < 3072
      · by_cases h40 : i < 2560
        · by_cases h36 : i < 2304
          · by_cases h34 : i < 2176
            · by_cases h33 : i < 2112
              · exact chunk_ok 32 part32 i j (by omega) (by omega) hi hj
              · exact chunk_ok 33 part33 i j (by omega) (by omega) hi hj
            · by_cases h35 : i < 2240
              · exact chunk_ok 34 part34 i j (by omega) (by omega) hi hj
              · exact chunk_ok 35 part35 i j (by omega) (by omega) hi hj
          · by_cases h38 : i < 2432
            · by_cases h37 : i < 2368
              · exact chunk_ok 36 part36 i j (by omega) (by omega) hi hj
              · exact chunk_ok 37 part37 i j (by omega) (by omega) hi hj
            · by_cases h39 : i < 2496
              · exact chunk_ok 38 part38 i j (by omega) (by omega) hi hj
              · exact chunk_ok 39 part39 i j (by omega) (by omega) hi hj
        · by_cases h44 : i < 2816
          · by_cases h42 : i < 2688
            · by_cases h41 : i < 2624
              · exact chunk_ok 40 part40 i j (by omega) (by omega) hi hj
              · exact chunk_ok 41 part41 i j (by omega) (by omega) hi hj
            · by_cases h43 : i < 2752
              · exact chunk_ok 42 part42 i j (by omega) (by omega) hi hj
              · exact chunk_ok 43 part43 i j (by omega) (by omega) hi hj
          · by_cases h46 : i < 2944
            · by_cases h45 : i < 2880
              · exact chunk_ok 44 part44 i j (by omega) (by omega) hi hj
              · exact chunk_ok 45 part45 i j (by omega) (by omega) hi hj
            · by_cases h47 : i < 3008
              · exact chunk_ok 46 part46 i j (by omega) (by omega) hi hj
              · exact chunk_ok 47 part47 i j (by omega) (by omega) hi hj
      · by_cases h56 : i < 3584
        · by_cases h52 : i < 3328
          · by_cases h50 : i < 3200
            · by_cases h49 : i < 3136
              · exact chunk_ok 48 part48 i j (by omega) (by omega) hi hj
              · exact chunk_ok 49 part49 i j (by omega) (by omega) hi hj
            · by_cases h51 : i < 3264
              · exact chunk_ok 50 part50 i j (by omega) (by omega) hi hj
              · exact chunk_ok 51 part51 i j (by omega) (by omega) hi hj
          · by_cases h54 : i < 3456
            · by_cases h53 : i < 3392
              · exact chunk_ok 52 part52 i j (by omega) (by omega) hi hj
              · exact chunk_ok 53 part53 i j (by omega) (by omega) hi hj
            · by_cases h55 : i < 3520
              · exact chunk_ok 54 part54 i j (by omega) (by omega) hi hj
              · exact chunk_ok 55 part55 i j (by omega) (by omega) hi hj
        · by_cases h60 : i < 3840
          · by_cases h58 : i < 3712
            · by_cases h57 : i < 3648
              · exact chunk_ok 56 part56 i j (by omega) (by omega) hi hj
              · exact chunk_ok 57 part57 i j (by omega) (by omega) hi hj
            · by_cases h59 : i < 3776
              · exact chunk_ok 58 part58 i j (by omega) (by omega) hi hj
              · exact chunk_ok 59 part59 i j (by omega) (by omega) hi hj
          · by_cases h62 : i < 3968
            · by_cases h61 : i < 3904
              · exact chunk_ok 60 part60 i j (by omega) (by omega) hi hj
              · exact chunk_ok 61 part61 i j (by omega) (by omega) hi hj
            · by_cases h63 : i < 4032
              · exact chunk_ok 62 part62 i j (by omega) (by omega) hi hj
              · exact chunk_ok 63 part63 i j (by omega) (by omega) hi hj
  · by_cases h96 : i < 6144
    · by_cases h80 : i < 5120
      · by_cases h72 : i < 4608
        · by_cases h68 : i < 4352
          · by_cases h66 : i < 4224
            · by_cases h65 : i < 4160
              · exact chunk_ok 64 part64 i j (by omega) (by omega) hi hj
              · exact chunk_ok 65 part65 i j (by omega) (by omega) hi hj
            · by_cases h67 : i < 4288
              · exact chunk_ok 66 part66 i j (by omega) (by omega) hi hj
              · exact chunk_ok 67 part67 i j (by omega) (by omega) hi hj
          · by_cases h70 : i < 4480
            · by_cases h69 : i < 4416
              · exact chunk_ok 68 part68 i j (by omega) (by omega) hi hj
              · exact chunk_ok 69 part69 i j (by omega) (by omega) hi hj
            · by_cases h71 : i < 4544
              · exact chunk_ok 70 part70 i j (by omega) (by omega) hi hj
              · exact chunk_ok 71 part71 i j (by omega) (by omega) hi hj
        · by_cases h76 : i < 4864
          · by_cases h74 : i < 4736
            · by_cases h73 : i < 4672
              · exact chunk_ok 72 part72 i j (by omega) (by omega) hi hj
              · exact chunk_ok 73 part73 i j (by omega) (by omega) hi hj
            · by_cases h75 : i < 4800
              · exact chunk_ok 74 part74 i j (by omega) (by omega) hi hj
              · exact chunk_ok 75 part75 i j (by omega) (by omega) hi hj
          · by_cases h78 : i < 4992
            · by_cases h77 : i < 4928
              · exact chunk_ok 76 part76 i j (by omega) (by omega) hi hj
              · exact chunk_ok 77 part77 i j (by omega) (by omega) hi hj
            · by_cases h79 : i < 5056
              · exact chunk_ok 78 part78 i j (by omega) (by omega) hi hj
              · exact chunk_ok 79 part79 i j (by omega) (by omega) hi hj
      · by_cases h88 : i < 5632
        · by_cases h84 : i < 5376
          · by_cases h82 : i < 5248
            · by_cases h81 : i < 5184
              · exact chunk_ok 80 part80 i j (by omega) (by omega) hi hj
              · exact chunk_ok 81 part81 i j (by omega) (by omega) hi hj
            · by_cases h83 : i < 5312
              · exact chunk_ok 82 part82 i j (by omega) (by omega) hi hj
              · exact chunk_ok 83 part83 i j (by omega) (by omega) hi hj
          · by_cases h86 : i < 5504
            · by_cases h85 : i < 5440
              · exact chunk_ok 84 part84 i j (by omega) (by omega) hi hj
              · exact chunk_ok 85 part85 i j (by omega) (by omega) hi hj
            · by_cases h87 : i < 5568
              · exact chunk_ok 86 part86 i j (by omega) (by omega) hi hj
              · exact chunk_ok 87 part87 i j (by omega) (by omega) hi hj
        · by_cases h92 : i < 5888
          · by_cases h90 : i < 5760
            · by_cases h89 : i < 5696
              · exact chunk_ok 88 part88 i j (by omega) (by omega) hi hj
              · exact chunk_ok 89 part89 i j (by omega) (by omega) hi hj
            · by_cases h91 : i < 5824
              · exact chunk_ok 90 part90 i j (by omega) (by omega) hi hj
              · exact chunk_ok 91 part91 i j (by omega) (by omega) hi hj
          · by_cases h94 : i < 6016
            · by_cases h93 : i < 5952
              · exact chunk_ok 92 part92 i j (by omega) (by omega) hi hj
              · exact chunk_ok 93 part93 i j (by omega) (by omega) hi hj
            · by_cases h95 : i < 6080
              · exact chunk_ok 94 part94 i j (by omega) (by omega) hi hj
              · exact chunk_ok 95 part95 i j (by omega) (by omega) hi hj
    · by_cases h112 : i < 7168
      · by_cases h104 : i < 6656
        · by_cases h100 : i < 6400
          · by_cases h98 : i < 6272
            · by_cases h97 : i < 6208
              · exact chunk_ok 96 part96 i j (by omega) (by omega) hi hj
              · exact chunk_ok 97 part97 i j (by omega) (by omega) hi hj
            · by_cases h99 : i < 6336
              · exact chunk_ok 98 part98 i j (by omega) (by omega) hi hj
              · exact chunk_ok 99 part99 i j (by omega) (by omega) hi hj
          · by_cases h102 : i < 6528
            · by_cases h101 : i < 6464
              · exact chunk_ok 100 part100 i j (by omega) (by omega) hi hj
              · exact chunk_ok 101 part101 i j (by omega) (by omega) hi hj
            · by_cases h103 : i < 6592
              · exact chunk_ok 102 part102 i j (by omega) (by omega) hi hj
              · exact chunk_ok 103 part103 i j (by omega) (by omega) hi hj
        · by_cases h108 : i < 6912
          · by_cases h106 : i < 6784
            · by_cases h105 : i < 6720
              · exact chunk_ok 104 part104 i j (by omega) (by omega) hi hj
              · exact chunk_ok 105 part105 i j (by omega) (by omega) hi hj
            · by_cases h107 : i < 6848
              · exact chunk_ok 106 part106 i j (by omega) (by omega) hi hj
              · exact chunk_ok 107 part107 i j (by omega) (by omega) hi hj
          · by_cases h110 : i < 7040
            · by_cases h109 : i < 6976
              · exact chunk_ok 108 part108 i j (by omega) (by omega) hi hj
              · exact chunk_ok 109 part109 i j (by omega) (by omega) hi hj
            · by_cases h111 : i < 7104
              · exact chunk_ok 110 part110 i j (by omega) (by omega) hi hj
              · exact chunk_ok 111 part111 i j (by omega) (by omega) hi hj
      · by_cases h120 : i < 7680
        · by_cases h116 : i < 7424
          · by_cases h114 : i < 7296
            · by_cases h113 : i < 7232
              · exact chunk_ok 112 part112 i j (by omega) (by omega) hi hj
              · exact chunk_ok 113 part113 i j (by omega) (by omega) hi hj
            · by_cases h115 : i < 7360
              · exact chunk_ok 114 part114 i j (by omega) (by omega) hi hj
              · exact chunk_ok 115 part115 i j (by omega) (by omega) hi hj
          · by_cases h118 : i < 7552
            · by_cases h117 : i < 7488
              · exact chunk_ok 116 part116 i j (by omega) (by omega) hi hj
              · exact chunk_ok 117 part117 i j (by omega) (by omega) hi hj
            · by_cases h119 : i < 7616
              · exact chunk_ok 118 part118 i j (by omega) (by omega) hi hj
              · exact chunk_ok 119 part119 i j (by omega) (by omega) hi hj
        · by_cases h124 : i < 7936
          · by_cases h122 : i < 7808
            · by_cases h121 : i < 7744
              · exact chunk_ok 120 part120 i j (by omega) (by omega) hi hj
              · exact chunk_ok 121 part121 i j (by omega) (by omega) hi hj
            · by_cases h123 : i < 7872
              · exact chunk_ok 122 part122 i j (by omega) (by omega) hi hj
              · exact chunk_ok 123 part123 i j (by omega) (by omega) hi hj
          · by_cases h126 : i < 8064
            · by_cases h125 : i < 8000
              · exact chunk_ok 124 part124 i j (by omega) (by omega) hi hj
              · exact chunk_ok 125 part125 i j (by omega) (by omega) hi hj
            · by_cases h127 : i < 8128
              · exact chunk_ok 126 part126 i j (by omega) (by omega) hi hj
              · exact chunk_ok 127 part127 i j (by omega) (by omega) hi hj

end TuranK4Minus.Orbit
