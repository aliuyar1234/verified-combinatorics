import TuranK4Minus.ScoreCheck
import TuranK4Minus.RootData

namespace TuranK4Minus.RootScores

def constant (i : Nat) := ScoreTable.signed (((batches[i / 32]!).1 >>> (64*(i%32))) % 2^64)
def slope (i : Nat) : Nat := ((batches[i / 32]!).2 >>> (64*(i%32))) % 2^64

def commonDenominator : Int := 5040 * 10^14 * (weightScale : Int)

def numerator (i : Nat) : Int :=
  (ScoreTable.field i 1 : Int) * (commonDenominator / 35) +
    ((List.range 14).map fun j => Int.ofNat weights[j]! * ScoreTable.signed (ScoreTable.field i (2+j))).sum +
    10^14 * constant i

def denominator (i : Nat) : Int := commonDenominator + 10^14 * (slope i : Int)

def check (i : Nat) := decide (100000000000*numerator i < 28688848288*denominator i)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def chunk (k : Nat) : Bool := (List.range (min 128 (8157-128*k))).all fun j => check (128*k+j)

private theorem chunk_spec (k : Nat) (h : chunk k = true) (i : Nat)
    (lo : 128*k ≤ i) (hi : i < 128*k+128) (endBound : i < 8157) : check i = true := by
  have hj : i-128*k ∈ List.range (min 128 (8157-128*k)) := List.mem_range.mpr (by omega)
  simpa [Nat.add_sub_of_le lo] using List.all_eq_true.mp h _ hj

private theorem ch0 : chunk 0 = true := by decide +kernel
private theorem ch1 : chunk 1 = true := by decide +kernel
private theorem ch2 : chunk 2 = true := by decide +kernel
private theorem ch3 : chunk 3 = true := by decide +kernel
private theorem ch4 : chunk 4 = true := by decide +kernel
private theorem ch5 : chunk 5 = true := by decide +kernel
private theorem ch6 : chunk 6 = true := by decide +kernel
private theorem ch7 : chunk 7 = true := by decide +kernel
private theorem ch8 : chunk 8 = true := by decide +kernel
private theorem ch9 : chunk 9 = true := by decide +kernel
private theorem ch10 : chunk 10 = true := by decide +kernel
private theorem ch11 : chunk 11 = true := by decide +kernel
private theorem ch12 : chunk 12 = true := by decide +kernel
private theorem ch13 : chunk 13 = true := by decide +kernel
private theorem ch14 : chunk 14 = true := by decide +kernel
private theorem ch15 : chunk 15 = true := by decide +kernel
private theorem ch16 : chunk 16 = true := by decide +kernel
private theorem ch17 : chunk 17 = true := by decide +kernel
private theorem ch18 : chunk 18 = true := by decide +kernel
private theorem ch19 : chunk 19 = true := by decide +kernel
private theorem ch20 : chunk 20 = true := by decide +kernel
private theorem ch21 : chunk 21 = true := by decide +kernel
private theorem ch22 : chunk 22 = true := by decide +kernel
private theorem ch23 : chunk 23 = true := by decide +kernel
private theorem ch24 : chunk 24 = true := by decide +kernel
private theorem ch25 : chunk 25 = true := by decide +kernel
private theorem ch26 : chunk 26 = true := by decide +kernel
private theorem ch27 : chunk 27 = true := by decide +kernel
private theorem ch28 : chunk 28 = true := by decide +kernel
private theorem ch29 : chunk 29 = true := by decide +kernel
private theorem ch30 : chunk 30 = true := by decide +kernel
private theorem ch31 : chunk 31 = true := by decide +kernel
private theorem ch32 : chunk 32 = true := by decide +kernel
private theorem ch33 : chunk 33 = true := by decide +kernel
private theorem ch34 : chunk 34 = true := by decide +kernel
private theorem ch35 : chunk 35 = true := by decide +kernel
private theorem ch36 : chunk 36 = true := by decide +kernel
private theorem ch37 : chunk 37 = true := by decide +kernel
private theorem ch38 : chunk 38 = true := by decide +kernel
private theorem ch39 : chunk 39 = true := by decide +kernel
private theorem ch40 : chunk 40 = true := by decide +kernel
private theorem ch41 : chunk 41 = true := by decide +kernel
private theorem ch42 : chunk 42 = true := by decide +kernel
private theorem ch43 : chunk 43 = true := by decide +kernel
private theorem ch44 : chunk 44 = true := by decide +kernel
private theorem ch45 : chunk 45 = true := by decide +kernel
private theorem ch46 : chunk 46 = true := by decide +kernel
private theorem ch47 : chunk 47 = true := by decide +kernel
private theorem ch48 : chunk 48 = true := by decide +kernel
private theorem ch49 : chunk 49 = true := by decide +kernel
private theorem ch50 : chunk 50 = true := by decide +kernel
private theorem ch51 : chunk 51 = true := by decide +kernel
private theorem ch52 : chunk 52 = true := by decide +kernel
private theorem ch53 : chunk 53 = true := by decide +kernel
private theorem ch54 : chunk 54 = true := by decide +kernel
private theorem ch55 : chunk 55 = true := by decide +kernel
private theorem ch56 : chunk 56 = true := by decide +kernel
private theorem ch57 : chunk 57 = true := by decide +kernel
private theorem ch58 : chunk 58 = true := by decide +kernel
private theorem ch59 : chunk 59 = true := by decide +kernel
private theorem ch60 : chunk 60 = true := by decide +kernel
private theorem ch61 : chunk 61 = true := by decide +kernel
private theorem ch62 : chunk 62 = true := by decide +kernel
private theorem ch63 : chunk 63 = true := by decide +kernel

/-- Strict negativity of every packed integer row at the stated threshold. -/
theorem checked (i : Nat) (hi : i < 8157) :
    100000000000 * numerator i < 28688848288 * denominator i := by
  apply of_decide_eq_true
  by_cases h32 : i < 4096
  · by_cases h16 : i < 2048
    · by_cases h8 : i < 1024
      · by_cases h4 : i < 512
        · by_cases h2 : i < 256
          · by_cases h1 : i < 128
            · exact chunk_spec 0 ch0 i (by omega) (by omega) hi
            · exact chunk_spec 1 ch1 i (by omega) (by omega) hi
          · by_cases h3 : i < 384
            · exact chunk_spec 2 ch2 i (by omega) (by omega) hi
            · exact chunk_spec 3 ch3 i (by omega) (by omega) hi
        · by_cases h6 : i < 768
          · by_cases h5 : i < 640
            · exact chunk_spec 4 ch4 i (by omega) (by omega) hi
            · exact chunk_spec 5 ch5 i (by omega) (by omega) hi
          · by_cases h7 : i < 896
            · exact chunk_spec 6 ch6 i (by omega) (by omega) hi
            · exact chunk_spec 7 ch7 i (by omega) (by omega) hi
      · by_cases h12 : i < 1536
        · by_cases h10 : i < 1280
          · by_cases h9 : i < 1152
            · exact chunk_spec 8 ch8 i (by omega) (by omega) hi
            · exact chunk_spec 9 ch9 i (by omega) (by omega) hi
          · by_cases h11 : i < 1408
            · exact chunk_spec 10 ch10 i (by omega) (by omega) hi
            · exact chunk_spec 11 ch11 i (by omega) (by omega) hi
        · by_cases h14 : i < 1792
          · by_cases h13 : i < 1664
            · exact chunk_spec 12 ch12 i (by omega) (by omega) hi
            · exact chunk_spec 13 ch13 i (by omega) (by omega) hi
          · by_cases h15 : i < 1920
            · exact chunk_spec 14 ch14 i (by omega) (by omega) hi
            · exact chunk_spec 15 ch15 i (by omega) (by omega) hi
    · by_cases h24 : i < 3072
      · by_cases h20 : i < 2560
        · by_cases h18 : i < 2304
          · by_cases h17 : i < 2176
            · exact chunk_spec 16 ch16 i (by omega) (by omega) hi
            · exact chunk_spec 17 ch17 i (by omega) (by omega) hi
          · by_cases h19 : i < 2432
            · exact chunk_spec 18 ch18 i (by omega) (by omega) hi
            · exact chunk_spec 19 ch19 i (by omega) (by omega) hi
        · by_cases h22 : i < 2816
          · by_cases h21 : i < 2688
            · exact chunk_spec 20 ch20 i (by omega) (by omega) hi
            · exact chunk_spec 21 ch21 i (by omega) (by omega) hi
          · by_cases h23 : i < 2944
            · exact chunk_spec 22 ch22 i (by omega) (by omega) hi
            · exact chunk_spec 23 ch23 i (by omega) (by omega) hi
      · by_cases h28 : i < 3584
        · by_cases h26 : i < 3328
          · by_cases h25 : i < 3200
            · exact chunk_spec 24 ch24 i (by omega) (by omega) hi
            · exact chunk_spec 25 ch25 i (by omega) (by omega) hi
          · by_cases h27 : i < 3456
            · exact chunk_spec 26 ch26 i (by omega) (by omega) hi
            · exact chunk_spec 27 ch27 i (by omega) (by omega) hi
        · by_cases h30 : i < 3840
          · by_cases h29 : i < 3712
            · exact chunk_spec 28 ch28 i (by omega) (by omega) hi
            · exact chunk_spec 29 ch29 i (by omega) (by omega) hi
          · by_cases h31 : i < 3968
            · exact chunk_spec 30 ch30 i (by omega) (by omega) hi
            · exact chunk_spec 31 ch31 i (by omega) (by omega) hi
  · by_cases h48 : i < 6144
    · by_cases h40 : i < 5120
      · by_cases h36 : i < 4608
        · by_cases h34 : i < 4352
          · by_cases h33 : i < 4224
            · exact chunk_spec 32 ch32 i (by omega) (by omega) hi
            · exact chunk_spec 33 ch33 i (by omega) (by omega) hi
          · by_cases h35 : i < 4480
            · exact chunk_spec 34 ch34 i (by omega) (by omega) hi
            · exact chunk_spec 35 ch35 i (by omega) (by omega) hi
        · by_cases h38 : i < 4864
          · by_cases h37 : i < 4736
            · exact chunk_spec 36 ch36 i (by omega) (by omega) hi
            · exact chunk_spec 37 ch37 i (by omega) (by omega) hi
          · by_cases h39 : i < 4992
            · exact chunk_spec 38 ch38 i (by omega) (by omega) hi
            · exact chunk_spec 39 ch39 i (by omega) (by omega) hi
      · by_cases h44 : i < 5632
        · by_cases h42 : i < 5376
          · by_cases h41 : i < 5248
            · exact chunk_spec 40 ch40 i (by omega) (by omega) hi
            · exact chunk_spec 41 ch41 i (by omega) (by omega) hi
          · by_cases h43 : i < 5504
            · exact chunk_spec 42 ch42 i (by omega) (by omega) hi
            · exact chunk_spec 43 ch43 i (by omega) (by omega) hi
        · by_cases h46 : i < 5888
          · by_cases h45 : i < 5760
            · exact chunk_spec 44 ch44 i (by omega) (by omega) hi
            · exact chunk_spec 45 ch45 i (by omega) (by omega) hi
          · by_cases h47 : i < 6016
            · exact chunk_spec 46 ch46 i (by omega) (by omega) hi
            · exact chunk_spec 47 ch47 i (by omega) (by omega) hi
    · by_cases h56 : i < 7168
      · by_cases h52 : i < 6656
        · by_cases h50 : i < 6400
          · by_cases h49 : i < 6272
            · exact chunk_spec 48 ch48 i (by omega) (by omega) hi
            · exact chunk_spec 49 ch49 i (by omega) (by omega) hi
          · by_cases h51 : i < 6528
            · exact chunk_spec 50 ch50 i (by omega) (by omega) hi
            · exact chunk_spec 51 ch51 i (by omega) (by omega) hi
        · by_cases h54 : i < 6912
          · by_cases h53 : i < 6784
            · exact chunk_spec 52 ch52 i (by omega) (by omega) hi
            · exact chunk_spec 53 ch53 i (by omega) (by omega) hi
          · by_cases h55 : i < 7040
            · exact chunk_spec 54 ch54 i (by omega) (by omega) hi
            · exact chunk_spec 55 ch55 i (by omega) (by omega) hi
      · by_cases h60 : i < 7680
        · by_cases h58 : i < 7424
          · by_cases h57 : i < 7296
            · exact chunk_spec 56 ch56 i (by omega) (by omega) hi
            · exact chunk_spec 57 ch57 i (by omega) (by omega) hi
          · by_cases h59 : i < 7552
            · exact chunk_spec 58 ch58 i (by omega) (by omega) hi
            · exact chunk_spec 59 ch59 i (by omega) (by omega) hi
        · by_cases h62 : i < 7936
          · by_cases h61 : i < 7808
            · exact chunk_spec 60 ch60 i (by omega) (by omega) hi
            · exact chunk_spec 61 ch61 i (by omega) (by omega) hi
          · by_cases h63 : i < 8064
            · exact chunk_spec 62 ch62 i (by omega) (by omega) hi
            · exact chunk_spec 63 ch63 i (by omega) (by omega) hi

end TuranK4Minus.RootScores
