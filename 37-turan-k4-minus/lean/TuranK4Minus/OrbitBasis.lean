import TuranK4Minus.OrbitCheck
import TuranK4Minus.PackedPermutation
import TuranK4Minus.ScoreCheck

namespace TuranK4Minus.Orbit
open PackedPermutation (middle radix place apply_kernel)
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

def atVertex (p v : Nat) := (vertexMaps p >>> (3*v)) &&& 7
def a (i : Nat) := (0x11a21a211040688441011040200 >>> (3*i)) &&& 7
def b (i : Nat) := (0x16db6491b6919246da45b691489 >>> (3*i)) &&& 7
def c (i : Nat) := (0x1b6db6db6db6b6db6db649246da >>> (3*i)) &&& 7
def indexOf (bits : Nat) := (0x8e38e38e38e38e38e38e38e28e38e38e38e18e38e08df7a38e38e38e38dd8e38dc8db6a38e38d98d85e38d65635238e38e38e38e38d38e38d28d14238e38cf8ce3638cc2e32a38e38e38c98c81e38c61631238e38c30a30638e30238e38e38e3 >>> (6*bits)) &&& 63
def targetEdge (p i : Nat) := indexOf ((1 <<< atVertex p (a i)) |||
  (1 <<< atVertex p (b i)) ||| (1 <<< atVertex p (c i)))

def unit (i : Nat) := 1 <<< (41*i)

def checkBasis (p : Nat) := (List.range 35).all fun i =>
  let v := kernels p * unit i
  let t := targetEdge p i
  decide (t < 35) && (middle v == (1 <<< t)) && decide (v % place ≤ (place-1)/35)

def edgeIndices (h : Nat) := (List.range 35).filter (fun i => h.testBit i)
def checkHost (i : Nat) := (expanded i == ((edgeIndices (host i)).map unit).sum) &&
  (host i == ScoreTable.field i 0)

def checkVertices (p : Nat) :=
  decide (((List.range 7).map (atVertex p)).Perm (List.range 7)) &&
  decide (((List.range 35).map (targetEdge p)).Perm (List.range 35))

def checkBasisBatch (k : Nat) := (List.range (min 64 (5040-64*k))).all (fun j => checkBasis (64*k+j))
private theorem checkBasis0 : checkBasisBatch 0 = true := by decide +kernel
private theorem checkBasis1 : checkBasisBatch 1 = true := by decide +kernel
private theorem checkBasis2 : checkBasisBatch 2 = true := by decide +kernel
private theorem checkBasis3 : checkBasisBatch 3 = true := by decide +kernel
private theorem checkBasis4 : checkBasisBatch 4 = true := by decide +kernel
private theorem checkBasis5 : checkBasisBatch 5 = true := by decide +kernel
private theorem checkBasis6 : checkBasisBatch 6 = true := by decide +kernel
private theorem checkBasis7 : checkBasisBatch 7 = true := by decide +kernel
private theorem checkBasis8 : checkBasisBatch 8 = true := by decide +kernel
private theorem checkBasis9 : checkBasisBatch 9 = true := by decide +kernel
private theorem checkBasis10 : checkBasisBatch 10 = true := by decide +kernel
private theorem checkBasis11 : checkBasisBatch 11 = true := by decide +kernel
private theorem checkBasis12 : checkBasisBatch 12 = true := by decide +kernel
private theorem checkBasis13 : checkBasisBatch 13 = true := by decide +kernel
private theorem checkBasis14 : checkBasisBatch 14 = true := by decide +kernel
private theorem checkBasis15 : checkBasisBatch 15 = true := by decide +kernel
private theorem checkBasis16 : checkBasisBatch 16 = true := by decide +kernel
private theorem checkBasis17 : checkBasisBatch 17 = true := by decide +kernel
private theorem checkBasis18 : checkBasisBatch 18 = true := by decide +kernel
private theorem checkBasis19 : checkBasisBatch 19 = true := by decide +kernel
private theorem checkBasis20 : checkBasisBatch 20 = true := by decide +kernel
private theorem checkBasis21 : checkBasisBatch 21 = true := by decide +kernel
private theorem checkBasis22 : checkBasisBatch 22 = true := by decide +kernel
private theorem checkBasis23 : checkBasisBatch 23 = true := by decide +kernel
private theorem checkBasis24 : checkBasisBatch 24 = true := by decide +kernel
private theorem checkBasis25 : checkBasisBatch 25 = true := by decide +kernel
private theorem checkBasis26 : checkBasisBatch 26 = true := by decide +kernel
private theorem checkBasis27 : checkBasisBatch 27 = true := by decide +kernel
private theorem checkBasis28 : checkBasisBatch 28 = true := by decide +kernel
private theorem checkBasis29 : checkBasisBatch 29 = true := by decide +kernel
private theorem checkBasis30 : checkBasisBatch 30 = true := by decide +kernel
private theorem checkBasis31 : checkBasisBatch 31 = true := by decide +kernel
private theorem checkBasis32 : checkBasisBatch 32 = true := by decide +kernel
private theorem checkBasis33 : checkBasisBatch 33 = true := by decide +kernel
private theorem checkBasis34 : checkBasisBatch 34 = true := by decide +kernel
private theorem checkBasis35 : checkBasisBatch 35 = true := by decide +kernel
private theorem checkBasis36 : checkBasisBatch 36 = true := by decide +kernel
private theorem checkBasis37 : checkBasisBatch 37 = true := by decide +kernel
private theorem checkBasis38 : checkBasisBatch 38 = true := by decide +kernel
private theorem checkBasis39 : checkBasisBatch 39 = true := by decide +kernel
private theorem checkBasis40 : checkBasisBatch 40 = true := by decide +kernel
private theorem checkBasis41 : checkBasisBatch 41 = true := by decide +kernel
private theorem checkBasis42 : checkBasisBatch 42 = true := by decide +kernel
private theorem checkBasis43 : checkBasisBatch 43 = true := by decide +kernel
private theorem checkBasis44 : checkBasisBatch 44 = true := by decide +kernel
private theorem checkBasis45 : checkBasisBatch 45 = true := by decide +kernel
private theorem checkBasis46 : checkBasisBatch 46 = true := by decide +kernel
private theorem checkBasis47 : checkBasisBatch 47 = true := by decide +kernel
private theorem checkBasis48 : checkBasisBatch 48 = true := by decide +kernel
private theorem checkBasis49 : checkBasisBatch 49 = true := by decide +kernel
private theorem checkBasis50 : checkBasisBatch 50 = true := by decide +kernel
private theorem checkBasis51 : checkBasisBatch 51 = true := by decide +kernel
private theorem checkBasis52 : checkBasisBatch 52 = true := by decide +kernel
private theorem checkBasis53 : checkBasisBatch 53 = true := by decide +kernel
private theorem checkBasis54 : checkBasisBatch 54 = true := by decide +kernel
private theorem checkBasis55 : checkBasisBatch 55 = true := by decide +kernel
private theorem checkBasis56 : checkBasisBatch 56 = true := by decide +kernel
private theorem checkBasis57 : checkBasisBatch 57 = true := by decide +kernel
private theorem checkBasis58 : checkBasisBatch 58 = true := by decide +kernel
private theorem checkBasis59 : checkBasisBatch 59 = true := by decide +kernel
private theorem checkBasis60 : checkBasisBatch 60 = true := by decide +kernel
private theorem checkBasis61 : checkBasisBatch 61 = true := by decide +kernel
private theorem checkBasis62 : checkBasisBatch 62 = true := by decide +kernel
private theorem checkBasis63 : checkBasisBatch 63 = true := by decide +kernel
private theorem checkBasis64 : checkBasisBatch 64 = true := by decide +kernel
private theorem checkBasis65 : checkBasisBatch 65 = true := by decide +kernel
private theorem checkBasis66 : checkBasisBatch 66 = true := by decide +kernel
private theorem checkBasis67 : checkBasisBatch 67 = true := by decide +kernel
private theorem checkBasis68 : checkBasisBatch 68 = true := by decide +kernel
private theorem checkBasis69 : checkBasisBatch 69 = true := by decide +kernel
private theorem checkBasis70 : checkBasisBatch 70 = true := by decide +kernel
private theorem checkBasis71 : checkBasisBatch 71 = true := by decide +kernel
private theorem checkBasis72 : checkBasisBatch 72 = true := by decide +kernel
private theorem checkBasis73 : checkBasisBatch 73 = true := by decide +kernel
private theorem checkBasis74 : checkBasisBatch 74 = true := by decide +kernel
private theorem checkBasis75 : checkBasisBatch 75 = true := by decide +kernel
private theorem checkBasis76 : checkBasisBatch 76 = true := by decide +kernel
private theorem checkBasis77 : checkBasisBatch 77 = true := by decide +kernel
private theorem checkBasis78 : checkBasisBatch 78 = true := by decide +kernel

private theorem checkBasisBatchOk (k : Nat) (h : checkBasisBatch k = true) (i : Nat)
    (lo : 64*k ≤ i) (hi : i < 64*k+64) (bound : i < 5040) : checkBasis i = true := by
  have hj : i-64*k ∈ List.range (min 64 (5040-64*k)) := List.mem_range.mpr (by omega)
  simpa [Nat.add_sub_of_le lo] using List.all_eq_true.mp h _ hj

theorem checkBasis_ok (i : Nat) (hi : i < 5040) : checkBasis i = true := by
  by_cases h39 : i < 2496
  · by_cases h19 : i < 1216
    · by_cases h9 : i < 576
      · by_cases h4 : i < 256
        · by_cases h2 : i < 128
          · by_cases h1 : i < 64
            · exact checkBasisBatchOk 0 checkBasis0 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 1 checkBasis1 i (by omega) (by omega) hi
          · by_cases h3 : i < 192
            · exact checkBasisBatchOk 2 checkBasis2 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 3 checkBasis3 i (by omega) (by omega) hi
        · by_cases h6 : i < 384
          · by_cases h5 : i < 320
            · exact checkBasisBatchOk 4 checkBasis4 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 5 checkBasis5 i (by omega) (by omega) hi
          · by_cases h7 : i < 448
            · exact checkBasisBatchOk 6 checkBasis6 i (by omega) (by omega) hi
            · by_cases h8 : i < 512
              · exact checkBasisBatchOk 7 checkBasis7 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 8 checkBasis8 i (by omega) (by omega) hi
      · by_cases h14 : i < 896
        · by_cases h11 : i < 704
          · by_cases h10 : i < 640
            · exact checkBasisBatchOk 9 checkBasis9 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 10 checkBasis10 i (by omega) (by omega) hi
          · by_cases h12 : i < 768
            · exact checkBasisBatchOk 11 checkBasis11 i (by omega) (by omega) hi
            · by_cases h13 : i < 832
              · exact checkBasisBatchOk 12 checkBasis12 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 13 checkBasis13 i (by omega) (by omega) hi
        · by_cases h16 : i < 1024
          · by_cases h15 : i < 960
            · exact checkBasisBatchOk 14 checkBasis14 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 15 checkBasis15 i (by omega) (by omega) hi
          · by_cases h17 : i < 1088
            · exact checkBasisBatchOk 16 checkBasis16 i (by omega) (by omega) hi
            · by_cases h18 : i < 1152
              · exact checkBasisBatchOk 17 checkBasis17 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 18 checkBasis18 i (by omega) (by omega) hi
    · by_cases h29 : i < 1856
      · by_cases h24 : i < 1536
        · by_cases h21 : i < 1344
          · by_cases h20 : i < 1280
            · exact checkBasisBatchOk 19 checkBasis19 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 20 checkBasis20 i (by omega) (by omega) hi
          · by_cases h22 : i < 1408
            · exact checkBasisBatchOk 21 checkBasis21 i (by omega) (by omega) hi
            · by_cases h23 : i < 1472
              · exact checkBasisBatchOk 22 checkBasis22 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 23 checkBasis23 i (by omega) (by omega) hi
        · by_cases h26 : i < 1664
          · by_cases h25 : i < 1600
            · exact checkBasisBatchOk 24 checkBasis24 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 25 checkBasis25 i (by omega) (by omega) hi
          · by_cases h27 : i < 1728
            · exact checkBasisBatchOk 26 checkBasis26 i (by omega) (by omega) hi
            · by_cases h28 : i < 1792
              · exact checkBasisBatchOk 27 checkBasis27 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 28 checkBasis28 i (by omega) (by omega) hi
      · by_cases h34 : i < 2176
        · by_cases h31 : i < 1984
          · by_cases h30 : i < 1920
            · exact checkBasisBatchOk 29 checkBasis29 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 30 checkBasis30 i (by omega) (by omega) hi
          · by_cases h32 : i < 2048
            · exact checkBasisBatchOk 31 checkBasis31 i (by omega) (by omega) hi
            · by_cases h33 : i < 2112
              · exact checkBasisBatchOk 32 checkBasis32 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 33 checkBasis33 i (by omega) (by omega) hi
        · by_cases h36 : i < 2304
          · by_cases h35 : i < 2240
            · exact checkBasisBatchOk 34 checkBasis34 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 35 checkBasis35 i (by omega) (by omega) hi
          · by_cases h37 : i < 2368
            · exact checkBasisBatchOk 36 checkBasis36 i (by omega) (by omega) hi
            · by_cases h38 : i < 2432
              · exact checkBasisBatchOk 37 checkBasis37 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 38 checkBasis38 i (by omega) (by omega) hi
  · by_cases h59 : i < 3776
    · by_cases h49 : i < 3136
      · by_cases h44 : i < 2816
        · by_cases h41 : i < 2624
          · by_cases h40 : i < 2560
            · exact checkBasisBatchOk 39 checkBasis39 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 40 checkBasis40 i (by omega) (by omega) hi
          · by_cases h42 : i < 2688
            · exact checkBasisBatchOk 41 checkBasis41 i (by omega) (by omega) hi
            · by_cases h43 : i < 2752
              · exact checkBasisBatchOk 42 checkBasis42 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 43 checkBasis43 i (by omega) (by omega) hi
        · by_cases h46 : i < 2944
          · by_cases h45 : i < 2880
            · exact checkBasisBatchOk 44 checkBasis44 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 45 checkBasis45 i (by omega) (by omega) hi
          · by_cases h47 : i < 3008
            · exact checkBasisBatchOk 46 checkBasis46 i (by omega) (by omega) hi
            · by_cases h48 : i < 3072
              · exact checkBasisBatchOk 47 checkBasis47 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 48 checkBasis48 i (by omega) (by omega) hi
      · by_cases h54 : i < 3456
        · by_cases h51 : i < 3264
          · by_cases h50 : i < 3200
            · exact checkBasisBatchOk 49 checkBasis49 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 50 checkBasis50 i (by omega) (by omega) hi
          · by_cases h52 : i < 3328
            · exact checkBasisBatchOk 51 checkBasis51 i (by omega) (by omega) hi
            · by_cases h53 : i < 3392
              · exact checkBasisBatchOk 52 checkBasis52 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 53 checkBasis53 i (by omega) (by omega) hi
        · by_cases h56 : i < 3584
          · by_cases h55 : i < 3520
            · exact checkBasisBatchOk 54 checkBasis54 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 55 checkBasis55 i (by omega) (by omega) hi
          · by_cases h57 : i < 3648
            · exact checkBasisBatchOk 56 checkBasis56 i (by omega) (by omega) hi
            · by_cases h58 : i < 3712
              · exact checkBasisBatchOk 57 checkBasis57 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 58 checkBasis58 i (by omega) (by omega) hi
    · by_cases h69 : i < 4416
      · by_cases h64 : i < 4096
        · by_cases h61 : i < 3904
          · by_cases h60 : i < 3840
            · exact checkBasisBatchOk 59 checkBasis59 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 60 checkBasis60 i (by omega) (by omega) hi
          · by_cases h62 : i < 3968
            · exact checkBasisBatchOk 61 checkBasis61 i (by omega) (by omega) hi
            · by_cases h63 : i < 4032
              · exact checkBasisBatchOk 62 checkBasis62 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 63 checkBasis63 i (by omega) (by omega) hi
        · by_cases h66 : i < 4224
          · by_cases h65 : i < 4160
            · exact checkBasisBatchOk 64 checkBasis64 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 65 checkBasis65 i (by omega) (by omega) hi
          · by_cases h67 : i < 4288
            · exact checkBasisBatchOk 66 checkBasis66 i (by omega) (by omega) hi
            · by_cases h68 : i < 4352
              · exact checkBasisBatchOk 67 checkBasis67 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 68 checkBasis68 i (by omega) (by omega) hi
      · by_cases h74 : i < 4736
        · by_cases h71 : i < 4544
          · by_cases h70 : i < 4480
            · exact checkBasisBatchOk 69 checkBasis69 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 70 checkBasis70 i (by omega) (by omega) hi
          · by_cases h72 : i < 4608
            · exact checkBasisBatchOk 71 checkBasis71 i (by omega) (by omega) hi
            · by_cases h73 : i < 4672
              · exact checkBasisBatchOk 72 checkBasis72 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 73 checkBasis73 i (by omega) (by omega) hi
        · by_cases h76 : i < 4864
          · by_cases h75 : i < 4800
            · exact checkBasisBatchOk 74 checkBasis74 i (by omega) (by omega) hi
            · exact checkBasisBatchOk 75 checkBasis75 i (by omega) (by omega) hi
          · by_cases h77 : i < 4928
            · exact checkBasisBatchOk 76 checkBasis76 i (by omega) (by omega) hi
            · by_cases h78 : i < 4992
              · exact checkBasisBatchOk 77 checkBasis77 i (by omega) (by omega) hi
              · exact checkBasisBatchOk 78 checkBasis78 i (by omega) (by omega) hi

def checkHostBatch (k : Nat) := (List.range (min 64 (8157-64*k))).all (fun j => checkHost (64*k+j))
private theorem checkHost0 : checkHostBatch 0 = true := by decide +kernel
private theorem checkHost1 : checkHostBatch 1 = true := by decide +kernel
private theorem checkHost2 : checkHostBatch 2 = true := by decide +kernel
private theorem checkHost3 : checkHostBatch 3 = true := by decide +kernel
private theorem checkHost4 : checkHostBatch 4 = true := by decide +kernel
private theorem checkHost5 : checkHostBatch 5 = true := by decide +kernel
private theorem checkHost6 : checkHostBatch 6 = true := by decide +kernel
private theorem checkHost7 : checkHostBatch 7 = true := by decide +kernel
private theorem checkHost8 : checkHostBatch 8 = true := by decide +kernel
private theorem checkHost9 : checkHostBatch 9 = true := by decide +kernel
private theorem checkHost10 : checkHostBatch 10 = true := by decide +kernel
private theorem checkHost11 : checkHostBatch 11 = true := by decide +kernel
private theorem checkHost12 : checkHostBatch 12 = true := by decide +kernel
private theorem checkHost13 : checkHostBatch 13 = true := by decide +kernel
private theorem checkHost14 : checkHostBatch 14 = true := by decide +kernel
private theorem checkHost15 : checkHostBatch 15 = true := by decide +kernel
private theorem checkHost16 : checkHostBatch 16 = true := by decide +kernel
private theorem checkHost17 : checkHostBatch 17 = true := by decide +kernel
private theorem checkHost18 : checkHostBatch 18 = true := by decide +kernel
private theorem checkHost19 : checkHostBatch 19 = true := by decide +kernel
private theorem checkHost20 : checkHostBatch 20 = true := by decide +kernel
private theorem checkHost21 : checkHostBatch 21 = true := by decide +kernel
private theorem checkHost22 : checkHostBatch 22 = true := by decide +kernel
private theorem checkHost23 : checkHostBatch 23 = true := by decide +kernel
private theorem checkHost24 : checkHostBatch 24 = true := by decide +kernel
private theorem checkHost25 : checkHostBatch 25 = true := by decide +kernel
private theorem checkHost26 : checkHostBatch 26 = true := by decide +kernel
private theorem checkHost27 : checkHostBatch 27 = true := by decide +kernel
private theorem checkHost28 : checkHostBatch 28 = true := by decide +kernel
private theorem checkHost29 : checkHostBatch 29 = true := by decide +kernel
private theorem checkHost30 : checkHostBatch 30 = true := by decide +kernel
private theorem checkHost31 : checkHostBatch 31 = true := by decide +kernel
private theorem checkHost32 : checkHostBatch 32 = true := by decide +kernel
private theorem checkHost33 : checkHostBatch 33 = true := by decide +kernel
private theorem checkHost34 : checkHostBatch 34 = true := by decide +kernel
private theorem checkHost35 : checkHostBatch 35 = true := by decide +kernel
private theorem checkHost36 : checkHostBatch 36 = true := by decide +kernel
private theorem checkHost37 : checkHostBatch 37 = true := by decide +kernel
private theorem checkHost38 : checkHostBatch 38 = true := by decide +kernel
private theorem checkHost39 : checkHostBatch 39 = true := by decide +kernel
private theorem checkHost40 : checkHostBatch 40 = true := by decide +kernel
private theorem checkHost41 : checkHostBatch 41 = true := by decide +kernel
private theorem checkHost42 : checkHostBatch 42 = true := by decide +kernel
private theorem checkHost43 : checkHostBatch 43 = true := by decide +kernel
private theorem checkHost44 : checkHostBatch 44 = true := by decide +kernel
private theorem checkHost45 : checkHostBatch 45 = true := by decide +kernel
private theorem checkHost46 : checkHostBatch 46 = true := by decide +kernel
private theorem checkHost47 : checkHostBatch 47 = true := by decide +kernel
private theorem checkHost48 : checkHostBatch 48 = true := by decide +kernel
private theorem checkHost49 : checkHostBatch 49 = true := by decide +kernel
private theorem checkHost50 : checkHostBatch 50 = true := by decide +kernel
private theorem checkHost51 : checkHostBatch 51 = true := by decide +kernel
private theorem checkHost52 : checkHostBatch 52 = true := by decide +kernel
private theorem checkHost53 : checkHostBatch 53 = true := by decide +kernel
private theorem checkHost54 : checkHostBatch 54 = true := by decide +kernel
private theorem checkHost55 : checkHostBatch 55 = true := by decide +kernel
private theorem checkHost56 : checkHostBatch 56 = true := by decide +kernel
private theorem checkHost57 : checkHostBatch 57 = true := by decide +kernel
private theorem checkHost58 : checkHostBatch 58 = true := by decide +kernel
private theorem checkHost59 : checkHostBatch 59 = true := by decide +kernel
private theorem checkHost60 : checkHostBatch 60 = true := by decide +kernel
private theorem checkHost61 : checkHostBatch 61 = true := by decide +kernel
private theorem checkHost62 : checkHostBatch 62 = true := by decide +kernel
private theorem checkHost63 : checkHostBatch 63 = true := by decide +kernel
private theorem checkHost64 : checkHostBatch 64 = true := by decide +kernel
private theorem checkHost65 : checkHostBatch 65 = true := by decide +kernel
private theorem checkHost66 : checkHostBatch 66 = true := by decide +kernel
private theorem checkHost67 : checkHostBatch 67 = true := by decide +kernel
private theorem checkHost68 : checkHostBatch 68 = true := by decide +kernel
private theorem checkHost69 : checkHostBatch 69 = true := by decide +kernel
private theorem checkHost70 : checkHostBatch 70 = true := by decide +kernel
private theorem checkHost71 : checkHostBatch 71 = true := by decide +kernel
private theorem checkHost72 : checkHostBatch 72 = true := by decide +kernel
private theorem checkHost73 : checkHostBatch 73 = true := by decide +kernel
private theorem checkHost74 : checkHostBatch 74 = true := by decide +kernel
private theorem checkHost75 : checkHostBatch 75 = true := by decide +kernel
private theorem checkHost76 : checkHostBatch 76 = true := by decide +kernel
private theorem checkHost77 : checkHostBatch 77 = true := by decide +kernel
private theorem checkHost78 : checkHostBatch 78 = true := by decide +kernel
private theorem checkHost79 : checkHostBatch 79 = true := by decide +kernel
private theorem checkHost80 : checkHostBatch 80 = true := by decide +kernel
private theorem checkHost81 : checkHostBatch 81 = true := by decide +kernel
private theorem checkHost82 : checkHostBatch 82 = true := by decide +kernel
private theorem checkHost83 : checkHostBatch 83 = true := by decide +kernel
private theorem checkHost84 : checkHostBatch 84 = true := by decide +kernel
private theorem checkHost85 : checkHostBatch 85 = true := by decide +kernel
private theorem checkHost86 : checkHostBatch 86 = true := by decide +kernel
private theorem checkHost87 : checkHostBatch 87 = true := by decide +kernel
private theorem checkHost88 : checkHostBatch 88 = true := by decide +kernel
private theorem checkHost89 : checkHostBatch 89 = true := by decide +kernel
private theorem checkHost90 : checkHostBatch 90 = true := by decide +kernel
private theorem checkHost91 : checkHostBatch 91 = true := by decide +kernel
private theorem checkHost92 : checkHostBatch 92 = true := by decide +kernel
private theorem checkHost93 : checkHostBatch 93 = true := by decide +kernel
private theorem checkHost94 : checkHostBatch 94 = true := by decide +kernel
private theorem checkHost95 : checkHostBatch 95 = true := by decide +kernel
private theorem checkHost96 : checkHostBatch 96 = true := by decide +kernel
private theorem checkHost97 : checkHostBatch 97 = true := by decide +kernel
private theorem checkHost98 : checkHostBatch 98 = true := by decide +kernel
private theorem checkHost99 : checkHostBatch 99 = true := by decide +kernel
private theorem checkHost100 : checkHostBatch 100 = true := by decide +kernel
private theorem checkHost101 : checkHostBatch 101 = true := by decide +kernel
private theorem checkHost102 : checkHostBatch 102 = true := by decide +kernel
private theorem checkHost103 : checkHostBatch 103 = true := by decide +kernel
private theorem checkHost104 : checkHostBatch 104 = true := by decide +kernel
private theorem checkHost105 : checkHostBatch 105 = true := by decide +kernel
private theorem checkHost106 : checkHostBatch 106 = true := by decide +kernel
private theorem checkHost107 : checkHostBatch 107 = true := by decide +kernel
private theorem checkHost108 : checkHostBatch 108 = true := by decide +kernel
private theorem checkHost109 : checkHostBatch 109 = true := by decide +kernel
private theorem checkHost110 : checkHostBatch 110 = true := by decide +kernel
private theorem checkHost111 : checkHostBatch 111 = true := by decide +kernel
private theorem checkHost112 : checkHostBatch 112 = true := by decide +kernel
private theorem checkHost113 : checkHostBatch 113 = true := by decide +kernel
private theorem checkHost114 : checkHostBatch 114 = true := by decide +kernel
private theorem checkHost115 : checkHostBatch 115 = true := by decide +kernel
private theorem checkHost116 : checkHostBatch 116 = true := by decide +kernel
private theorem checkHost117 : checkHostBatch 117 = true := by decide +kernel
private theorem checkHost118 : checkHostBatch 118 = true := by decide +kernel
private theorem checkHost119 : checkHostBatch 119 = true := by decide +kernel
private theorem checkHost120 : checkHostBatch 120 = true := by decide +kernel
private theorem checkHost121 : checkHostBatch 121 = true := by decide +kernel
private theorem checkHost122 : checkHostBatch 122 = true := by decide +kernel
private theorem checkHost123 : checkHostBatch 123 = true := by decide +kernel
private theorem checkHost124 : checkHostBatch 124 = true := by decide +kernel
private theorem checkHost125 : checkHostBatch 125 = true := by decide +kernel
private theorem checkHost126 : checkHostBatch 126 = true := by decide +kernel
private theorem checkHost127 : checkHostBatch 127 = true := by decide +kernel

private theorem checkHostBatchOk (k : Nat) (h : checkHostBatch k = true) (i : Nat)
    (lo : 64*k ≤ i) (hi : i < 64*k+64) (bound : i < 8157) : checkHost i = true := by
  have hj : i-64*k ∈ List.range (min 64 (8157-64*k)) := List.mem_range.mpr (by omega)
  simpa [Nat.add_sub_of_le lo] using List.all_eq_true.mp h _ hj

theorem checkHost_ok (i : Nat) (hi : i < 8157) : checkHost i = true := by
  by_cases h64 : i < 4096
  · by_cases h32 : i < 2048
    · by_cases h16 : i < 1024
      · by_cases h8 : i < 512
        · by_cases h4 : i < 256
          · by_cases h2 : i < 128
            · by_cases h1 : i < 64
              · exact checkHostBatchOk 0 checkHost0 i (by omega) (by omega) hi
              · exact checkHostBatchOk 1 checkHost1 i (by omega) (by omega) hi
            · by_cases h3 : i < 192
              · exact checkHostBatchOk 2 checkHost2 i (by omega) (by omega) hi
              · exact checkHostBatchOk 3 checkHost3 i (by omega) (by omega) hi
          · by_cases h6 : i < 384
            · by_cases h5 : i < 320
              · exact checkHostBatchOk 4 checkHost4 i (by omega) (by omega) hi
              · exact checkHostBatchOk 5 checkHost5 i (by omega) (by omega) hi
            · by_cases h7 : i < 448
              · exact checkHostBatchOk 6 checkHost6 i (by omega) (by omega) hi
              · exact checkHostBatchOk 7 checkHost7 i (by omega) (by omega) hi
        · by_cases h12 : i < 768
          · by_cases h10 : i < 640
            · by_cases h9 : i < 576
              · exact checkHostBatchOk 8 checkHost8 i (by omega) (by omega) hi
              · exact checkHostBatchOk 9 checkHost9 i (by omega) (by omega) hi
            · by_cases h11 : i < 704
              · exact checkHostBatchOk 10 checkHost10 i (by omega) (by omega) hi
              · exact checkHostBatchOk 11 checkHost11 i (by omega) (by omega) hi
          · by_cases h14 : i < 896
            · by_cases h13 : i < 832
              · exact checkHostBatchOk 12 checkHost12 i (by omega) (by omega) hi
              · exact checkHostBatchOk 13 checkHost13 i (by omega) (by omega) hi
            · by_cases h15 : i < 960
              · exact checkHostBatchOk 14 checkHost14 i (by omega) (by omega) hi
              · exact checkHostBatchOk 15 checkHost15 i (by omega) (by omega) hi
      · by_cases h24 : i < 1536
        · by_cases h20 : i < 1280
          · by_cases h18 : i < 1152
            · by_cases h17 : i < 1088
              · exact checkHostBatchOk 16 checkHost16 i (by omega) (by omega) hi
              · exact checkHostBatchOk 17 checkHost17 i (by omega) (by omega) hi
            · by_cases h19 : i < 1216
              · exact checkHostBatchOk 18 checkHost18 i (by omega) (by omega) hi
              · exact checkHostBatchOk 19 checkHost19 i (by omega) (by omega) hi
          · by_cases h22 : i < 1408
            · by_cases h21 : i < 1344
              · exact checkHostBatchOk 20 checkHost20 i (by omega) (by omega) hi
              · exact checkHostBatchOk 21 checkHost21 i (by omega) (by omega) hi
            · by_cases h23 : i < 1472
              · exact checkHostBatchOk 22 checkHost22 i (by omega) (by omega) hi
              · exact checkHostBatchOk 23 checkHost23 i (by omega) (by omega) hi
        · by_cases h28 : i < 1792
          · by_cases h26 : i < 1664
            · by_cases h25 : i < 1600
              · exact checkHostBatchOk 24 checkHost24 i (by omega) (by omega) hi
              · exact checkHostBatchOk 25 checkHost25 i (by omega) (by omega) hi
            · by_cases h27 : i < 1728
              · exact checkHostBatchOk 26 checkHost26 i (by omega) (by omega) hi
              · exact checkHostBatchOk 27 checkHost27 i (by omega) (by omega) hi
          · by_cases h30 : i < 1920
            · by_cases h29 : i < 1856
              · exact checkHostBatchOk 28 checkHost28 i (by omega) (by omega) hi
              · exact checkHostBatchOk 29 checkHost29 i (by omega) (by omega) hi
            · by_cases h31 : i < 1984
              · exact checkHostBatchOk 30 checkHost30 i (by omega) (by omega) hi
              · exact checkHostBatchOk 31 checkHost31 i (by omega) (by omega) hi
    · by_cases h48 : i < 3072
      · by_cases h40 : i < 2560
        · by_cases h36 : i < 2304
          · by_cases h34 : i < 2176
            · by_cases h33 : i < 2112
              · exact checkHostBatchOk 32 checkHost32 i (by omega) (by omega) hi
              · exact checkHostBatchOk 33 checkHost33 i (by omega) (by omega) hi
            · by_cases h35 : i < 2240
              · exact checkHostBatchOk 34 checkHost34 i (by omega) (by omega) hi
              · exact checkHostBatchOk 35 checkHost35 i (by omega) (by omega) hi
          · by_cases h38 : i < 2432
            · by_cases h37 : i < 2368
              · exact checkHostBatchOk 36 checkHost36 i (by omega) (by omega) hi
              · exact checkHostBatchOk 37 checkHost37 i (by omega) (by omega) hi
            · by_cases h39 : i < 2496
              · exact checkHostBatchOk 38 checkHost38 i (by omega) (by omega) hi
              · exact checkHostBatchOk 39 checkHost39 i (by omega) (by omega) hi
        · by_cases h44 : i < 2816
          · by_cases h42 : i < 2688
            · by_cases h41 : i < 2624
              · exact checkHostBatchOk 40 checkHost40 i (by omega) (by omega) hi
              · exact checkHostBatchOk 41 checkHost41 i (by omega) (by omega) hi
            · by_cases h43 : i < 2752
              · exact checkHostBatchOk 42 checkHost42 i (by omega) (by omega) hi
              · exact checkHostBatchOk 43 checkHost43 i (by omega) (by omega) hi
          · by_cases h46 : i < 2944
            · by_cases h45 : i < 2880
              · exact checkHostBatchOk 44 checkHost44 i (by omega) (by omega) hi
              · exact checkHostBatchOk 45 checkHost45 i (by omega) (by omega) hi
            · by_cases h47 : i < 3008
              · exact checkHostBatchOk 46 checkHost46 i (by omega) (by omega) hi
              · exact checkHostBatchOk 47 checkHost47 i (by omega) (by omega) hi
      · by_cases h56 : i < 3584
        · by_cases h52 : i < 3328
          · by_cases h50 : i < 3200
            · by_cases h49 : i < 3136
              · exact checkHostBatchOk 48 checkHost48 i (by omega) (by omega) hi
              · exact checkHostBatchOk 49 checkHost49 i (by omega) (by omega) hi
            · by_cases h51 : i < 3264
              · exact checkHostBatchOk 50 checkHost50 i (by omega) (by omega) hi
              · exact checkHostBatchOk 51 checkHost51 i (by omega) (by omega) hi
          · by_cases h54 : i < 3456
            · by_cases h53 : i < 3392
              · exact checkHostBatchOk 52 checkHost52 i (by omega) (by omega) hi
              · exact checkHostBatchOk 53 checkHost53 i (by omega) (by omega) hi
            · by_cases h55 : i < 3520
              · exact checkHostBatchOk 54 checkHost54 i (by omega) (by omega) hi
              · exact checkHostBatchOk 55 checkHost55 i (by omega) (by omega) hi
        · by_cases h60 : i < 3840
          · by_cases h58 : i < 3712
            · by_cases h57 : i < 3648
              · exact checkHostBatchOk 56 checkHost56 i (by omega) (by omega) hi
              · exact checkHostBatchOk 57 checkHost57 i (by omega) (by omega) hi
            · by_cases h59 : i < 3776
              · exact checkHostBatchOk 58 checkHost58 i (by omega) (by omega) hi
              · exact checkHostBatchOk 59 checkHost59 i (by omega) (by omega) hi
          · by_cases h62 : i < 3968
            · by_cases h61 : i < 3904
              · exact checkHostBatchOk 60 checkHost60 i (by omega) (by omega) hi
              · exact checkHostBatchOk 61 checkHost61 i (by omega) (by omega) hi
            · by_cases h63 : i < 4032
              · exact checkHostBatchOk 62 checkHost62 i (by omega) (by omega) hi
              · exact checkHostBatchOk 63 checkHost63 i (by omega) (by omega) hi
  · by_cases h96 : i < 6144
    · by_cases h80 : i < 5120
      · by_cases h72 : i < 4608
        · by_cases h68 : i < 4352
          · by_cases h66 : i < 4224
            · by_cases h65 : i < 4160
              · exact checkHostBatchOk 64 checkHost64 i (by omega) (by omega) hi
              · exact checkHostBatchOk 65 checkHost65 i (by omega) (by omega) hi
            · by_cases h67 : i < 4288
              · exact checkHostBatchOk 66 checkHost66 i (by omega) (by omega) hi
              · exact checkHostBatchOk 67 checkHost67 i (by omega) (by omega) hi
          · by_cases h70 : i < 4480
            · by_cases h69 : i < 4416
              · exact checkHostBatchOk 68 checkHost68 i (by omega) (by omega) hi
              · exact checkHostBatchOk 69 checkHost69 i (by omega) (by omega) hi
            · by_cases h71 : i < 4544
              · exact checkHostBatchOk 70 checkHost70 i (by omega) (by omega) hi
              · exact checkHostBatchOk 71 checkHost71 i (by omega) (by omega) hi
        · by_cases h76 : i < 4864
          · by_cases h74 : i < 4736
            · by_cases h73 : i < 4672
              · exact checkHostBatchOk 72 checkHost72 i (by omega) (by omega) hi
              · exact checkHostBatchOk 73 checkHost73 i (by omega) (by omega) hi
            · by_cases h75 : i < 4800
              · exact checkHostBatchOk 74 checkHost74 i (by omega) (by omega) hi
              · exact checkHostBatchOk 75 checkHost75 i (by omega) (by omega) hi
          · by_cases h78 : i < 4992
            · by_cases h77 : i < 4928
              · exact checkHostBatchOk 76 checkHost76 i (by omega) (by omega) hi
              · exact checkHostBatchOk 77 checkHost77 i (by omega) (by omega) hi
            · by_cases h79 : i < 5056
              · exact checkHostBatchOk 78 checkHost78 i (by omega) (by omega) hi
              · exact checkHostBatchOk 79 checkHost79 i (by omega) (by omega) hi
      · by_cases h88 : i < 5632
        · by_cases h84 : i < 5376
          · by_cases h82 : i < 5248
            · by_cases h81 : i < 5184
              · exact checkHostBatchOk 80 checkHost80 i (by omega) (by omega) hi
              · exact checkHostBatchOk 81 checkHost81 i (by omega) (by omega) hi
            · by_cases h83 : i < 5312
              · exact checkHostBatchOk 82 checkHost82 i (by omega) (by omega) hi
              · exact checkHostBatchOk 83 checkHost83 i (by omega) (by omega) hi
          · by_cases h86 : i < 5504
            · by_cases h85 : i < 5440
              · exact checkHostBatchOk 84 checkHost84 i (by omega) (by omega) hi
              · exact checkHostBatchOk 85 checkHost85 i (by omega) (by omega) hi
            · by_cases h87 : i < 5568
              · exact checkHostBatchOk 86 checkHost86 i (by omega) (by omega) hi
              · exact checkHostBatchOk 87 checkHost87 i (by omega) (by omega) hi
        · by_cases h92 : i < 5888
          · by_cases h90 : i < 5760
            · by_cases h89 : i < 5696
              · exact checkHostBatchOk 88 checkHost88 i (by omega) (by omega) hi
              · exact checkHostBatchOk 89 checkHost89 i (by omega) (by omega) hi
            · by_cases h91 : i < 5824
              · exact checkHostBatchOk 90 checkHost90 i (by omega) (by omega) hi
              · exact checkHostBatchOk 91 checkHost91 i (by omega) (by omega) hi
          · by_cases h94 : i < 6016
            · by_cases h93 : i < 5952
              · exact checkHostBatchOk 92 checkHost92 i (by omega) (by omega) hi
              · exact checkHostBatchOk 93 checkHost93 i (by omega) (by omega) hi
            · by_cases h95 : i < 6080
              · exact checkHostBatchOk 94 checkHost94 i (by omega) (by omega) hi
              · exact checkHostBatchOk 95 checkHost95 i (by omega) (by omega) hi
    · by_cases h112 : i < 7168
      · by_cases h104 : i < 6656
        · by_cases h100 : i < 6400
          · by_cases h98 : i < 6272
            · by_cases h97 : i < 6208
              · exact checkHostBatchOk 96 checkHost96 i (by omega) (by omega) hi
              · exact checkHostBatchOk 97 checkHost97 i (by omega) (by omega) hi
            · by_cases h99 : i < 6336
              · exact checkHostBatchOk 98 checkHost98 i (by omega) (by omega) hi
              · exact checkHostBatchOk 99 checkHost99 i (by omega) (by omega) hi
          · by_cases h102 : i < 6528
            · by_cases h101 : i < 6464
              · exact checkHostBatchOk 100 checkHost100 i (by omega) (by omega) hi
              · exact checkHostBatchOk 101 checkHost101 i (by omega) (by omega) hi
            · by_cases h103 : i < 6592
              · exact checkHostBatchOk 102 checkHost102 i (by omega) (by omega) hi
              · exact checkHostBatchOk 103 checkHost103 i (by omega) (by omega) hi
        · by_cases h108 : i < 6912
          · by_cases h106 : i < 6784
            · by_cases h105 : i < 6720
              · exact checkHostBatchOk 104 checkHost104 i (by omega) (by omega) hi
              · exact checkHostBatchOk 105 checkHost105 i (by omega) (by omega) hi
            · by_cases h107 : i < 6848
              · exact checkHostBatchOk 106 checkHost106 i (by omega) (by omega) hi
              · exact checkHostBatchOk 107 checkHost107 i (by omega) (by omega) hi
          · by_cases h110 : i < 7040
            · by_cases h109 : i < 6976
              · exact checkHostBatchOk 108 checkHost108 i (by omega) (by omega) hi
              · exact checkHostBatchOk 109 checkHost109 i (by omega) (by omega) hi
            · by_cases h111 : i < 7104
              · exact checkHostBatchOk 110 checkHost110 i (by omega) (by omega) hi
              · exact checkHostBatchOk 111 checkHost111 i (by omega) (by omega) hi
      · by_cases h120 : i < 7680
        · by_cases h116 : i < 7424
          · by_cases h114 : i < 7296
            · by_cases h113 : i < 7232
              · exact checkHostBatchOk 112 checkHost112 i (by omega) (by omega) hi
              · exact checkHostBatchOk 113 checkHost113 i (by omega) (by omega) hi
            · by_cases h115 : i < 7360
              · exact checkHostBatchOk 114 checkHost114 i (by omega) (by omega) hi
              · exact checkHostBatchOk 115 checkHost115 i (by omega) (by omega) hi
          · by_cases h118 : i < 7552
            · by_cases h117 : i < 7488
              · exact checkHostBatchOk 116 checkHost116 i (by omega) (by omega) hi
              · exact checkHostBatchOk 117 checkHost117 i (by omega) (by omega) hi
            · by_cases h119 : i < 7616
              · exact checkHostBatchOk 118 checkHost118 i (by omega) (by omega) hi
              · exact checkHostBatchOk 119 checkHost119 i (by omega) (by omega) hi
        · by_cases h124 : i < 7936
          · by_cases h122 : i < 7808
            · by_cases h121 : i < 7744
              · exact checkHostBatchOk 120 checkHost120 i (by omega) (by omega) hi
              · exact checkHostBatchOk 121 checkHost121 i (by omega) (by omega) hi
            · by_cases h123 : i < 7872
              · exact checkHostBatchOk 122 checkHost122 i (by omega) (by omega) hi
              · exact checkHostBatchOk 123 checkHost123 i (by omega) (by omega) hi
          · by_cases h126 : i < 8064
            · by_cases h125 : i < 8000
              · exact checkHostBatchOk 124 checkHost124 i (by omega) (by omega) hi
              · exact checkHostBatchOk 125 checkHost125 i (by omega) (by omega) hi
            · by_cases h127 : i < 8128
              · exact checkHostBatchOk 126 checkHost126 i (by omega) (by omega) hi
              · exact checkHostBatchOk 127 checkHost127 i (by omega) (by omega) hi

def checkVerticesBatch (k : Nat) := (List.range (min 128 (5040-128*k))).all (fun j => checkVertices (128*k+j))
private theorem checkVertices0 : checkVerticesBatch 0 = true := by decide +kernel
private theorem checkVertices1 : checkVerticesBatch 1 = true := by decide +kernel
private theorem checkVertices2 : checkVerticesBatch 2 = true := by decide +kernel
private theorem checkVertices3 : checkVerticesBatch 3 = true := by decide +kernel
private theorem checkVertices4 : checkVerticesBatch 4 = true := by decide +kernel
private theorem checkVertices5 : checkVerticesBatch 5 = true := by decide +kernel
private theorem checkVertices6 : checkVerticesBatch 6 = true := by decide +kernel
private theorem checkVertices7 : checkVerticesBatch 7 = true := by decide +kernel
private theorem checkVertices8 : checkVerticesBatch 8 = true := by decide +kernel
private theorem checkVertices9 : checkVerticesBatch 9 = true := by decide +kernel
private theorem checkVertices10 : checkVerticesBatch 10 = true := by decide +kernel
private theorem checkVertices11 : checkVerticesBatch 11 = true := by decide +kernel
private theorem checkVertices12 : checkVerticesBatch 12 = true := by decide +kernel
private theorem checkVertices13 : checkVerticesBatch 13 = true := by decide +kernel
private theorem checkVertices14 : checkVerticesBatch 14 = true := by decide +kernel
private theorem checkVertices15 : checkVerticesBatch 15 = true := by decide +kernel
private theorem checkVertices16 : checkVerticesBatch 16 = true := by decide +kernel
private theorem checkVertices17 : checkVerticesBatch 17 = true := by decide +kernel
private theorem checkVertices18 : checkVerticesBatch 18 = true := by decide +kernel
private theorem checkVertices19 : checkVerticesBatch 19 = true := by decide +kernel
private theorem checkVertices20 : checkVerticesBatch 20 = true := by decide +kernel
private theorem checkVertices21 : checkVerticesBatch 21 = true := by decide +kernel
private theorem checkVertices22 : checkVerticesBatch 22 = true := by decide +kernel
private theorem checkVertices23 : checkVerticesBatch 23 = true := by decide +kernel
private theorem checkVertices24 : checkVerticesBatch 24 = true := by decide +kernel
private theorem checkVertices25 : checkVerticesBatch 25 = true := by decide +kernel
private theorem checkVertices26 : checkVerticesBatch 26 = true := by decide +kernel
private theorem checkVertices27 : checkVerticesBatch 27 = true := by decide +kernel
private theorem checkVertices28 : checkVerticesBatch 28 = true := by decide +kernel
private theorem checkVertices29 : checkVerticesBatch 29 = true := by decide +kernel
private theorem checkVertices30 : checkVerticesBatch 30 = true := by decide +kernel
private theorem checkVertices31 : checkVerticesBatch 31 = true := by decide +kernel
private theorem checkVertices32 : checkVerticesBatch 32 = true := by decide +kernel
private theorem checkVertices33 : checkVerticesBatch 33 = true := by decide +kernel
private theorem checkVertices34 : checkVerticesBatch 34 = true := by decide +kernel
private theorem checkVertices35 : checkVerticesBatch 35 = true := by decide +kernel
private theorem checkVertices36 : checkVerticesBatch 36 = true := by decide +kernel
private theorem checkVertices37 : checkVerticesBatch 37 = true := by decide +kernel
private theorem checkVertices38 : checkVerticesBatch 38 = true := by decide +kernel
private theorem checkVertices39 : checkVerticesBatch 39 = true := by decide +kernel

private theorem checkVerticesBatchOk (k : Nat) (h : checkVerticesBatch k = true) (i : Nat)
    (lo : 128*k ≤ i) (hi : i < 128*k+128) (bound : i < 5040) : checkVertices i = true := by
  have hj : i-128*k ∈ List.range (min 128 (5040-128*k)) := List.mem_range.mpr (by omega)
  simpa [Nat.add_sub_of_le lo] using List.all_eq_true.mp h _ hj

theorem checkVertices_ok (i : Nat) (hi : i < 5040) : checkVertices i = true := by
  by_cases h20 : i < 2560
  · by_cases h10 : i < 1280
    · by_cases h5 : i < 640
      · by_cases h2 : i < 256
        · by_cases h1 : i < 128
          · exact checkVerticesBatchOk 0 checkVertices0 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 1 checkVertices1 i (by omega) (by omega) hi
        · by_cases h3 : i < 384
          · exact checkVerticesBatchOk 2 checkVertices2 i (by omega) (by omega) hi
          · by_cases h4 : i < 512
            · exact checkVerticesBatchOk 3 checkVertices3 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 4 checkVertices4 i (by omega) (by omega) hi
      · by_cases h7 : i < 896
        · by_cases h6 : i < 768
          · exact checkVerticesBatchOk 5 checkVertices5 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 6 checkVertices6 i (by omega) (by omega) hi
        · by_cases h8 : i < 1024
          · exact checkVerticesBatchOk 7 checkVertices7 i (by omega) (by omega) hi
          · by_cases h9 : i < 1152
            · exact checkVerticesBatchOk 8 checkVertices8 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 9 checkVertices9 i (by omega) (by omega) hi
    · by_cases h15 : i < 1920
      · by_cases h12 : i < 1536
        · by_cases h11 : i < 1408
          · exact checkVerticesBatchOk 10 checkVertices10 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 11 checkVertices11 i (by omega) (by omega) hi
        · by_cases h13 : i < 1664
          · exact checkVerticesBatchOk 12 checkVertices12 i (by omega) (by omega) hi
          · by_cases h14 : i < 1792
            · exact checkVerticesBatchOk 13 checkVertices13 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 14 checkVertices14 i (by omega) (by omega) hi
      · by_cases h17 : i < 2176
        · by_cases h16 : i < 2048
          · exact checkVerticesBatchOk 15 checkVertices15 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 16 checkVertices16 i (by omega) (by omega) hi
        · by_cases h18 : i < 2304
          · exact checkVerticesBatchOk 17 checkVertices17 i (by omega) (by omega) hi
          · by_cases h19 : i < 2432
            · exact checkVerticesBatchOk 18 checkVertices18 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 19 checkVertices19 i (by omega) (by omega) hi
  · by_cases h30 : i < 3840
    · by_cases h25 : i < 3200
      · by_cases h22 : i < 2816
        · by_cases h21 : i < 2688
          · exact checkVerticesBatchOk 20 checkVertices20 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 21 checkVertices21 i (by omega) (by omega) hi
        · by_cases h23 : i < 2944
          · exact checkVerticesBatchOk 22 checkVertices22 i (by omega) (by omega) hi
          · by_cases h24 : i < 3072
            · exact checkVerticesBatchOk 23 checkVertices23 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 24 checkVertices24 i (by omega) (by omega) hi
      · by_cases h27 : i < 3456
        · by_cases h26 : i < 3328
          · exact checkVerticesBatchOk 25 checkVertices25 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 26 checkVertices26 i (by omega) (by omega) hi
        · by_cases h28 : i < 3584
          · exact checkVerticesBatchOk 27 checkVertices27 i (by omega) (by omega) hi
          · by_cases h29 : i < 3712
            · exact checkVerticesBatchOk 28 checkVertices28 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 29 checkVertices29 i (by omega) (by omega) hi
    · by_cases h35 : i < 4480
      · by_cases h32 : i < 4096
        · by_cases h31 : i < 3968
          · exact checkVerticesBatchOk 30 checkVertices30 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 31 checkVertices31 i (by omega) (by omega) hi
        · by_cases h33 : i < 4224
          · exact checkVerticesBatchOk 32 checkVertices32 i (by omega) (by omega) hi
          · by_cases h34 : i < 4352
            · exact checkVerticesBatchOk 33 checkVertices33 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 34 checkVertices34 i (by omega) (by omega) hi
      · by_cases h37 : i < 4736
        · by_cases h36 : i < 4608
          · exact checkVerticesBatchOk 35 checkVertices35 i (by omega) (by omega) hi
          · exact checkVerticesBatchOk 36 checkVertices36 i (by omega) (by omega) hi
        · by_cases h38 : i < 4864
          · exact checkVerticesBatchOk 37 checkVertices37 i (by omega) (by omega) hi
          · by_cases h39 : i < 4992
            · exact checkVerticesBatchOk 38 checkVertices38 i (by omega) (by omega) hi
            · exact checkVerticesBatchOk 39 checkVertices39 i (by omega) (by omega) hi


def image (p h : Nat) := ((edgeIndices h).map (fun i => 1 <<< targetEdge p i)).sum

theorem kernel_image {p i : Nat} (hp : p < 5040) (hi : i < 8157) :
    middle (expanded i * kernels p) = image p (host i) := by
  have hx := checkHost_ok i hi
  simp only [checkHost,Bool.and_eq_true,beq_iff_eq] at hx
  rw [hx.1,Nat.mul_comm]
  unfold image
  have coeff (j) (hj : j ∈ edgeIndices (host i)) := List.all_eq_true.mp (checkBasis_ok p hp) j (List.mem_filter.mp hj).1
  apply apply_kernel
  · exact Nat.le_trans (List.length_filter_le ..) (by simp)
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.1.2
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.2
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have hj' : targetEdge p j < 35 := h.1.1
    have hn : 1 <<< targetEdge p j ≤ 2^35 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hn (by decide)

end TuranK4Minus.Orbit
