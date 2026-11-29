import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2816 : scoreRows 2816 4 = true := by decide +kernel
private theorem part2820 : scoreRows 2820 4 = true := by decide +kernel
private theorem part2824 : scoreRows 2824 4 = true := by decide +kernel
private theorem part2828 : scoreRows 2828 4 = true := by decide +kernel
private theorem part2832 : scoreRows 2832 4 = true := by decide +kernel
private theorem part2836 : scoreRows 2836 4 = true := by decide +kernel
private theorem part2840 : scoreRows 2840 4 = true := by decide +kernel
private theorem part2844 : scoreRows 2844 4 = true := by decide +kernel
private theorem part2848 : scoreRows 2848 4 = true := by decide +kernel
private theorem part2852 : scoreRows 2852 4 = true := by decide +kernel
private theorem part2856 : scoreRows 2856 4 = true := by decide +kernel
private theorem part2860 : scoreRows 2860 4 = true := by decide +kernel
private theorem part2864 : scoreRows 2864 4 = true := by decide +kernel
private theorem part2868 : scoreRows 2868 4 = true := by decide +kernel
private theorem part2872 : scoreRows 2872 4 = true := by decide +kernel
private theorem part2876 : scoreRows 2876 4 = true := by decide +kernel
theorem negativeFrom2816 (i : Nat) (lo : 2816 ≤ i) (hi : i < 2880) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2848 : i < 2848
  · by_cases h2832 : i < 2832
    · by_cases h2824 : i < 2824
      · by_cases h2820 : i < 2820
        · exact scoreRows_spec part2816 i (by omega) (by omega)
        · exact scoreRows_spec part2820 i (by omega) (by omega)
      · by_cases h2828 : i < 2828
        · exact scoreRows_spec part2824 i (by omega) (by omega)
        · exact scoreRows_spec part2828 i (by omega) (by omega)
    · by_cases h2840 : i < 2840
      · by_cases h2836 : i < 2836
        · exact scoreRows_spec part2832 i (by omega) (by omega)
        · exact scoreRows_spec part2836 i (by omega) (by omega)
      · by_cases h2844 : i < 2844
        · exact scoreRows_spec part2840 i (by omega) (by omega)
        · exact scoreRows_spec part2844 i (by omega) (by omega)
  · by_cases h2864 : i < 2864
    · by_cases h2856 : i < 2856
      · by_cases h2852 : i < 2852
        · exact scoreRows_spec part2848 i (by omega) (by omega)
        · exact scoreRows_spec part2852 i (by omega) (by omega)
      · by_cases h2860 : i < 2860
        · exact scoreRows_spec part2856 i (by omega) (by omega)
        · exact scoreRows_spec part2860 i (by omega) (by omega)
    · by_cases h2872 : i < 2872
      · by_cases h2868 : i < 2868
        · exact scoreRows_spec part2864 i (by omega) (by omega)
        · exact scoreRows_spec part2868 i (by omega) (by omega)
      · by_cases h2876 : i < 2876
        · exact scoreRows_spec part2872 i (by omega) (by omega)
        · exact scoreRows_spec part2876 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
