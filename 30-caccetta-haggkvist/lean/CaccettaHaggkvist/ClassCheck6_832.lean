import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part832 : scoreRows 832 4 = true := by decide +kernel
private theorem part836 : scoreRows 836 4 = true := by decide +kernel
private theorem part840 : scoreRows 840 4 = true := by decide +kernel
private theorem part844 : scoreRows 844 4 = true := by decide +kernel
private theorem part848 : scoreRows 848 4 = true := by decide +kernel
private theorem part852 : scoreRows 852 4 = true := by decide +kernel
private theorem part856 : scoreRows 856 4 = true := by decide +kernel
private theorem part860 : scoreRows 860 4 = true := by decide +kernel
private theorem part864 : scoreRows 864 4 = true := by decide +kernel
private theorem part868 : scoreRows 868 4 = true := by decide +kernel
private theorem part872 : scoreRows 872 4 = true := by decide +kernel
private theorem part876 : scoreRows 876 4 = true := by decide +kernel
private theorem part880 : scoreRows 880 4 = true := by decide +kernel
private theorem part884 : scoreRows 884 4 = true := by decide +kernel
private theorem part888 : scoreRows 888 4 = true := by decide +kernel
private theorem part892 : scoreRows 892 4 = true := by decide +kernel
theorem negativeFrom832 (i : Nat) (lo : 832 ≤ i) (hi : i < 896) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h864 : i < 864
  · by_cases h848 : i < 848
    · by_cases h840 : i < 840
      · by_cases h836 : i < 836
        · exact scoreRows_spec part832 i (by omega) (by omega)
        · exact scoreRows_spec part836 i (by omega) (by omega)
      · by_cases h844 : i < 844
        · exact scoreRows_spec part840 i (by omega) (by omega)
        · exact scoreRows_spec part844 i (by omega) (by omega)
    · by_cases h856 : i < 856
      · by_cases h852 : i < 852
        · exact scoreRows_spec part848 i (by omega) (by omega)
        · exact scoreRows_spec part852 i (by omega) (by omega)
      · by_cases h860 : i < 860
        · exact scoreRows_spec part856 i (by omega) (by omega)
        · exact scoreRows_spec part860 i (by omega) (by omega)
  · by_cases h880 : i < 880
    · by_cases h872 : i < 872
      · by_cases h868 : i < 868
        · exact scoreRows_spec part864 i (by omega) (by omega)
        · exact scoreRows_spec part868 i (by omega) (by omega)
      · by_cases h876 : i < 876
        · exact scoreRows_spec part872 i (by omega) (by omega)
        · exact scoreRows_spec part876 i (by omega) (by omega)
    · by_cases h888 : i < 888
      · by_cases h884 : i < 884
        · exact scoreRows_spec part880 i (by omega) (by omega)
        · exact scoreRows_spec part884 i (by omega) (by omega)
      · by_cases h892 : i < 892
        · exact scoreRows_spec part888 i (by omega) (by omega)
        · exact scoreRows_spec part892 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
