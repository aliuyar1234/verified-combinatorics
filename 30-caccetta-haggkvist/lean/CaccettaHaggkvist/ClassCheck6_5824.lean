import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5824 : scoreRows 5824 4 = true := by decide +kernel
private theorem part5828 : scoreRows 5828 4 = true := by decide +kernel
private theorem part5832 : scoreRows 5832 4 = true := by decide +kernel
private theorem part5836 : scoreRows 5836 4 = true := by decide +kernel
private theorem part5840 : scoreRows 5840 4 = true := by decide +kernel
private theorem part5844 : scoreRows 5844 4 = true := by decide +kernel
private theorem part5848 : scoreRows 5848 4 = true := by decide +kernel
private theorem part5852 : scoreRows 5852 4 = true := by decide +kernel
private theorem part5856 : scoreRows 5856 4 = true := by decide +kernel
private theorem part5860 : scoreRows 5860 4 = true := by decide +kernel
private theorem part5864 : scoreRows 5864 4 = true := by decide +kernel
private theorem part5868 : scoreRows 5868 4 = true := by decide +kernel
private theorem part5872 : scoreRows 5872 4 = true := by decide +kernel
private theorem part5876 : scoreRows 5876 4 = true := by decide +kernel
private theorem part5880 : scoreRows 5880 4 = true := by decide +kernel
private theorem part5884 : scoreRows 5884 4 = true := by decide +kernel
theorem negativeFrom5824 (i : Nat) (lo : 5824 ≤ i) (hi : i < 5888) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5856 : i < 5856
  · by_cases h5840 : i < 5840
    · by_cases h5832 : i < 5832
      · by_cases h5828 : i < 5828
        · exact scoreRows_spec part5824 i (by omega) (by omega)
        · exact scoreRows_spec part5828 i (by omega) (by omega)
      · by_cases h5836 : i < 5836
        · exact scoreRows_spec part5832 i (by omega) (by omega)
        · exact scoreRows_spec part5836 i (by omega) (by omega)
    · by_cases h5848 : i < 5848
      · by_cases h5844 : i < 5844
        · exact scoreRows_spec part5840 i (by omega) (by omega)
        · exact scoreRows_spec part5844 i (by omega) (by omega)
      · by_cases h5852 : i < 5852
        · exact scoreRows_spec part5848 i (by omega) (by omega)
        · exact scoreRows_spec part5852 i (by omega) (by omega)
  · by_cases h5872 : i < 5872
    · by_cases h5864 : i < 5864
      · by_cases h5860 : i < 5860
        · exact scoreRows_spec part5856 i (by omega) (by omega)
        · exact scoreRows_spec part5860 i (by omega) (by omega)
      · by_cases h5868 : i < 5868
        · exact scoreRows_spec part5864 i (by omega) (by omega)
        · exact scoreRows_spec part5868 i (by omega) (by omega)
    · by_cases h5880 : i < 5880
      · by_cases h5876 : i < 5876
        · exact scoreRows_spec part5872 i (by omega) (by omega)
        · exact scoreRows_spec part5876 i (by omega) (by omega)
      · by_cases h5884 : i < 5884
        · exact scoreRows_spec part5880 i (by omega) (by omega)
        · exact scoreRows_spec part5884 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
