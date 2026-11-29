import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5696 : scoreRows 5696 4 = true := by decide +kernel
private theorem part5700 : scoreRows 5700 4 = true := by decide +kernel
private theorem part5704 : scoreRows 5704 4 = true := by decide +kernel
private theorem part5708 : scoreRows 5708 4 = true := by decide +kernel
private theorem part5712 : scoreRows 5712 4 = true := by decide +kernel
private theorem part5716 : scoreRows 5716 4 = true := by decide +kernel
private theorem part5720 : scoreRows 5720 4 = true := by decide +kernel
private theorem part5724 : scoreRows 5724 4 = true := by decide +kernel
private theorem part5728 : scoreRows 5728 4 = true := by decide +kernel
private theorem part5732 : scoreRows 5732 4 = true := by decide +kernel
private theorem part5736 : scoreRows 5736 4 = true := by decide +kernel
private theorem part5740 : scoreRows 5740 4 = true := by decide +kernel
private theorem part5744 : scoreRows 5744 4 = true := by decide +kernel
private theorem part5748 : scoreRows 5748 4 = true := by decide +kernel
private theorem part5752 : scoreRows 5752 4 = true := by decide +kernel
private theorem part5756 : scoreRows 5756 4 = true := by decide +kernel
theorem negativeFrom5696 (i : Nat) (lo : 5696 ≤ i) (hi : i < 5760) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5728 : i < 5728
  · by_cases h5712 : i < 5712
    · by_cases h5704 : i < 5704
      · by_cases h5700 : i < 5700
        · exact scoreRows_spec part5696 i (by omega) (by omega)
        · exact scoreRows_spec part5700 i (by omega) (by omega)
      · by_cases h5708 : i < 5708
        · exact scoreRows_spec part5704 i (by omega) (by omega)
        · exact scoreRows_spec part5708 i (by omega) (by omega)
    · by_cases h5720 : i < 5720
      · by_cases h5716 : i < 5716
        · exact scoreRows_spec part5712 i (by omega) (by omega)
        · exact scoreRows_spec part5716 i (by omega) (by omega)
      · by_cases h5724 : i < 5724
        · exact scoreRows_spec part5720 i (by omega) (by omega)
        · exact scoreRows_spec part5724 i (by omega) (by omega)
  · by_cases h5744 : i < 5744
    · by_cases h5736 : i < 5736
      · by_cases h5732 : i < 5732
        · exact scoreRows_spec part5728 i (by omega) (by omega)
        · exact scoreRows_spec part5732 i (by omega) (by omega)
      · by_cases h5740 : i < 5740
        · exact scoreRows_spec part5736 i (by omega) (by omega)
        · exact scoreRows_spec part5740 i (by omega) (by omega)
    · by_cases h5752 : i < 5752
      · by_cases h5748 : i < 5748
        · exact scoreRows_spec part5744 i (by omega) (by omega)
        · exact scoreRows_spec part5748 i (by omega) (by omega)
      · by_cases h5756 : i < 5756
        · exact scoreRows_spec part5752 i (by omega) (by omega)
        · exact scoreRows_spec part5756 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
