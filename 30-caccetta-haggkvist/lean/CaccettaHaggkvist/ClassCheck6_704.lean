import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part704 : scoreRows 704 4 = true := by decide +kernel
private theorem part708 : scoreRows 708 4 = true := by decide +kernel
private theorem part712 : scoreRows 712 4 = true := by decide +kernel
private theorem part716 : scoreRows 716 4 = true := by decide +kernel
private theorem part720 : scoreRows 720 4 = true := by decide +kernel
private theorem part724 : scoreRows 724 4 = true := by decide +kernel
private theorem part728 : scoreRows 728 4 = true := by decide +kernel
private theorem part732 : scoreRows 732 4 = true := by decide +kernel
private theorem part736 : scoreRows 736 4 = true := by decide +kernel
private theorem part740 : scoreRows 740 4 = true := by decide +kernel
private theorem part744 : scoreRows 744 4 = true := by decide +kernel
private theorem part748 : scoreRows 748 4 = true := by decide +kernel
private theorem part752 : scoreRows 752 4 = true := by decide +kernel
private theorem part756 : scoreRows 756 4 = true := by decide +kernel
private theorem part760 : scoreRows 760 4 = true := by decide +kernel
private theorem part764 : scoreRows 764 4 = true := by decide +kernel
theorem negativeFrom704 (i : Nat) (lo : 704 ≤ i) (hi : i < 768) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h736 : i < 736
  · by_cases h720 : i < 720
    · by_cases h712 : i < 712
      · by_cases h708 : i < 708
        · exact scoreRows_spec part704 i (by omega) (by omega)
        · exact scoreRows_spec part708 i (by omega) (by omega)
      · by_cases h716 : i < 716
        · exact scoreRows_spec part712 i (by omega) (by omega)
        · exact scoreRows_spec part716 i (by omega) (by omega)
    · by_cases h728 : i < 728
      · by_cases h724 : i < 724
        · exact scoreRows_spec part720 i (by omega) (by omega)
        · exact scoreRows_spec part724 i (by omega) (by omega)
      · by_cases h732 : i < 732
        · exact scoreRows_spec part728 i (by omega) (by omega)
        · exact scoreRows_spec part732 i (by omega) (by omega)
  · by_cases h752 : i < 752
    · by_cases h744 : i < 744
      · by_cases h740 : i < 740
        · exact scoreRows_spec part736 i (by omega) (by omega)
        · exact scoreRows_spec part740 i (by omega) (by omega)
      · by_cases h748 : i < 748
        · exact scoreRows_spec part744 i (by omega) (by omega)
        · exact scoreRows_spec part748 i (by omega) (by omega)
    · by_cases h760 : i < 760
      · by_cases h756 : i < 756
        · exact scoreRows_spec part752 i (by omega) (by omega)
        · exact scoreRows_spec part756 i (by omega) (by omega)
      · by_cases h764 : i < 764
        · exact scoreRows_spec part760 i (by omega) (by omega)
        · exact scoreRows_spec part764 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
