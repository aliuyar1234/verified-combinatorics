import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part640 : scoreRows 640 4 = true := by decide +kernel
private theorem part644 : scoreRows 644 4 = true := by decide +kernel
private theorem part648 : scoreRows 648 4 = true := by decide +kernel
private theorem part652 : scoreRows 652 4 = true := by decide +kernel
private theorem part656 : scoreRows 656 4 = true := by decide +kernel
private theorem part660 : scoreRows 660 4 = true := by decide +kernel
private theorem part664 : scoreRows 664 4 = true := by decide +kernel
private theorem part668 : scoreRows 668 4 = true := by decide +kernel
private theorem part672 : scoreRows 672 4 = true := by decide +kernel
private theorem part676 : scoreRows 676 4 = true := by decide +kernel
private theorem part680 : scoreRows 680 4 = true := by decide +kernel
private theorem part684 : scoreRows 684 4 = true := by decide +kernel
private theorem part688 : scoreRows 688 4 = true := by decide +kernel
private theorem part692 : scoreRows 692 4 = true := by decide +kernel
private theorem part696 : scoreRows 696 4 = true := by decide +kernel
private theorem part700 : scoreRows 700 4 = true := by decide +kernel
theorem negativeFrom640 (i : Nat) (lo : 640 ≤ i) (hi : i < 704) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h672 : i < 672
  · by_cases h656 : i < 656
    · by_cases h648 : i < 648
      · by_cases h644 : i < 644
        · exact scoreRows_spec part640 i (by omega) (by omega)
        · exact scoreRows_spec part644 i (by omega) (by omega)
      · by_cases h652 : i < 652
        · exact scoreRows_spec part648 i (by omega) (by omega)
        · exact scoreRows_spec part652 i (by omega) (by omega)
    · by_cases h664 : i < 664
      · by_cases h660 : i < 660
        · exact scoreRows_spec part656 i (by omega) (by omega)
        · exact scoreRows_spec part660 i (by omega) (by omega)
      · by_cases h668 : i < 668
        · exact scoreRows_spec part664 i (by omega) (by omega)
        · exact scoreRows_spec part668 i (by omega) (by omega)
  · by_cases h688 : i < 688
    · by_cases h680 : i < 680
      · by_cases h676 : i < 676
        · exact scoreRows_spec part672 i (by omega) (by omega)
        · exact scoreRows_spec part676 i (by omega) (by omega)
      · by_cases h684 : i < 684
        · exact scoreRows_spec part680 i (by omega) (by omega)
        · exact scoreRows_spec part684 i (by omega) (by omega)
    · by_cases h696 : i < 696
      · by_cases h692 : i < 692
        · exact scoreRows_spec part688 i (by omega) (by omega)
        · exact scoreRows_spec part692 i (by omega) (by omega)
      · by_cases h700 : i < 700
        · exact scoreRows_spec part696 i (by omega) (by omega)
        · exact scoreRows_spec part700 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
