import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5632 : scoreRows 5632 4 = true := by decide +kernel
private theorem part5636 : scoreRows 5636 4 = true := by decide +kernel
private theorem part5640 : scoreRows 5640 4 = true := by decide +kernel
private theorem part5644 : scoreRows 5644 4 = true := by decide +kernel
private theorem part5648 : scoreRows 5648 4 = true := by decide +kernel
private theorem part5652 : scoreRows 5652 4 = true := by decide +kernel
private theorem part5656 : scoreRows 5656 4 = true := by decide +kernel
private theorem part5660 : scoreRows 5660 4 = true := by decide +kernel
private theorem part5664 : scoreRows 5664 4 = true := by decide +kernel
private theorem part5668 : scoreRows 5668 4 = true := by decide +kernel
private theorem part5672 : scoreRows 5672 4 = true := by decide +kernel
private theorem part5676 : scoreRows 5676 4 = true := by decide +kernel
private theorem part5680 : scoreRows 5680 4 = true := by decide +kernel
private theorem part5684 : scoreRows 5684 4 = true := by decide +kernel
private theorem part5688 : scoreRows 5688 4 = true := by decide +kernel
private theorem part5692 : scoreRows 5692 4 = true := by decide +kernel
theorem negativeFrom5632 (i : Nat) (lo : 5632 ≤ i) (hi : i < 5696) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5664 : i < 5664
  · by_cases h5648 : i < 5648
    · by_cases h5640 : i < 5640
      · by_cases h5636 : i < 5636
        · exact scoreRows_spec part5632 i (by omega) (by omega)
        · exact scoreRows_spec part5636 i (by omega) (by omega)
      · by_cases h5644 : i < 5644
        · exact scoreRows_spec part5640 i (by omega) (by omega)
        · exact scoreRows_spec part5644 i (by omega) (by omega)
    · by_cases h5656 : i < 5656
      · by_cases h5652 : i < 5652
        · exact scoreRows_spec part5648 i (by omega) (by omega)
        · exact scoreRows_spec part5652 i (by omega) (by omega)
      · by_cases h5660 : i < 5660
        · exact scoreRows_spec part5656 i (by omega) (by omega)
        · exact scoreRows_spec part5660 i (by omega) (by omega)
  · by_cases h5680 : i < 5680
    · by_cases h5672 : i < 5672
      · by_cases h5668 : i < 5668
        · exact scoreRows_spec part5664 i (by omega) (by omega)
        · exact scoreRows_spec part5668 i (by omega) (by omega)
      · by_cases h5676 : i < 5676
        · exact scoreRows_spec part5672 i (by omega) (by omega)
        · exact scoreRows_spec part5676 i (by omega) (by omega)
    · by_cases h5688 : i < 5688
      · by_cases h5684 : i < 5684
        · exact scoreRows_spec part5680 i (by omega) (by omega)
        · exact scoreRows_spec part5684 i (by omega) (by omega)
      · by_cases h5692 : i < 5692
        · exact scoreRows_spec part5688 i (by omega) (by omega)
        · exact scoreRows_spec part5692 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
