import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5760 : scoreRows 5760 4 = true := by decide +kernel
private theorem part5764 : scoreRows 5764 4 = true := by decide +kernel
private theorem part5768 : scoreRows 5768 4 = true := by decide +kernel
private theorem part5772 : scoreRows 5772 4 = true := by decide +kernel
private theorem part5776 : scoreRows 5776 4 = true := by decide +kernel
private theorem part5780 : scoreRows 5780 4 = true := by decide +kernel
private theorem part5784 : scoreRows 5784 4 = true := by decide +kernel
private theorem part5788 : scoreRows 5788 4 = true := by decide +kernel
private theorem part5792 : scoreRows 5792 4 = true := by decide +kernel
private theorem part5796 : scoreRows 5796 4 = true := by decide +kernel
private theorem part5800 : scoreRows 5800 4 = true := by decide +kernel
private theorem part5804 : scoreRows 5804 4 = true := by decide +kernel
private theorem part5808 : scoreRows 5808 4 = true := by decide +kernel
private theorem part5812 : scoreRows 5812 4 = true := by decide +kernel
private theorem part5816 : scoreRows 5816 4 = true := by decide +kernel
private theorem part5820 : scoreRows 5820 4 = true := by decide +kernel
theorem negativeFrom5760 (i : Nat) (lo : 5760 ≤ i) (hi : i < 5824) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5792 : i < 5792
  · by_cases h5776 : i < 5776
    · by_cases h5768 : i < 5768
      · by_cases h5764 : i < 5764
        · exact scoreRows_spec part5760 i (by omega) (by omega)
        · exact scoreRows_spec part5764 i (by omega) (by omega)
      · by_cases h5772 : i < 5772
        · exact scoreRows_spec part5768 i (by omega) (by omega)
        · exact scoreRows_spec part5772 i (by omega) (by omega)
    · by_cases h5784 : i < 5784
      · by_cases h5780 : i < 5780
        · exact scoreRows_spec part5776 i (by omega) (by omega)
        · exact scoreRows_spec part5780 i (by omega) (by omega)
      · by_cases h5788 : i < 5788
        · exact scoreRows_spec part5784 i (by omega) (by omega)
        · exact scoreRows_spec part5788 i (by omega) (by omega)
  · by_cases h5808 : i < 5808
    · by_cases h5800 : i < 5800
      · by_cases h5796 : i < 5796
        · exact scoreRows_spec part5792 i (by omega) (by omega)
        · exact scoreRows_spec part5796 i (by omega) (by omega)
      · by_cases h5804 : i < 5804
        · exact scoreRows_spec part5800 i (by omega) (by omega)
        · exact scoreRows_spec part5804 i (by omega) (by omega)
    · by_cases h5816 : i < 5816
      · by_cases h5812 : i < 5812
        · exact scoreRows_spec part5808 i (by omega) (by omega)
        · exact scoreRows_spec part5812 i (by omega) (by omega)
      · by_cases h5820 : i < 5820
        · exact scoreRows_spec part5816 i (by omega) (by omega)
        · exact scoreRows_spec part5820 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
