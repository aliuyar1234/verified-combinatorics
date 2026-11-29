import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4800 : scoreRows 4800 4 = true := by decide +kernel
private theorem part4804 : scoreRows 4804 4 = true := by decide +kernel
private theorem part4808 : scoreRows 4808 4 = true := by decide +kernel
private theorem part4812 : scoreRows 4812 4 = true := by decide +kernel
private theorem part4816 : scoreRows 4816 4 = true := by decide +kernel
private theorem part4820 : scoreRows 4820 4 = true := by decide +kernel
private theorem part4824 : scoreRows 4824 4 = true := by decide +kernel
private theorem part4828 : scoreRows 4828 4 = true := by decide +kernel
private theorem part4832 : scoreRows 4832 4 = true := by decide +kernel
private theorem part4836 : scoreRows 4836 4 = true := by decide +kernel
private theorem part4840 : scoreRows 4840 4 = true := by decide +kernel
private theorem part4844 : scoreRows 4844 4 = true := by decide +kernel
private theorem part4848 : scoreRows 4848 4 = true := by decide +kernel
private theorem part4852 : scoreRows 4852 4 = true := by decide +kernel
private theorem part4856 : scoreRows 4856 4 = true := by decide +kernel
private theorem part4860 : scoreRows 4860 4 = true := by decide +kernel
theorem negativeFrom4800 (i : Nat) (lo : 4800 ≤ i) (hi : i < 4864) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4832 : i < 4832
  · by_cases h4816 : i < 4816
    · by_cases h4808 : i < 4808
      · by_cases h4804 : i < 4804
        · exact scoreRows_spec part4800 i (by omega) (by omega)
        · exact scoreRows_spec part4804 i (by omega) (by omega)
      · by_cases h4812 : i < 4812
        · exact scoreRows_spec part4808 i (by omega) (by omega)
        · exact scoreRows_spec part4812 i (by omega) (by omega)
    · by_cases h4824 : i < 4824
      · by_cases h4820 : i < 4820
        · exact scoreRows_spec part4816 i (by omega) (by omega)
        · exact scoreRows_spec part4820 i (by omega) (by omega)
      · by_cases h4828 : i < 4828
        · exact scoreRows_spec part4824 i (by omega) (by omega)
        · exact scoreRows_spec part4828 i (by omega) (by omega)
  · by_cases h4848 : i < 4848
    · by_cases h4840 : i < 4840
      · by_cases h4836 : i < 4836
        · exact scoreRows_spec part4832 i (by omega) (by omega)
        · exact scoreRows_spec part4836 i (by omega) (by omega)
      · by_cases h4844 : i < 4844
        · exact scoreRows_spec part4840 i (by omega) (by omega)
        · exact scoreRows_spec part4844 i (by omega) (by omega)
    · by_cases h4856 : i < 4856
      · by_cases h4852 : i < 4852
        · exact scoreRows_spec part4848 i (by omega) (by omega)
        · exact scoreRows_spec part4852 i (by omega) (by omega)
      · by_cases h4860 : i < 4860
        · exact scoreRows_spec part4856 i (by omega) (by omega)
        · exact scoreRows_spec part4860 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
