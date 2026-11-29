import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4672 : scoreRows 4672 4 = true := by decide +kernel
private theorem part4676 : scoreRows 4676 4 = true := by decide +kernel
private theorem part4680 : scoreRows 4680 4 = true := by decide +kernel
private theorem part4684 : scoreRows 4684 4 = true := by decide +kernel
private theorem part4688 : scoreRows 4688 4 = true := by decide +kernel
private theorem part4692 : scoreRows 4692 4 = true := by decide +kernel
private theorem part4696 : scoreRows 4696 4 = true := by decide +kernel
private theorem part4700 : scoreRows 4700 4 = true := by decide +kernel
private theorem part4704 : scoreRows 4704 4 = true := by decide +kernel
private theorem part4708 : scoreRows 4708 4 = true := by decide +kernel
private theorem part4712 : scoreRows 4712 4 = true := by decide +kernel
private theorem part4716 : scoreRows 4716 4 = true := by decide +kernel
private theorem part4720 : scoreRows 4720 4 = true := by decide +kernel
private theorem part4724 : scoreRows 4724 4 = true := by decide +kernel
private theorem part4728 : scoreRows 4728 4 = true := by decide +kernel
private theorem part4732 : scoreRows 4732 4 = true := by decide +kernel
theorem negativeFrom4672 (i : Nat) (lo : 4672 ≤ i) (hi : i < 4736) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4704 : i < 4704
  · by_cases h4688 : i < 4688
    · by_cases h4680 : i < 4680
      · by_cases h4676 : i < 4676
        · exact scoreRows_spec part4672 i (by omega) (by omega)
        · exact scoreRows_spec part4676 i (by omega) (by omega)
      · by_cases h4684 : i < 4684
        · exact scoreRows_spec part4680 i (by omega) (by omega)
        · exact scoreRows_spec part4684 i (by omega) (by omega)
    · by_cases h4696 : i < 4696
      · by_cases h4692 : i < 4692
        · exact scoreRows_spec part4688 i (by omega) (by omega)
        · exact scoreRows_spec part4692 i (by omega) (by omega)
      · by_cases h4700 : i < 4700
        · exact scoreRows_spec part4696 i (by omega) (by omega)
        · exact scoreRows_spec part4700 i (by omega) (by omega)
  · by_cases h4720 : i < 4720
    · by_cases h4712 : i < 4712
      · by_cases h4708 : i < 4708
        · exact scoreRows_spec part4704 i (by omega) (by omega)
        · exact scoreRows_spec part4708 i (by omega) (by omega)
      · by_cases h4716 : i < 4716
        · exact scoreRows_spec part4712 i (by omega) (by omega)
        · exact scoreRows_spec part4716 i (by omega) (by omega)
    · by_cases h4728 : i < 4728
      · by_cases h4724 : i < 4724
        · exact scoreRows_spec part4720 i (by omega) (by omega)
        · exact scoreRows_spec part4724 i (by omega) (by omega)
      · by_cases h4732 : i < 4732
        · exact scoreRows_spec part4728 i (by omega) (by omega)
        · exact scoreRows_spec part4732 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
