import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3584 : scoreRows 3584 4 = true := by decide +kernel
private theorem part3588 : scoreRows 3588 4 = true := by decide +kernel
private theorem part3592 : scoreRows 3592 4 = true := by decide +kernel
private theorem part3596 : scoreRows 3596 4 = true := by decide +kernel
private theorem part3600 : scoreRows 3600 4 = true := by decide +kernel
private theorem part3604 : scoreRows 3604 4 = true := by decide +kernel
private theorem part3608 : scoreRows 3608 4 = true := by decide +kernel
private theorem part3612 : scoreRows 3612 4 = true := by decide +kernel
private theorem part3616 : scoreRows 3616 4 = true := by decide +kernel
private theorem part3620 : scoreRows 3620 4 = true := by decide +kernel
private theorem part3624 : scoreRows 3624 4 = true := by decide +kernel
private theorem part3628 : scoreRows 3628 4 = true := by decide +kernel
private theorem part3632 : scoreRows 3632 4 = true := by decide +kernel
private theorem part3636 : scoreRows 3636 4 = true := by decide +kernel
private theorem part3640 : scoreRows 3640 4 = true := by decide +kernel
private theorem part3644 : scoreRows 3644 4 = true := by decide +kernel
theorem negativeFrom3584 (i : Nat) (lo : 3584 ≤ i) (hi : i < 3648) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3616 : i < 3616
  · by_cases h3600 : i < 3600
    · by_cases h3592 : i < 3592
      · by_cases h3588 : i < 3588
        · exact scoreRows_spec part3584 i (by omega) (by omega)
        · exact scoreRows_spec part3588 i (by omega) (by omega)
      · by_cases h3596 : i < 3596
        · exact scoreRows_spec part3592 i (by omega) (by omega)
        · exact scoreRows_spec part3596 i (by omega) (by omega)
    · by_cases h3608 : i < 3608
      · by_cases h3604 : i < 3604
        · exact scoreRows_spec part3600 i (by omega) (by omega)
        · exact scoreRows_spec part3604 i (by omega) (by omega)
      · by_cases h3612 : i < 3612
        · exact scoreRows_spec part3608 i (by omega) (by omega)
        · exact scoreRows_spec part3612 i (by omega) (by omega)
  · by_cases h3632 : i < 3632
    · by_cases h3624 : i < 3624
      · by_cases h3620 : i < 3620
        · exact scoreRows_spec part3616 i (by omega) (by omega)
        · exact scoreRows_spec part3620 i (by omega) (by omega)
      · by_cases h3628 : i < 3628
        · exact scoreRows_spec part3624 i (by omega) (by omega)
        · exact scoreRows_spec part3628 i (by omega) (by omega)
    · by_cases h3640 : i < 3640
      · by_cases h3636 : i < 3636
        · exact scoreRows_spec part3632 i (by omega) (by omega)
        · exact scoreRows_spec part3636 i (by omega) (by omega)
      · by_cases h3644 : i < 3644
        · exact scoreRows_spec part3640 i (by omega) (by omega)
        · exact scoreRows_spec part3644 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
