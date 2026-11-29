import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5568 : scoreRows 5568 4 = true := by decide +kernel
private theorem part5572 : scoreRows 5572 4 = true := by decide +kernel
private theorem part5576 : scoreRows 5576 4 = true := by decide +kernel
private theorem part5580 : scoreRows 5580 4 = true := by decide +kernel
private theorem part5584 : scoreRows 5584 4 = true := by decide +kernel
private theorem part5588 : scoreRows 5588 4 = true := by decide +kernel
private theorem part5592 : scoreRows 5592 4 = true := by decide +kernel
private theorem part5596 : scoreRows 5596 4 = true := by decide +kernel
private theorem part5600 : scoreRows 5600 4 = true := by decide +kernel
private theorem part5604 : scoreRows 5604 4 = true := by decide +kernel
private theorem part5608 : scoreRows 5608 4 = true := by decide +kernel
private theorem part5612 : scoreRows 5612 4 = true := by decide +kernel
private theorem part5616 : scoreRows 5616 4 = true := by decide +kernel
private theorem part5620 : scoreRows 5620 4 = true := by decide +kernel
private theorem part5624 : scoreRows 5624 4 = true := by decide +kernel
private theorem part5628 : scoreRows 5628 4 = true := by decide +kernel
theorem negativeFrom5568 (i : Nat) (lo : 5568 ≤ i) (hi : i < 5632) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5600 : i < 5600
  · by_cases h5584 : i < 5584
    · by_cases h5576 : i < 5576
      · by_cases h5572 : i < 5572
        · exact scoreRows_spec part5568 i (by omega) (by omega)
        · exact scoreRows_spec part5572 i (by omega) (by omega)
      · by_cases h5580 : i < 5580
        · exact scoreRows_spec part5576 i (by omega) (by omega)
        · exact scoreRows_spec part5580 i (by omega) (by omega)
    · by_cases h5592 : i < 5592
      · by_cases h5588 : i < 5588
        · exact scoreRows_spec part5584 i (by omega) (by omega)
        · exact scoreRows_spec part5588 i (by omega) (by omega)
      · by_cases h5596 : i < 5596
        · exact scoreRows_spec part5592 i (by omega) (by omega)
        · exact scoreRows_spec part5596 i (by omega) (by omega)
  · by_cases h5616 : i < 5616
    · by_cases h5608 : i < 5608
      · by_cases h5604 : i < 5604
        · exact scoreRows_spec part5600 i (by omega) (by omega)
        · exact scoreRows_spec part5604 i (by omega) (by omega)
      · by_cases h5612 : i < 5612
        · exact scoreRows_spec part5608 i (by omega) (by omega)
        · exact scoreRows_spec part5612 i (by omega) (by omega)
    · by_cases h5624 : i < 5624
      · by_cases h5620 : i < 5620
        · exact scoreRows_spec part5616 i (by omega) (by omega)
        · exact scoreRows_spec part5620 i (by omega) (by omega)
      · by_cases h5628 : i < 5628
        · exact scoreRows_spec part5624 i (by omega) (by omega)
        · exact scoreRows_spec part5628 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
