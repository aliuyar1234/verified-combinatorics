import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part576 : scoreRows 576 4 = true := by decide +kernel
private theorem part580 : scoreRows 580 4 = true := by decide +kernel
private theorem part584 : scoreRows 584 4 = true := by decide +kernel
private theorem part588 : scoreRows 588 4 = true := by decide +kernel
private theorem part592 : scoreRows 592 4 = true := by decide +kernel
private theorem part596 : scoreRows 596 4 = true := by decide +kernel
private theorem part600 : scoreRows 600 4 = true := by decide +kernel
private theorem part604 : scoreRows 604 4 = true := by decide +kernel
private theorem part608 : scoreRows 608 4 = true := by decide +kernel
private theorem part612 : scoreRows 612 4 = true := by decide +kernel
private theorem part616 : scoreRows 616 4 = true := by decide +kernel
private theorem part620 : scoreRows 620 4 = true := by decide +kernel
private theorem part624 : scoreRows 624 4 = true := by decide +kernel
private theorem part628 : scoreRows 628 4 = true := by decide +kernel
private theorem part632 : scoreRows 632 4 = true := by decide +kernel
private theorem part636 : scoreRows 636 4 = true := by decide +kernel
theorem negativeFrom576 (i : Nat) (lo : 576 ≤ i) (hi : i < 640) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h608 : i < 608
  · by_cases h592 : i < 592
    · by_cases h584 : i < 584
      · by_cases h580 : i < 580
        · exact scoreRows_spec part576 i (by omega) (by omega)
        · exact scoreRows_spec part580 i (by omega) (by omega)
      · by_cases h588 : i < 588
        · exact scoreRows_spec part584 i (by omega) (by omega)
        · exact scoreRows_spec part588 i (by omega) (by omega)
    · by_cases h600 : i < 600
      · by_cases h596 : i < 596
        · exact scoreRows_spec part592 i (by omega) (by omega)
        · exact scoreRows_spec part596 i (by omega) (by omega)
      · by_cases h604 : i < 604
        · exact scoreRows_spec part600 i (by omega) (by omega)
        · exact scoreRows_spec part604 i (by omega) (by omega)
  · by_cases h624 : i < 624
    · by_cases h616 : i < 616
      · by_cases h612 : i < 612
        · exact scoreRows_spec part608 i (by omega) (by omega)
        · exact scoreRows_spec part612 i (by omega) (by omega)
      · by_cases h620 : i < 620
        · exact scoreRows_spec part616 i (by omega) (by omega)
        · exact scoreRows_spec part620 i (by omega) (by omega)
    · by_cases h632 : i < 632
      · by_cases h628 : i < 628
        · exact scoreRows_spec part624 i (by omega) (by omega)
        · exact scoreRows_spec part628 i (by omega) (by omega)
      · by_cases h636 : i < 636
        · exact scoreRows_spec part632 i (by omega) (by omega)
        · exact scoreRows_spec part636 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
