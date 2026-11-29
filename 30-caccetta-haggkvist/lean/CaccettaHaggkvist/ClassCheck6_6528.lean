import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6528 : scoreRows 6528 4 = true := by decide +kernel
private theorem part6532 : scoreRows 6532 4 = true := by decide +kernel
private theorem part6536 : scoreRows 6536 4 = true := by decide +kernel
private theorem part6540 : scoreRows 6540 4 = true := by decide +kernel
private theorem part6544 : scoreRows 6544 4 = true := by decide +kernel
private theorem part6548 : scoreRows 6548 4 = true := by decide +kernel
private theorem part6552 : scoreRows 6552 4 = true := by decide +kernel
private theorem part6556 : scoreRows 6556 4 = true := by decide +kernel
private theorem part6560 : scoreRows 6560 4 = true := by decide +kernel
private theorem part6564 : scoreRows 6564 4 = true := by decide +kernel
private theorem part6568 : scoreRows 6568 4 = true := by decide +kernel
private theorem part6572 : scoreRows 6572 4 = true := by decide +kernel
private theorem part6576 : scoreRows 6576 4 = true := by decide +kernel
private theorem part6580 : scoreRows 6580 3 = true := by decide +kernel
theorem negativeFrom6528 (i : Nat) (lo : 6528 ≤ i) (hi : i < 6583) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6556 : i < 6556
  · by_cases h6540 : i < 6540
    · by_cases h6532 : i < 6532
      · exact scoreRows_spec part6528 i (by omega) (by omega)
      · by_cases h6536 : i < 6536
        · exact scoreRows_spec part6532 i (by omega) (by omega)
        · exact scoreRows_spec part6536 i (by omega) (by omega)
    · by_cases h6548 : i < 6548
      · by_cases h6544 : i < 6544
        · exact scoreRows_spec part6540 i (by omega) (by omega)
        · exact scoreRows_spec part6544 i (by omega) (by omega)
      · by_cases h6552 : i < 6552
        · exact scoreRows_spec part6548 i (by omega) (by omega)
        · exact scoreRows_spec part6552 i (by omega) (by omega)
  · by_cases h6568 : i < 6568
    · by_cases h6560 : i < 6560
      · exact scoreRows_spec part6556 i (by omega) (by omega)
      · by_cases h6564 : i < 6564
        · exact scoreRows_spec part6560 i (by omega) (by omega)
        · exact scoreRows_spec part6564 i (by omega) (by omega)
    · by_cases h6576 : i < 6576
      · by_cases h6572 : i < 6572
        · exact scoreRows_spec part6568 i (by omega) (by omega)
        · exact scoreRows_spec part6572 i (by omega) (by omega)
      · by_cases h6580 : i < 6580
        · exact scoreRows_spec part6576 i (by omega) (by omega)
        · exact scoreRows_spec part6580 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
