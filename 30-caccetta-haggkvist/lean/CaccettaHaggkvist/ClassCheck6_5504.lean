import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5504 : scoreRows 5504 4 = true := by decide +kernel
private theorem part5508 : scoreRows 5508 4 = true := by decide +kernel
private theorem part5512 : scoreRows 5512 4 = true := by decide +kernel
private theorem part5516 : scoreRows 5516 4 = true := by decide +kernel
private theorem part5520 : scoreRows 5520 4 = true := by decide +kernel
private theorem part5524 : scoreRows 5524 4 = true := by decide +kernel
private theorem part5528 : scoreRows 5528 4 = true := by decide +kernel
private theorem part5532 : scoreRows 5532 4 = true := by decide +kernel
private theorem part5536 : scoreRows 5536 4 = true := by decide +kernel
private theorem part5540 : scoreRows 5540 4 = true := by decide +kernel
private theorem part5544 : scoreRows 5544 4 = true := by decide +kernel
private theorem part5548 : scoreRows 5548 4 = true := by decide +kernel
private theorem part5552 : scoreRows 5552 4 = true := by decide +kernel
private theorem part5556 : scoreRows 5556 4 = true := by decide +kernel
private theorem part5560 : scoreRows 5560 4 = true := by decide +kernel
private theorem part5564 : scoreRows 5564 4 = true := by decide +kernel
theorem negativeFrom5504 (i : Nat) (lo : 5504 ≤ i) (hi : i < 5568) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5536 : i < 5536
  · by_cases h5520 : i < 5520
    · by_cases h5512 : i < 5512
      · by_cases h5508 : i < 5508
        · exact scoreRows_spec part5504 i (by omega) (by omega)
        · exact scoreRows_spec part5508 i (by omega) (by omega)
      · by_cases h5516 : i < 5516
        · exact scoreRows_spec part5512 i (by omega) (by omega)
        · exact scoreRows_spec part5516 i (by omega) (by omega)
    · by_cases h5528 : i < 5528
      · by_cases h5524 : i < 5524
        · exact scoreRows_spec part5520 i (by omega) (by omega)
        · exact scoreRows_spec part5524 i (by omega) (by omega)
      · by_cases h5532 : i < 5532
        · exact scoreRows_spec part5528 i (by omega) (by omega)
        · exact scoreRows_spec part5532 i (by omega) (by omega)
  · by_cases h5552 : i < 5552
    · by_cases h5544 : i < 5544
      · by_cases h5540 : i < 5540
        · exact scoreRows_spec part5536 i (by omega) (by omega)
        · exact scoreRows_spec part5540 i (by omega) (by omega)
      · by_cases h5548 : i < 5548
        · exact scoreRows_spec part5544 i (by omega) (by omega)
        · exact scoreRows_spec part5548 i (by omega) (by omega)
    · by_cases h5560 : i < 5560
      · by_cases h5556 : i < 5556
        · exact scoreRows_spec part5552 i (by omega) (by omega)
        · exact scoreRows_spec part5556 i (by omega) (by omega)
      · by_cases h5564 : i < 5564
        · exact scoreRows_spec part5560 i (by omega) (by omega)
        · exact scoreRows_spec part5564 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
