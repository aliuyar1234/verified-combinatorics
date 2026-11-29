import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2688 : scoreRows 2688 4 = true := by decide +kernel
private theorem part2692 : scoreRows 2692 4 = true := by decide +kernel
private theorem part2696 : scoreRows 2696 4 = true := by decide +kernel
private theorem part2700 : scoreRows 2700 4 = true := by decide +kernel
private theorem part2704 : scoreRows 2704 4 = true := by decide +kernel
private theorem part2708 : scoreRows 2708 4 = true := by decide +kernel
private theorem part2712 : scoreRows 2712 4 = true := by decide +kernel
private theorem part2716 : scoreRows 2716 4 = true := by decide +kernel
private theorem part2720 : scoreRows 2720 4 = true := by decide +kernel
private theorem part2724 : scoreRows 2724 4 = true := by decide +kernel
private theorem part2728 : scoreRows 2728 4 = true := by decide +kernel
private theorem part2732 : scoreRows 2732 4 = true := by decide +kernel
private theorem part2736 : scoreRows 2736 4 = true := by decide +kernel
private theorem part2740 : scoreRows 2740 4 = true := by decide +kernel
private theorem part2744 : scoreRows 2744 4 = true := by decide +kernel
private theorem part2748 : scoreRows 2748 4 = true := by decide +kernel
theorem negativeFrom2688 (i : Nat) (lo : 2688 ≤ i) (hi : i < 2752) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2720 : i < 2720
  · by_cases h2704 : i < 2704
    · by_cases h2696 : i < 2696
      · by_cases h2692 : i < 2692
        · exact scoreRows_spec part2688 i (by omega) (by omega)
        · exact scoreRows_spec part2692 i (by omega) (by omega)
      · by_cases h2700 : i < 2700
        · exact scoreRows_spec part2696 i (by omega) (by omega)
        · exact scoreRows_spec part2700 i (by omega) (by omega)
    · by_cases h2712 : i < 2712
      · by_cases h2708 : i < 2708
        · exact scoreRows_spec part2704 i (by omega) (by omega)
        · exact scoreRows_spec part2708 i (by omega) (by omega)
      · by_cases h2716 : i < 2716
        · exact scoreRows_spec part2712 i (by omega) (by omega)
        · exact scoreRows_spec part2716 i (by omega) (by omega)
  · by_cases h2736 : i < 2736
    · by_cases h2728 : i < 2728
      · by_cases h2724 : i < 2724
        · exact scoreRows_spec part2720 i (by omega) (by omega)
        · exact scoreRows_spec part2724 i (by omega) (by omega)
      · by_cases h2732 : i < 2732
        · exact scoreRows_spec part2728 i (by omega) (by omega)
        · exact scoreRows_spec part2732 i (by omega) (by omega)
    · by_cases h2744 : i < 2744
      · by_cases h2740 : i < 2740
        · exact scoreRows_spec part2736 i (by omega) (by omega)
        · exact scoreRows_spec part2740 i (by omega) (by omega)
      · by_cases h2748 : i < 2748
        · exact scoreRows_spec part2744 i (by omega) (by omega)
        · exact scoreRows_spec part2748 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
