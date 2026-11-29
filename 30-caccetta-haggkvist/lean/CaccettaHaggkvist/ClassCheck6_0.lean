import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part0 : scoreRows 0 4 = true := by decide +kernel
private theorem part4 : scoreRows 4 4 = true := by decide +kernel
private theorem part8 : scoreRows 8 4 = true := by decide +kernel
private theorem part12 : scoreRows 12 4 = true := by decide +kernel
private theorem part16 : scoreRows 16 4 = true := by decide +kernel
private theorem part20 : scoreRows 20 4 = true := by decide +kernel
private theorem part24 : scoreRows 24 4 = true := by decide +kernel
private theorem part28 : scoreRows 28 4 = true := by decide +kernel
private theorem part32 : scoreRows 32 4 = true := by decide +kernel
private theorem part36 : scoreRows 36 4 = true := by decide +kernel
private theorem part40 : scoreRows 40 4 = true := by decide +kernel
private theorem part44 : scoreRows 44 4 = true := by decide +kernel
private theorem part48 : scoreRows 48 4 = true := by decide +kernel
private theorem part52 : scoreRows 52 4 = true := by decide +kernel
private theorem part56 : scoreRows 56 4 = true := by decide +kernel
private theorem part60 : scoreRows 60 4 = true := by decide +kernel
theorem negativeFrom0 (i : Nat) (lo : 0 ≤ i) (hi : i < 64) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h32 : i < 32
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · by_cases h4 : i < 4
        · exact scoreRows_spec part0 i (by omega) (by omega)
        · exact scoreRows_spec part4 i (by omega) (by omega)
      · by_cases h12 : i < 12
        · exact scoreRows_spec part8 i (by omega) (by omega)
        · exact scoreRows_spec part12 i (by omega) (by omega)
    · by_cases h24 : i < 24
      · by_cases h20 : i < 20
        · exact scoreRows_spec part16 i (by omega) (by omega)
        · exact scoreRows_spec part20 i (by omega) (by omega)
      · by_cases h28 : i < 28
        · exact scoreRows_spec part24 i (by omega) (by omega)
        · exact scoreRows_spec part28 i (by omega) (by omega)
  · by_cases h48 : i < 48
    · by_cases h40 : i < 40
      · by_cases h36 : i < 36
        · exact scoreRows_spec part32 i (by omega) (by omega)
        · exact scoreRows_spec part36 i (by omega) (by omega)
      · by_cases h44 : i < 44
        · exact scoreRows_spec part40 i (by omega) (by omega)
        · exact scoreRows_spec part44 i (by omega) (by omega)
    · by_cases h56 : i < 56
      · by_cases h52 : i < 52
        · exact scoreRows_spec part48 i (by omega) (by omega)
        · exact scoreRows_spec part52 i (by omega) (by omega)
      · by_cases h60 : i < 60
        · exact scoreRows_spec part56 i (by omega) (by omega)
        · exact scoreRows_spec part60 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
