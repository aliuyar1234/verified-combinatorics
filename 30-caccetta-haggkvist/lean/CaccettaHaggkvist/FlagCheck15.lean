import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked15_0 : check5 .f .b .z .z .z = true := by rfl
theorem checked15_1 : check5 .f .b .z .z .f = true := by rfl
theorem checked15_2 : check5 .f .b .z .z .b = true := by rfl
theorem checked15_3 : check5 .f .b .z .f .z = true := by rfl
theorem checked15_4 : check5 .f .b .z .f .f = true := by rfl
theorem checked15_5 : check5 .f .b .z .f .b = true := by rfl
theorem checked15_6 : check5 .f .b .z .b .z = true := by rfl
theorem checked15_7 : check5 .f .b .z .b .f = true := by rfl
theorem checked15_8 : check5 .f .b .z .b .b = true := by rfl
theorem checked15 (x y : E) : check5 .f .b .z x y = true := by
  cases x <;> cases y
  · exact checked15_0
  · exact checked15_1
  · exact checked15_2
  · exact checked15_3
  · exact checked15_4
  · exact checked15_5
  · exact checked15_6
  · exact checked15_7
  · exact checked15_8
end CaccettaHaggkvist.FlagCertificate
