import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked8_0 : check5 .z .b .b .z .z = true := by rfl
theorem checked8_1 : check5 .z .b .b .z .f = true := by rfl
theorem checked8_2 : check5 .z .b .b .z .b = true := by rfl
theorem checked8_3 : check5 .z .b .b .f .z = true := by rfl
theorem checked8_4 : check5 .z .b .b .f .f = true := by rfl
theorem checked8_5 : check5 .z .b .b .f .b = true := by rfl
theorem checked8_6 : check5 .z .b .b .b .z = true := by rfl
theorem checked8_7 : check5 .z .b .b .b .f = true := by rfl
theorem checked8_8 : check5 .z .b .b .b .b = true := by rfl
theorem checked8 (x y : E) : check5 .z .b .b x y = true := by
  cases x <;> cases y
  · exact checked8_0
  · exact checked8_1
  · exact checked8_2
  · exact checked8_3
  · exact checked8_4
  · exact checked8_5
  · exact checked8_6
  · exact checked8_7
  · exact checked8_8
end CaccettaHaggkvist.FlagCertificate
