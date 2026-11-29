import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked5_0 : check5 .z .f .b .z .z = true := by rfl
theorem checked5_1 : check5 .z .f .b .z .f = true := by rfl
theorem checked5_2 : check5 .z .f .b .z .b = true := by rfl
theorem checked5_3 : check5 .z .f .b .f .z = true := by rfl
theorem checked5_4 : check5 .z .f .b .f .f = true := by rfl
theorem checked5_5 : check5 .z .f .b .f .b = true := by rfl
theorem checked5_6 : check5 .z .f .b .b .z = true := by rfl
theorem checked5_7 : check5 .z .f .b .b .f = true := by rfl
theorem checked5_8 : check5 .z .f .b .b .b = true := by rfl
theorem checked5 (x y : E) : check5 .z .f .b x y = true := by
  cases x <;> cases y
  · exact checked5_0
  · exact checked5_1
  · exact checked5_2
  · exact checked5_3
  · exact checked5_4
  · exact checked5_5
  · exact checked5_6
  · exact checked5_7
  · exact checked5_8
end CaccettaHaggkvist.FlagCertificate
