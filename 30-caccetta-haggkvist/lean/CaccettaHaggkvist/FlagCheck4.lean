import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked4_0 : check5 .z .f .f .z .z = true := by rfl
theorem checked4_1 : check5 .z .f .f .z .f = true := by rfl
theorem checked4_2 : check5 .z .f .f .z .b = true := by rfl
theorem checked4_3 : check5 .z .f .f .f .z = true := by rfl
theorem checked4_4 : check5 .z .f .f .f .f = true := by rfl
theorem checked4_5 : check5 .z .f .f .f .b = true := by rfl
theorem checked4_6 : check5 .z .f .f .b .z = true := by rfl
theorem checked4_7 : check5 .z .f .f .b .f = true := by rfl
theorem checked4_8 : check5 .z .f .f .b .b = true := by rfl
theorem checked4 (x y : E) : check5 .z .f .f x y = true := by
  cases x <;> cases y
  · exact checked4_0
  · exact checked4_1
  · exact checked4_2
  · exact checked4_3
  · exact checked4_4
  · exact checked4_5
  · exact checked4_6
  · exact checked4_7
  · exact checked4_8
end CaccettaHaggkvist.FlagCertificate
