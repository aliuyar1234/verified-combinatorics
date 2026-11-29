import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked7_0 : check5 .z .b .f .z .z = true := by rfl
theorem checked7_1 : check5 .z .b .f .z .f = true := by rfl
theorem checked7_2 : check5 .z .b .f .z .b = true := by rfl
theorem checked7_3 : check5 .z .b .f .f .z = true := by rfl
theorem checked7_4 : check5 .z .b .f .f .f = true := by rfl
theorem checked7_5 : check5 .z .b .f .f .b = true := by rfl
theorem checked7_6 : check5 .z .b .f .b .z = true := by rfl
theorem checked7_7 : check5 .z .b .f .b .f = true := by rfl
theorem checked7_8 : check5 .z .b .f .b .b = true := by rfl
theorem checked7 (x y : E) : check5 .z .b .f x y = true := by
  cases x <;> cases y
  · exact checked7_0
  · exact checked7_1
  · exact checked7_2
  · exact checked7_3
  · exact checked7_4
  · exact checked7_5
  · exact checked7_6
  · exact checked7_7
  · exact checked7_8
end CaccettaHaggkvist.FlagCertificate
