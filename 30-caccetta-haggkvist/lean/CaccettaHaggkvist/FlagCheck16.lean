import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked16_0 : check5 .f .b .f .z .z = true := by rfl
theorem checked16_1 : check5 .f .b .f .z .f = true := by rfl
theorem checked16_2 : check5 .f .b .f .z .b = true := by rfl
theorem checked16_3 : check5 .f .b .f .f .z = true := by rfl
theorem checked16_4 : check5 .f .b .f .f .f = true := by rfl
theorem checked16_5 : check5 .f .b .f .f .b = true := by rfl
theorem checked16_6 : check5 .f .b .f .b .z = true := by rfl
theorem checked16_7 : check5 .f .b .f .b .f = true := by rfl
theorem checked16_8 : check5 .f .b .f .b .b = true := by rfl
theorem checked16 (x y : E) : check5 .f .b .f x y = true := by
  cases x <;> cases y
  · exact checked16_0
  · exact checked16_1
  · exact checked16_2
  · exact checked16_3
  · exact checked16_4
  · exact checked16_5
  · exact checked16_6
  · exact checked16_7
  · exact checked16_8
end CaccettaHaggkvist.FlagCertificate
