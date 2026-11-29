import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked21_0 : check5 .b .f .z .z .z = true := by rfl
theorem checked21_1 : check5 .b .f .z .z .f = true := by rfl
theorem checked21_2 : check5 .b .f .z .z .b = true := by rfl
theorem checked21_3 : check5 .b .f .z .f .z = true := by rfl
theorem checked21_4 : check5 .b .f .z .f .f = true := by rfl
theorem checked21_5 : check5 .b .f .z .f .b = true := by rfl
theorem checked21_6 : check5 .b .f .z .b .z = true := by rfl
theorem checked21_7 : check5 .b .f .z .b .f = true := by rfl
theorem checked21_8 : check5 .b .f .z .b .b = true := by rfl
theorem checked21 (x y : E) : check5 .b .f .z x y = true := by
  cases x <;> cases y
  · exact checked21_0
  · exact checked21_1
  · exact checked21_2
  · exact checked21_3
  · exact checked21_4
  · exact checked21_5
  · exact checked21_6
  · exact checked21_7
  · exact checked21_8
end CaccettaHaggkvist.FlagCertificate
