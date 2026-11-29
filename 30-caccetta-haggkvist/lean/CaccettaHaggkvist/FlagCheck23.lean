import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked23_0 : check5 .b .f .b .z .z = true := by rfl
theorem checked23_1 : check5 .b .f .b .z .f = true := by rfl
theorem checked23_2 : check5 .b .f .b .z .b = true := by rfl
theorem checked23_3 : check5 .b .f .b .f .z = true := by rfl
theorem checked23_4 : check5 .b .f .b .f .f = true := by rfl
theorem checked23_5 : check5 .b .f .b .f .b = true := by rfl
theorem checked23_6 : check5 .b .f .b .b .z = true := by rfl
theorem checked23_7 : check5 .b .f .b .b .f = true := by rfl
theorem checked23_8 : check5 .b .f .b .b .b = true := by rfl
theorem checked23 (x y : E) : check5 .b .f .b x y = true := by
  cases x <;> cases y
  · exact checked23_0
  · exact checked23_1
  · exact checked23_2
  · exact checked23_3
  · exact checked23_4
  · exact checked23_5
  · exact checked23_6
  · exact checked23_7
  · exact checked23_8
end CaccettaHaggkvist.FlagCertificate
