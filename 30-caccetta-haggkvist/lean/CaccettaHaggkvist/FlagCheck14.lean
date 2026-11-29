import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked14_0 : check5 .f .f .b .z .z = true := by rfl
theorem checked14_1 : check5 .f .f .b .z .f = true := by rfl
theorem checked14_2 : check5 .f .f .b .z .b = true := by rfl
theorem checked14_3 : check5 .f .f .b .f .z = true := by rfl
theorem checked14_4 : check5 .f .f .b .f .f = true := by rfl
theorem checked14_5 : check5 .f .f .b .f .b = true := by rfl
theorem checked14_6 : check5 .f .f .b .b .z = true := by rfl
theorem checked14_7 : check5 .f .f .b .b .f = true := by rfl
theorem checked14_8 : check5 .f .f .b .b .b = true := by rfl
theorem checked14 (x y : E) : check5 .f .f .b x y = true := by
  cases x <;> cases y
  · exact checked14_0
  · exact checked14_1
  · exact checked14_2
  · exact checked14_3
  · exact checked14_4
  · exact checked14_5
  · exact checked14_6
  · exact checked14_7
  · exact checked14_8
end CaccettaHaggkvist.FlagCertificate
