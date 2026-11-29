import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked19_0 : check5 .b .z .f .z .z = true := by rfl
theorem checked19_1 : check5 .b .z .f .z .f = true := by rfl
theorem checked19_2 : check5 .b .z .f .z .b = true := by rfl
theorem checked19_3 : check5 .b .z .f .f .z = true := by rfl
theorem checked19_4 : check5 .b .z .f .f .f = true := by rfl
theorem checked19_5 : check5 .b .z .f .f .b = true := by rfl
theorem checked19_6 : check5 .b .z .f .b .z = true := by rfl
theorem checked19_7 : check5 .b .z .f .b .f = true := by rfl
theorem checked19_8 : check5 .b .z .f .b .b = true := by rfl
theorem checked19 (x y : E) : check5 .b .z .f x y = true := by
  cases x <;> cases y
  · exact checked19_0
  · exact checked19_1
  · exact checked19_2
  · exact checked19_3
  · exact checked19_4
  · exact checked19_5
  · exact checked19_6
  · exact checked19_7
  · exact checked19_8
end CaccettaHaggkvist.FlagCertificate
