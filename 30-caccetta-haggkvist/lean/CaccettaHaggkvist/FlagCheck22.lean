import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked22_0 : check5 .b .f .f .z .z = true := by rfl
theorem checked22_1 : check5 .b .f .f .z .f = true := by rfl
theorem checked22_2 : check5 .b .f .f .z .b = true := by rfl
theorem checked22_3 : check5 .b .f .f .f .z = true := by rfl
theorem checked22_4 : check5 .b .f .f .f .f = true := by rfl
theorem checked22_5 : check5 .b .f .f .f .b = true := by rfl
theorem checked22_6 : check5 .b .f .f .b .z = true := by rfl
theorem checked22_7 : check5 .b .f .f .b .f = true := by rfl
theorem checked22_8 : check5 .b .f .f .b .b = true := by rfl
theorem checked22 (x y : E) : check5 .b .f .f x y = true := by
  cases x <;> cases y
  · exact checked22_0
  · exact checked22_1
  · exact checked22_2
  · exact checked22_3
  · exact checked22_4
  · exact checked22_5
  · exact checked22_6
  · exact checked22_7
  · exact checked22_8
end CaccettaHaggkvist.FlagCertificate
