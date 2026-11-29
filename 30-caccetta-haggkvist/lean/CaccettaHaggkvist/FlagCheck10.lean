import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked10_0 : check5 .f .z .f .z .z = true := by rfl
theorem checked10_1 : check5 .f .z .f .z .f = true := by rfl
theorem checked10_2 : check5 .f .z .f .z .b = true := by rfl
theorem checked10_3 : check5 .f .z .f .f .z = true := by rfl
theorem checked10_4 : check5 .f .z .f .f .f = true := by rfl
theorem checked10_5 : check5 .f .z .f .f .b = true := by rfl
theorem checked10_6 : check5 .f .z .f .b .z = true := by rfl
theorem checked10_7 : check5 .f .z .f .b .f = true := by rfl
theorem checked10_8 : check5 .f .z .f .b .b = true := by rfl
theorem checked10 (x y : E) : check5 .f .z .f x y = true := by
  cases x <;> cases y
  · exact checked10_0
  · exact checked10_1
  · exact checked10_2
  · exact checked10_3
  · exact checked10_4
  · exact checked10_5
  · exact checked10_6
  · exact checked10_7
  · exact checked10_8
end CaccettaHaggkvist.FlagCertificate
