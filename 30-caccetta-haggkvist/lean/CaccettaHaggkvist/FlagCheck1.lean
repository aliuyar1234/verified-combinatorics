import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked1_0 : check5 .z .z .f .z .z = true := by rfl
theorem checked1_1 : check5 .z .z .f .z .f = true := by rfl
theorem checked1_2 : check5 .z .z .f .z .b = true := by rfl
theorem checked1_3 : check5 .z .z .f .f .z = true := by rfl
theorem checked1_4 : check5 .z .z .f .f .f = true := by rfl
theorem checked1_5 : check5 .z .z .f .f .b = true := by rfl
theorem checked1_6 : check5 .z .z .f .b .z = true := by rfl
theorem checked1_7 : check5 .z .z .f .b .f = true := by rfl
theorem checked1_8 : check5 .z .z .f .b .b = true := by rfl
theorem checked1 (x y : E) : check5 .z .z .f x y = true := by
  cases x <;> cases y
  · exact checked1_0
  · exact checked1_1
  · exact checked1_2
  · exact checked1_3
  · exact checked1_4
  · exact checked1_5
  · exact checked1_6
  · exact checked1_7
  · exact checked1_8
end CaccettaHaggkvist.FlagCertificate
