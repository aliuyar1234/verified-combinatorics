import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked13_0 : check5 .f .f .f .z .z = true := by rfl
theorem checked13_1 : check5 .f .f .f .z .f = true := by rfl
theorem checked13_2 : check5 .f .f .f .z .b = true := by rfl
theorem checked13_3 : check5 .f .f .f .f .z = true := by rfl
theorem checked13_4 : check5 .f .f .f .f .f = true := by rfl
theorem checked13_5 : check5 .f .f .f .f .b = true := by rfl
theorem checked13_6 : check5 .f .f .f .b .z = true := by rfl
theorem checked13_7 : check5 .f .f .f .b .f = true := by rfl
theorem checked13_8 : check5 .f .f .f .b .b = true := by rfl
theorem checked13 (x y : E) : check5 .f .f .f x y = true := by
  cases x <;> cases y
  · exact checked13_0
  · exact checked13_1
  · exact checked13_2
  · exact checked13_3
  · exact checked13_4
  · exact checked13_5
  · exact checked13_6
  · exact checked13_7
  · exact checked13_8
end CaccettaHaggkvist.FlagCertificate
