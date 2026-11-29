import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked3_0 : check5 .z .f .z .z .z = true := by rfl
theorem checked3_1 : check5 .z .f .z .z .f = true := by rfl
theorem checked3_2 : check5 .z .f .z .z .b = true := by rfl
theorem checked3_3 : check5 .z .f .z .f .z = true := by rfl
theorem checked3_4 : check5 .z .f .z .f .f = true := by rfl
theorem checked3_5 : check5 .z .f .z .f .b = true := by rfl
theorem checked3_6 : check5 .z .f .z .b .z = true := by rfl
theorem checked3_7 : check5 .z .f .z .b .f = true := by rfl
theorem checked3_8 : check5 .z .f .z .b .b = true := by rfl
theorem checked3 (x y : E) : check5 .z .f .z x y = true := by
  cases x <;> cases y
  · exact checked3_0
  · exact checked3_1
  · exact checked3_2
  · exact checked3_3
  · exact checked3_4
  · exact checked3_5
  · exact checked3_6
  · exact checked3_7
  · exact checked3_8
end CaccettaHaggkvist.FlagCertificate
