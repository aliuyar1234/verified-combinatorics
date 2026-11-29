import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked0_0 : check5 .z .z .z .z .z = true := by rfl
theorem checked0_1 : check5 .z .z .z .z .f = true := by rfl
theorem checked0_2 : check5 .z .z .z .z .b = true := by rfl
theorem checked0_3 : check5 .z .z .z .f .z = true := by rfl
theorem checked0_4 : check5 .z .z .z .f .f = true := by rfl
theorem checked0_5 : check5 .z .z .z .f .b = true := by rfl
theorem checked0_6 : check5 .z .z .z .b .z = true := by rfl
theorem checked0_7 : check5 .z .z .z .b .f = true := by rfl
theorem checked0_8 : check5 .z .z .z .b .b = true := by rfl
theorem checked0 (x y : E) : check5 .z .z .z x y = true := by
  cases x <;> cases y
  · exact checked0_0
  · exact checked0_1
  · exact checked0_2
  · exact checked0_3
  · exact checked0_4
  · exact checked0_5
  · exact checked0_6
  · exact checked0_7
  · exact checked0_8
end CaccettaHaggkvist.FlagCertificate
