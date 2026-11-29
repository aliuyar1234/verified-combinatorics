import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked6_0 : check5 .z .b .z .z .z = true := by rfl
theorem checked6_1 : check5 .z .b .z .z .f = true := by rfl
theorem checked6_2 : check5 .z .b .z .z .b = true := by rfl
theorem checked6_3 : check5 .z .b .z .f .z = true := by rfl
theorem checked6_4 : check5 .z .b .z .f .f = true := by rfl
theorem checked6_5 : check5 .z .b .z .f .b = true := by rfl
theorem checked6_6 : check5 .z .b .z .b .z = true := by rfl
theorem checked6_7 : check5 .z .b .z .b .f = true := by rfl
theorem checked6_8 : check5 .z .b .z .b .b = true := by rfl
theorem checked6 (x y : E) : check5 .z .b .z x y = true := by
  cases x <;> cases y
  · exact checked6_0
  · exact checked6_1
  · exact checked6_2
  · exact checked6_3
  · exact checked6_4
  · exact checked6_5
  · exact checked6_6
  · exact checked6_7
  · exact checked6_8
end CaccettaHaggkvist.FlagCertificate
